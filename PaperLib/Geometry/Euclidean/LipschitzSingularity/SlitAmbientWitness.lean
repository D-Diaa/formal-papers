module

public import PaperLib.Geometry.LipschitzSingularity.FastCycle

import PaperLib.Geometry.Euclidean.LipschitzSingularity.FastCycleWitness
import PaperLib.Topology.Dimension.SphereExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Slit-Ambient Fast-Cycle and Fast-Loop Witnesses

Unconditional fast-cycle and fast-loop witnesses for `betaHorn β` (`β > 1`) inside the
three-dimensional slit ambient space `slitAmbient3D := ℝ³ \ {(0, 0, z) : z > 0}`, proved via an
$S^2$-suspension and `SphereExtension` nullhomotopy obstruction on pinched spherical cylinders.

## Main declarations

- `slitAmbient3D`, `slitAmbient3D_def`, `mem_slitAmbient3D_iff`: slit ambient space removing the
  open positive vertical ray from `EuclideanSpace ℝ (Fin 3)`.
- `isFastCycle_slitBetaHorn`, `isFastLoop_slitBetaHorn`: unconditional fast-cycle and fast-loop
  witnesses for `betaHorn β` (`β > 1`) inside `slitAmbient3D`.
- `isThinGerm_image_of_hornicLinkHomotopy_betaHorn_slit`,
  `isThinGerm_image_of_tangentCone_hornicLinkHomotopy_betaHorn_slit`: `SphereExtension`
  $S^2$-nullhomotopy thinness obstructions for hornic link homotopies of `betaHorn β` inside
  `slitAmbient3D`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal ENNReal unitInterval

namespace LipschitzSingularity

open PaperLib.LipschitzSingularity

section SlitAmbientFastLoop

private lemma norm_sq_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma norm_sq_fin3 (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, add_assoc]

private lemma norm_fin3_eq_of_sq {p : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 ≤ t)
    (h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = t ^ 2) : ‖p‖ = t := by
  have hsq : ‖p‖ ^ 2 = t ^ 2 := (norm_sq_fin3 p).trans h
  nlinarith [norm_nonneg p]

/-- The 3D ambient space with the open positive vertical ray removed:
`ℝ³ \ {(0, 0, z) : z > 0}`. -/
def slitAmbient3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ¬ (p 0 = 0 ∧ p 1 = 0 ∧ 0 < p 2)}

/-- Definitional unfolding of `slitAmbient3D`. -/
theorem slitAmbient3D_def :
    slitAmbient3D = {p : EuclideanSpace ℝ (Fin 3) | ¬ (p 0 = 0 ∧ p 1 = 0 ∧ 0 < p 2)} := rfl

/-- Membership characterization for `slitAmbient3D`. -/
@[simp, grind =] theorem mem_slitAmbient3D_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ slitAmbient3D ↔ ¬ (p 0 = 0 ∧ p 1 = 0 ∧ 0 < p 2) := Iff.rfl

private lemma betaHorn_subset_slitAmbient3D {β : ℝ} : betaHorn β ⊆ slitAmbient3D :=
  fun p hp ⟨hp0, hp1, hp2⟩ ↦ by
    have hxy := (mem_betaHorn_iff.mp hp).1
    rw [hp0, hp1] at hxy; simp only [zero_pow two_ne_zero, add_zero] at hxy
    exact (Real.rpow_pos_of_pos hp2 (2 * β)).ne hxy

private lemma betaHorn_sphere_emb_mem {β r t : ℝ} (hr_pos : 0 < r) (ht_pos : 0 ≤ t)
    (hr_sq : r ^ (2 * β) + r ^ 2 = t ^ 2) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    WithLp.toLp 2 ![r ^ β * u 0, r ^ β * u 1, r] ∈ betaHorn β ∧
      ‖WithLp.toLp 2 ![r ^ β * u 0, r ^ β * u 1, r]‖ = t := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hn := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp hu); rwa [norm_sq_fin2, one_pow] at hn
  have hxy : (r ^ β * u 0) ^ 2 + (r ^ β * u 1) ^ 2 = r ^ (2 * β) := by
    calc _ = (r ^ β) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = r ^ (2 * β) := by
          rw [hu_sq, mul_one, ← Real.rpow_two, ← Real.rpow_mul hr_pos.le, mul_comm β 2]
  refine ⟨mem_betaHorn_iff.mpr ⟨hxy, hr_pos.le⟩, norm_fin3_eq_of_sq ht_pos ?_⟩
  change (r ^ β * u 0) ^ 2 + (r ^ β * u 1) ^ 2 + r ^ 2 = t ^ 2; rw [hxy, hr_sq]

private lemma not_one_lt_hausdorffArcDist_slit_of_southPole {β ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {Y U : Set (EuclideanSpace ℝ (Fin 3))} (hY_sub : Y ⊆ betaHorn β)
    (hsouth : ∀ ε ∈ Ioc (0 : ℝ) ε₀, WithLp.toLp 2 ![0, 0, -ε] ∈ closure U) :
    ¬ (1 : EReal) < hausdorffArcDist slitAmbient3D Y (closure U) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, 0, -t]
  have hγ_norm (t : ℝ) (ht : 0 ≤ t) : ‖γ t‖ = t :=
    norm_fin3_eq_of_sq ht (by change (0 : ℝ) ^ 2 + 0 ^ 2 + (-t) ^ 2 = t ^ 2; ring)
  have hγ_mem : IsNormArcIn (closure U) γ := by
    refine ⟨by ext i; fin_cases i <;> simp [γ], ε₀, hε₀, (PiLp.continuous_toLp 2
      (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i ↦ by
        fin_cases i <;> fun_prop), fun t ht ↦ ?_⟩
    by_cases ht0 : t = 0
    · rw [ht0, hγ_norm 0 le_rfl]; refine ⟨?_, rfl⟩
      rw [show γ 0 = WithLp.toLp 2 ![0, 0, -(0 : ℝ)] from rfl]
      exact isClosed_closure.mem_of_tendsto (b := atTop)
        (f := fun n : ℕ ↦ WithLp.toLp 2 ![0, 0, -(ε₀ / ((n : ℝ) + 1))])
        ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr fun i ↦ by
            fin_cases i <;> [exact tendsto_const_nhds; exact tendsto_const_nhds;
              exact ((tendsto_const_nhds (x := ε₀)).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add
                  (tendsto_const_nhds (x := (1 : ℝ))))).neg]))
        (Eventually.of_forall fun n ↦ hsouth (ε₀ / ((n : ℝ) + 1))
          ⟨div_pos hε₀ (by positivity), div_le_self hε₀.le (by linarith)⟩)
    · exact ⟨hsouth t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩, hγ_norm t ht.1⟩
  refine not_lt_of_ge ((min_le_right _ _).trans (iInf₂_le_of_le γ hγ_mem <| iSup₂_le fun δ hδ ↦ ?_))
  obtain ⟨_, ε₁, hε₁, _, hδmem⟩ := hδ
  refine orderAtZero_le_coe_of_eventually_ge (α := 1) (c := 1) one_pos ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hε₁)] with t ht
  have htδ : t ∈ Icc 0 ε₁ := ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩
  have hdist_le : (ENNReal.ofReal t : ℝ≥0∞) ≤ innerEDistOn slitAmbient3D (γ t) (δ t) := by
    refine le_trans ?_ (edist_le_innerEDistOn slitAmbient3D (γ t) (δ t))
    rw [edist_dist, dist_eq_norm]; refine ENNReal.ofReal_le_ofReal ?_
    have hδ2 : 0 ≤ δ t 2 := (mem_betaHorn_iff.mp (hY_sub (hδmem t htδ).1)).2
    have hcomp : |γ t 2 - δ t 2| ≤ ‖γ t - δ t‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (γ t - δ t) 2
    rw [show γ t 2 - δ t 2 = -(t + δ t 2) by simp [γ]; ring, abs_neg,
      abs_of_nonneg (by linarith [ht.1, hδ2])] at hcomp
    linarith
  simpa using hdist_le

private lemma betaHorn_piecewiseAngle_exists {β : ℝ}
    {a : ℕ → ℝ} (ha_anti : StrictAnti a) (ha_pos : ∀ k, 0 < a k) (ha_tend : Tendsto a atTop (𝓝 0))
    {y : ℕ → EuclideanSpace ℝ (Fin 3)} (hy_mem : ∀ k, y k ∈ betaHorn β)
    (hy_pos : ∀ k, 0 < y k 2) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioc 0 (a 0)) ∧
      ∀ k, Real.cos (θ (a k)) = (y k 2) ^ (-β) * y k 0 ∧
        Real.sin (θ (a k)) = (y k 2) ^ (-β) * y k 1 := by
  classical
  let z : ℕ → ℂ := fun k ↦ ⟨(y k 2) ^ (-β) * y k 0, (y k 2) ^ (-β) * y k 1⟩
  have hz_norm (k : ℕ) : ‖z k‖ = 1 := by
    have hr_pos := hy_pos k
    have h1 : ((y k 2) ^ (-β) * y k 0) ^ 2 + ((y k 2) ^ (-β) * y k 1) ^ 2 = 1 := by
      calc _ = ((y k 2) ^ (-β)) ^ 2 * (y k 0 ^ 2 + y k 1 ^ 2) := by ring
        _ = ((y k 2) ^ (-β)) ^ 2 * (y k 2) ^ (2 * β) := by rw [(mem_betaHorn_iff.mp (hy_mem k)).1]
        _ = ((y k 2) ^ (-β) * (y k 2) ^ β) ^ 2 := by
            rw [show (y k 2) ^ (2 * β) = ((y k 2) ^ β) ^ 2 from by
              rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le, mul_comm], ← mul_pow]
        _ = 1 := by rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_pow]
    rw [Complex.norm_eq_sqrt_sq_add_sq]; change Real.sqrt _ = 1; rw [h1, Real.sqrt_one]
  let θpt : ℕ → ℝ := fun k ↦ Complex.arg (z k)
  have hex_k (t : ℝ) (ht : 0 < t) : ∃ k : ℕ, a (k + 1) ≤ t := by
    obtain ⟨k, hk⟩ := (ha_tend.eventually (gt_mem_nhds ht)).exists
    exact ⟨k, (ha_anti (Nat.lt_succ_self k)).le.trans hk.le⟩
  let findIdx : ℝ → ℕ := fun t ↦ if ht : 0 < t then Nat.find (hex_k t ht) else 0
  let θSeg : ℕ → ℝ → ℝ := fun k t ↦
    ((t - a (k + 1)) / (a k - a (k + 1))) * θpt k +
      ((a k - t) / (a k - a (k + 1))) * θpt (k + 1)
  let θ : ℝ → ℝ := fun t ↦ θSeg (findIdx t) t
  have hθSeg_left (k : ℕ) : θSeg k (a (k + 1)) = θpt (k + 1) := by
    have hne : a k - a (k + 1) ≠ 0 := sub_ne_zero.mpr (ha_anti (Nat.lt_succ_self k)).ne'
    simp [θSeg, sub_self, zero_div, zero_mul, zero_add, div_self hne]
  have hθSeg_right (k : ℕ) : θSeg k (a k) = θpt k := by
    have hne : a k - a (k + 1) ≠ 0 := sub_ne_zero.mpr (ha_anti (Nat.lt_succ_self k)).ne'
    simp [θSeg, sub_self, zero_div, zero_mul, add_zero, div_self hne]
  have hθ_eqOn (j : ℕ) : EqOn θ (θSeg j) (Icc (a (j + 1)) (a j)) := fun t ht ↦ by
    have ht_pos : 0 < t := (ha_pos (j + 1)).trans_le ht.1
    dsimp only [θ, findIdx]; rw [dite_eq_left ht_pos]
    set k := Nat.find (hex_k t ht_pos)
    rcases (Nat.find_min' (hex_k t ht_pos) ht.1).eq_or_lt with rfl | hlt
    · rfl
    · have h1 : a j ≤ a (k + 1) := ha_anti.antitone hlt
      have hle : a (k + 1) ≤ t := Nat.find_spec (hex_k t ht_pos)
      have hj_eq : j = k + 1 := ha_anti.injective (le_antisymm (hle.trans ht.2) h1).symm
      subst hj_eq; rw [le_antisymm (ht.2.trans h1) hle, hθSeg_left k, hθSeg_right (k + 1)]
  have hθ_cont : ContinuousOn θ (Ioc 0 (a 0)) := fun t₀ ht₀ ↦ by
    have hcont_union :
        ∀ M : ℕ, ContinuousOn θ (⋃ j ∈ Finset.range M, Icc (a (j + 1)) (a j)) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show (⋃ j ∈ Finset.range (M + 1), Icc (a (j + 1)) (a j)) =
            Icc (a (M + 1)) (a M) ∪ ⋃ j ∈ Finset.range M, Icc (a (j + 1)) (a j) from by
          ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, exists_prop, Nat.lt_succ_iff]
          exact ⟨fun ⟨i, hi, hix⟩ ↦ hi.eq_or_lt.elim (fun h ↦ Or.inl (h ▸ hix))
            (fun h ↦ Or.inr ⟨i, h, hix⟩),
            fun h ↦ h.elim (fun h ↦ ⟨M, le_rfl, h⟩) fun ⟨i, hi, hix⟩ ↦ ⟨i, hi.le, hix⟩⟩]
        exact ((by fun_prop : Continuous (θSeg M)).continuousOn.congr
          (hθ_eqOn M)).union_of_isClosed ih
          isClosed_Icc (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc)
    obtain ⟨N, hN⟩ := (ha_tend.eventually (gt_mem_nhds ht₀.1)).exists
    have hN1 : a (N + 1) < t₀ := (ha_anti (Nat.lt_succ_self N)).trans hN
    have hsub : Ioc (a (N + 1)) (a 0) ⊆ ⋃ j ∈ Finset.range (N + 1), Icc (a (j + 1)) (a j) := by
      intro t ht; have ht_pos : 0 < t := (ha_pos (N + 1)).trans ht.1
      set k := Nat.find (hex_k t ht_pos) with hk_eq
      have hhi : t ≤ a k := by
        rcases k with _ | m
        · exact ht.2
        · exact (lt_of_not_ge (Nat.find_min (hex_k t ht_pos)
            (hk_eq.symm ▸ Nat.lt_succ_self m))).le
      exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.find_min' (hex_k t ht_pos) ht.1.le)),
        Nat.find_spec (hex_k t ht_pos), hhi⟩
    have hnhds : Ioc (a (N + 1)) (a 0) ∈ 𝓝[Ioc 0 (a 0)] t₀ := by
      rw [show Ioc (a (N + 1)) (a 0) = Ioc 0 (a 0) ∩ Ioi (a (N + 1)) by
        ext x; simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(ha_pos (N + 1)).trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩]
      exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hN1)
    exact (((hcont_union (N + 1)).mono hsub).continuousWithinAt ⟨hN1, ht₀.2⟩).mono_of_mem_nhdsWithin
      hnhds
  refine ⟨θ, hθ_cont, fun k ↦ ?_⟩
  have hθk : θ (a k) = θpt k := by
    rw [hθ_eqOn k ⟨(ha_anti (Nat.lt_succ_self k)).le, le_rfl⟩, hθSeg_right k]
  rw [hθk]
  exact ⟨by rw [Complex.cos_arg (norm_ne_zero_iff.mp (by rw [hz_norm k]; exact one_ne_zero)),
      hz_norm k, div_one],
    by rw [Complex.sin_arg, hz_norm k, div_one]⟩

private lemma betaHorn_exists_normArc_through_seq {β ε₀ : ℝ} (hβ : 0 < β) (hε₀ : 0 < ε₀)
    {a : ℕ → ℝ} (ha_anti : StrictAnti a) (ha_pos : ∀ k, 0 < a k) (ha0 : a 0 ≤ ε₀)
    (ha_tend : Tendsto a atTop (𝓝 0)) {y : ℕ → EuclideanSpace ℝ (Fin 3)}
    (hy_mem : ∀ k, y k ∈ betaHorn β) (hy_norm : ∀ k, ‖y k‖ = a k) :
    ∃ δ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsNormArcIn (betaHorn β ∩ closedBall 0 ε₀) δ ∧ ∀ k, δ (a k) = y k := by
  obtain ⟨ρ, hρ_cont, _, hρ_eq, hρ_pos⟩ := betaHorn_z_reparam hβ hε₀
  have ha_le_eps (k : ℕ) : a k ≤ ε₀ := (ha_anti.antitone (Nat.zero_le k)).trans ha0
  have hr_eq (k : ℕ) : y k 2 = ρ (a k) := by
    have hyk := mem_betaHorn_iff.mp (hy_mem k)
    have hsq : (y k 2) ^ (2 * β) + (y k 2) ^ 2 = (a k) ^ 2 := by
      have hn : ‖y k‖ ^ 2 = (a k) ^ 2 := by rw [hy_norm k]
      rw [norm_sq_fin3] at hn; linarith [hyk.1]
    exact betaHorn_z_eq_of_rpow_add_sq_eq hβ hyk.2 (hρ_eq (a k) ⟨(ha_pos k).le, ha_le_eps k⟩).1
      hsq (hρ_eq (a k) ⟨(ha_pos k).le, ha_le_eps k⟩).2
  have hy_pos (k : ℕ) : 0 < y k 2 := by rw [hr_eq k]; exact hρ_pos (a k) ⟨ha_pos k, ha_le_eps k⟩
  obtain ⟨θ, hθ_cont, hθ_trig⟩ :=
    betaHorn_piecewiseAngle_exists ha_anti ha_pos ha_tend hy_mem hy_pos
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ if t ≤ 0 then 0 else
    WithLp.toLp 2 ![(ρ t) ^ β * Real.cos (θ t), (ρ t) ^ β * Real.sin (θ t), ρ t]
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hδ_mem (t : ℝ) (ht : t ∈ Icc 0 (a 0)) :
      δ t ∈ betaHorn β ∩ closedBall 0 ε₀ ∧ ‖δ t‖ = t := by
    by_cases ht0 : t = 0
    · subst ht0; rw [hδ0, norm_zero]
      exact ⟨⟨mem_betaHorn_iff.mpr ⟨by simp [Real.zero_rpow (by positivity : 2 * β ≠ 0)], le_rfl⟩,
        mem_closedBall_zero_iff.mpr (by simpa using hε₀.le)⟩, rfl⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_eps : t ∈ Icc 0 ε₀ := ⟨ht.1, ht.2.trans ha0⟩
      have hδ_eq : δ t =
          WithLp.toLp 2 ![(ρ t) ^ β * Real.cos (θ t), (ρ t) ^ β * Real.sin (θ t), ρ t] := by
        simp [δ, not_le.mpr ht_pos]
      have hr_nonneg : 0 ≤ ρ t := (hρ_eq t ht_eps).1
      have hxy : ((ρ t) ^ β * Real.cos (θ t)) ^ 2 + ((ρ t) ^ β * Real.sin (θ t)) ^ 2 =
          (ρ t) ^ (2 * β) := by
        calc _ = ((ρ t) ^ β) ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
          _ = (ρ t) ^ (2 * β) := by
              rw [Real.cos_sq_add_sin_sq, mul_one, ← Real.rpow_two,
                ← Real.rpow_mul hr_nonneg, mul_comm]
      have hnorm : ‖δ t‖ = t := by
        rw [hδ_eq]; refine norm_fin3_eq_of_sq ht.1 ?_
        change ((ρ t) ^ β * Real.cos (θ t)) ^ 2 + ((ρ t) ^ β * Real.sin (θ t)) ^ 2 +
          (ρ t) ^ 2 = t ^ 2
        rw [hxy, (hρ_eq t ht_eps).2]
      exact ⟨⟨hδ_eq ▸ mem_betaHorn_iff.mpr ⟨hxy, hr_nonneg⟩,
        mem_closedBall_zero_iff.mpr (hnorm.symm ▸ ht_eps.2)⟩, hnorm⟩
  have hδ_cont : ContinuousOn δ (Icc 0 (a 0)) := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0; rw [ContinuousWithinAt, hδ0, tendsto_zero_iff_norm_tendsto_zero]
      have hev : (fun s : ℝ ↦ ‖δ s‖) =ᶠ[𝓝[Icc 0 (a 0)] 0] fun s ↦ s :=
        eventually_nhdsWithin_of_forall fun s hs ↦ (hδ_mem s hs).2
      exact continuousWithinAt_id.tendsto.congr' hev.symm
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hnhds : Ioc 0 (a 0) ∈ 𝓝[Icc 0 (a 0)] t := by
        rw [show Ioc 0 (a 0) = Icc 0 (a 0) ∩ Ioi 0 by
          ext x; simp only [mem_Ioc, mem_Icc, mem_inter_iff, mem_Ioi]
          exact ⟨fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
        exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds ht_pos)
      have hρ_ioc : ContinuousOn ρ (Ioc 0 (a 0)) :=
        hρ_cont.mono fun s hs ↦ ⟨hs.1.le, hs.2.trans ha0⟩
      have hδ_ioc : ContinuousOn (fun s ↦
          WithLp.toLp 2 ![(ρ s) ^ β * Real.cos (θ s), (ρ s) ^ β * Real.sin (θ s), ρ s])
          (Ioc 0 (a 0)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn
          (continuousOn_pi.mpr fun i ↦ by
            fin_cases i
            · exact (hρ_ioc.rpow_const fun _ _ ↦ Or.inr hβ.le).mul
                (Real.continuous_cos.comp_continuousOn hθ_cont)
            · exact (hρ_ioc.rpow_const fun _ _ ↦ Or.inr hβ.le).mul
                (Real.continuous_sin.comp_continuousOn hθ_cont)
            · exact hρ_ioc)
      exact ((hδ_ioc.congr fun s hs ↦ by simp [δ, not_le.mpr hs.1]).continuousWithinAt
        ⟨ht_pos, ht.2⟩).mono_of_mem_nhdsWithin hnhds
  refine ⟨δ, ⟨hδ0, a 0, ha_pos 0, hδ_cont, hδ_mem⟩, fun k ↦ ?_⟩
  have hk_pos : 0 < a k := ha_pos k
  have hmul : (y k 2) ^ β * (y k 2) ^ (-β) = 1 := by
    rw [← Real.rpow_add (hy_pos k), add_neg_cancel, Real.rpow_zero]
  dsimp only [δ]; simp only [not_le.mpr hk_pos, ↓reduceIte]
  ext i; fin_cases i
  · change (ρ (a k)) ^ β * Real.cos (θ (a k)) = y k 0
    rw [← hr_eq k, (hθ_trig k).1, ← mul_assoc, hmul, one_mul]
  · change (ρ (a k)) ^ β * Real.sin (θ (a k)) = y k 1
    rw [← hr_eq k, (hθ_trig k).2, ← mul_assoc, hmul, one_mul]
  · change ρ (a k) = y k 2; exact (hr_eq k).symm

private lemma posTangentConeAt_subset_betaHorn_of_hornicLinkHomotopy {β ε₀ : ℝ} (hβ : 1 < β)
    (hε₀ : 0 < ε₀) {Φ : EuclideanSpace ℝ (Fin 3) → unitInterval → EuclideanSpace ℝ (Fin 3)}
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) ((betaHorn β ∩ closedBall 0 ε₀) ×ˢ univ))
    (hΦ_norm : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, ∀ s : unitInterval, ‖Φ y s‖ = ‖y‖)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU_hornic : IsHornicNeighborhood slitAmbient3D (betaHorn β ∩ closedBall 0 ε₀) U)
    (hΦ_U : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, ∀ s : unitInterval, Φ y s ∈ U) :
    posTangentConeAt ((fun y ↦ Φ y 1) '' (betaHorn β ∩ closedBall 0 ε₀)) 0 ⊆
      posTangentConeAt (betaHorn β) 0 := by
  let Y₀ : Set (EuclideanSpace ℝ (Fin 3)) := betaHorn β ∩ closedBall 0 ε₀
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  intro v hv
  rcases eq_or_ne v 0 with rfl | hv_ne
  · rw [posTangentConeAt_zero_betaHorn hβ]; exact ⟨rfl, rfl, le_rfl⟩
  · set u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨‖v‖⁻¹ • v,
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])⟩
    obtain ⟨p, hp_mem, hp_tend⟩ :=
      mem_closure_iff_seq_limit.mp ((mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hv_ne).mp hv)
    let s : ℕ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun n ↦ (p n).1
    let t : ℕ → ℝ := fun n ↦ (p n).2
    have ht_pos (n : ℕ) : 0 < t n := (hp_mem n).2.2
    have ht_tend : Tendsto t atTop (𝓝 0) := continuous_snd.continuousAt.tendsto.comp hp_tend
    have hs_tend : Tendsto (fun n ↦ (s n : EuclideanSpace ℝ (Fin 3))) atTop
        (𝓝 (u : EuclideanSpace ℝ (Fin 3))) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hp_tend
    have hy_ex (n : ℕ) : ∃ y ∈ Y₀, Φ y 1 = t n • (s n : EuclideanSpace ℝ (Fin 3)) := by
      rcases (hp_mem n).1.1 with ⟨y, hy, hy_eq⟩; exact ⟨y, hy, hy_eq⟩
    choose y hy_mem hy_eq using hy_ex
    have hy_norm (n : ℕ) : ‖y n‖ = t n := by
      have h1 := (hΦ_norm (y n) (hy_mem n) 1).symm.trans (congrArg norm (hy_eq n))
      rwa [norm_smul, Real.norm_of_nonneg (ht_pos n).le, mem_sphere_zero_iff_norm.mp (s n).2,
        mul_one] at h1
    have hex_next : ∀ m : ℕ, ∃ n > m, t n < t m := fun m ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_tend.eventually (gt_mem_nhds (ht_pos m)))
      exact ⟨max N (m + 1), by omega, hN _ (le_max_left _ _)⟩
    let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hex_next prev)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (hex_next (φ k))).1
    have ha_anti : StrictAnti (t ∘ φ) := strictAnti_nat_of_succ_lt fun k ↦
      (Classical.choose_spec (hex_next (φ k))).2
    have ha0 : (t ∘ φ) 0 ≤ ε₀ := by
      change t 0 ≤ ε₀; rw [← hy_norm 0]; exact mem_closedBall_zero_iff.mp (hy_mem 0).2
    obtain ⟨δ, ⟨hδ0, a0, ha0_pos, hδ_cont, hδ_mem⟩, hδ_at⟩ :=
      betaHorn_exists_normArc_through_seq (by linarith : 0 < β) hε₀ ha_anti
        (fun k ↦ ht_pos (φ k)) ha0 (ht_tend.comp hφ_strict.tendsto_atTop)
        (fun k ↦ (hy_mem (φ k)).1) (fun k ↦ hy_norm (φ k))
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ Φ (δ r) 1
    have hγ0 : γ 0 = 0 := norm_eq_zero.mp <| by
      change ‖Φ (δ 0) 1‖ = 0
      rw [hΦ_norm (δ 0) (hδ_mem 0 ⟨le_rfl, ha0_pos.le⟩).1 1, (hδ_mem 0 ⟨le_rfl, ha0_pos.le⟩).2]
    have hγ_arc : IsNormArcIn (closure U) γ :=
      ⟨hγ0, a0, ha0_pos, hΦ_cont.comp (hδ_cont.prodMk continuousOn_const) fun r hr ↦
        ⟨(hδ_mem r hr).1, trivial⟩, fun r hr ↦ ⟨subset_closure (hΦ_U (δ r) (hδ_mem r hr).1 1),
        (hΦ_norm (δ r) (hδ_mem r hr).1 1).trans (hδ_mem r hr).2⟩⟩
    obtain ⟨η, hη⟩ := lt_iSup_iff.mp
      (hU_hornic.one_lt_hausdorffArcDist.trans_le ((min_le_right _ _).trans (iInf₂_le γ hγ_arc)))
    obtain ⟨hη_arc, h1_inner⟩ := lt_iSup_iff.mp hη
    have hη_cone := betaHorn_order_ray hβ η (hη_arc.mono fun p hp ↦
      ⟨(mem_betaHorn_iff.mp hp.1).1.le, (mem_betaHorn_iff.mp hp.1).2⟩)
    have h1_ray : (1 : EReal) < outerTord γ (fun r ↦ r • e₂) :=
      (lt_min (h1_inner.trans_le (innerTord_le_outerTord slitAmbient3D γ η))
        ((EReal.coe_lt_coe_iff.mpr hβ).trans_le hη_cone)).trans_le (outerTord_triangle γ η _)
    have he₂_tend : Tendsto (fun r : ℝ ↦ r⁻¹ • (r • e₂)) (𝓝[>] 0) (𝓝 e₂) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
        dsimp only; rw [inv_smul_smul₀ (mem_Ioi.mp hr).ne'])
    have h1_ray' : (1 : EReal) < outerTord (fun r ↦ r • e₂) γ := by
      rw [outerTord_comm]; exact h1_ray
    have hγ_tend : Tendsto (fun r : ℝ ↦ r⁻¹ • γ r) (𝓝[>] 0) (𝓝 e₂) :=
      tendsto_unit_of_one_lt_outerTord h1_ray' he₂_tend
    have ha_within : Tendsto (t ∘ φ) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨ht_tend.comp hφ_strict.tendsto_atTop, Eventually.of_forall fun k ↦ ht_pos (φ k)⟩
    have hseq1 : Tendsto (fun k ↦ (s (φ k) : EuclideanSpace ℝ (Fin 3))) atTop (𝓝 e₂) :=
      (hγ_tend.comp ha_within).congr fun k ↦ by
        change (t (φ k))⁻¹ • Φ (δ (t (φ k))) 1 = (s (φ k) : EuclideanSpace ℝ (Fin 3))
        have hδk : δ (t (φ k)) = y (φ k) := hδ_at k
        rw [hδk, hy_eq (φ k), inv_smul_smul₀ (ht_pos (φ k)).ne']
    have hu_eq : (u : EuclideanSpace ℝ (Fin 3)) = e₂ :=
      tendsto_nhds_unique (hs_tend.comp hφ_strict.tendsto_atTop) hseq1
    have hv_eq : v = ‖v‖ • e₂ :=
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv_ne) v).symm.trans (congrArg (‖v‖ • ·) hu_eq)
    rw [posTangentConeAt_zero_betaHorn hβ, hv_eq]
    exact ⟨by simp [e₂], by simp [e₂], by simp [e₂]⟩

private lemma slit_xy_ne_zero_of_norm_eq {U : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 < t) (hpslit : p ∈ slitAmbient3D)
    (hpU : p ∈ U) (hpnorm : ‖p‖ = t) (hsouth : WithLp.toLp 2 ![0, 0, -t] ∉ U) :
    (p 0, p 1) ≠ (0, 0) := fun h0 ↦ by
  have h00 : p 0 = 0 := (Prod.ext_iff.mp h0).1; have h01 : p 1 = 0 := (Prod.ext_iff.mp h0).2
  have hsq : p 2 ^ 2 = t ^ 2 := by
    have hn : ‖p‖ ^ 2 = t ^ 2 := by rw [hpnorm]
    rw [norm_sq_fin3, h00, h01] at hn; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact mem_slitAmbient3D_iff.mp hpslit ⟨h00, h01, hpos ▸ ht⟩
  · exact hsouth (by
      have hpeq : p = WithLp.toLp 2 ![0, 0, -t] := by ext i; fin_cases i <;> simp [h00, h01, hneg]
      exact hpeq ▸ hpU)

private noncomputable def suspθ (a b t : ℝ) : ℝ := Real.pi * (t - a) / (b - a)

private lemma suspθ_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    suspθ a b t ∈ Icc 0 Real.pi :=
  ⟨div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.1)) (sub_pos.mpr hab).le,
   (div_le_iff₀ (sub_pos.mpr hab)).mpr
     (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) Real.pi_pos.le)⟩

private lemma sin_suspθ_eq_zero_iff {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    Real.sin (suspθ a b t) = 0 ↔ t = a ∨ t = b := by
  have hm := suspθ_mem_Icc hab ht
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl
    · simp [suspθ]
    · simp [suspθ, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]⟩
  rw [Real.sin_eq_zero_iff] at h; rcases h with ⟨k, hk⟩
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (by nlinarith [Real.pi_pos, hm.1] : 0 ≤ (k : ℝ))
  have hk1 : k ≤ 1 := by exact_mod_cast (by nlinarith [Real.pi_pos, hm.2] : (k : ℝ) ≤ 1)
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left; simp only [Int.cast_zero, zero_mul] at hk
    have h1 := (div_eq_zero_iff.mp hk.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith [(mul_eq_zero.mp h1).resolve_left Real.pi_pos.ne']
  · right; simp only [Int.cast_one, one_mul] at hk
    have h1 := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hk.symm
    linarith [mul_left_cancel₀ Real.pi_pos.ne' h1]

private noncomputable def sphereSuspension (a b : ℝ) :
    C(Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := ⟨WithLp.toLp 2 ![Real.sin (suspθ a b p.1.1) * p.2.1 0,
      Real.sin (suspθ a b p.1.1) * p.2.1 1, Real.cos (suspθ a b p.1.1)], by
    rw [mem_sphere_zero_iff_norm]
    have hu_sq : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp p.2.2)
      rwa [norm_sq_fin2, one_pow] at hn
    refine norm_fin3_eq_of_sq zero_le_one ?_
    change (Real.sin (suspθ a b p.1.1) * p.2.1 0) ^ 2 +
      (Real.sin (suspθ a b p.1.1) * p.2.1 1) ^ 2 + Real.cos (suspθ a b p.1.1) ^ 2 = 1 ^ 2
    calc _ = Real.sin (suspθ a b p.1.1) ^ 2 * (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) +
            Real.cos (suspθ a b p.1.1) ^ 2 := by ring
      _ = 1 := by rw [hu_sq, mul_one, Real.sin_sq_add_cos_sq]
      _ = 1 ^ 2 := (one_pow 2).symm⟩
  continuous_toFun := by
    have hθ : Continuous (fun p : Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        suspθ a b p.1.1) :=
      (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub
        continuous_const)).div_const _
    have hc (j : Fin 2) : Continuous (fun p : Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.2.1 j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
        (continuous_subtype_val.comp continuous_snd)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (Real.continuous_sin.comp hθ).mul (hc 0)
      · exact (Real.continuous_sin.comp hθ).mul (hc 1)
      · exact Real.continuous_cos.comp hθ)).subtype_mk _

private lemma sphereSuspension_surjective {a b : ℝ} (hab : a < b) :
    Function.Surjective (sphereSuspension a b) := fun w ↦ by
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have hn := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rwa [norm_sq_fin3, one_pow] at hn
  have hw2_le : -1 ≤ w.1 2 ∧ w.1 2 ≤ 1 :=
    abs_le_of_sq_le_sq' (by linarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]) zero_le_one
  let α : ℝ := Real.arccos (w.1 2)
  have hα_mem : 0 ≤ α ∧ α ≤ Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  let t : ℝ := a + (b - a) * (α / Real.pi)
  have ht_mem : t ∈ Icc a b :=
    ⟨by nlinarith [div_nonneg hα_mem.1 Real.pi_pos.le, sub_nonneg.mpr hab.le],
     by have : α / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hα_mem.2
        nlinarith [sub_nonneg.mpr hab.le]⟩
  have hθ_eq : suspθ a b t = α := by
    dsimp only [suspθ, t]; rw [add_sub_cancel_left, mul_comm Real.pi, mul_assoc,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab.ne'), div_mul_cancel₀ _ Real.pi_pos.ne']
  have hcos_eq : Real.cos (suspθ a b t) = w.1 2 := hθ_eq ▸ Real.cos_arccos hw2_le.1 hw2_le.2
  have hsin_eq : Real.sin (suspθ a b t) = Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2) := by
    rw [hθ_eq, Real.sin_arccos, show 1 - w.1 2 ^ 2 = w.1 0 ^ 2 + w.1 1 ^ 2 by linarith]
  by_cases hxy0 : w.1 0 ^ 2 + w.1 1 ^ 2 = 0
  · have hw0 : w.1 0 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    have hw1 : w.1 1 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    rw [hxy0, Real.sqrt_zero] at hsin_eq
    refine ⟨(⟨t, ht_mem⟩, ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩),
      Subtype.ext ?_⟩
    ext i; fin_cases i <;> simp [sphereSuspension, hsin_eq, hcos_eq, hw0, hw1]
  · have hxy_pos : 0 < w.1 0 ^ 2 + w.1 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy0)
    let r := Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
    let u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![w.1 0 / r, w.1 1 / r], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2 ![w.1 0 / r, w.1 1 / r]‖ ^ 2 = 1 := by
        rw [norm_sq_fin2]; change (w.1 0 / r) ^ 2 + (w.1 1 / r) ^ 2 = 1
        have hr_sq : r ^ 2 = w.1 0 ^ 2 + w.1 1 ^ 2 := Real.sq_sqrt hxy_pos.le
        field_simp [hr_pos.ne']; exact hr_sq.symm
      nlinarith [norm_nonneg (WithLp.toLp 2 ![w.1 0 / r, w.1 1 / r])]⟩
    refine ⟨(⟨t, ht_mem⟩, u), Subtype.ext ?_⟩
    ext i; fin_cases i
    · change Real.sin (suspθ a b t) * (w.1 0 / r) = w.1 0
      rw [hsin_eq]; exact mul_div_cancel₀ _ hr_pos.ne'
    · change Real.sin (suspθ a b t) * (w.1 1 / r) = w.1 1
      rw [hsin_eq]; exact mul_div_cancel₀ _ hr_pos.ne'
    · exact hcos_eq

private lemma sphereSuspension_eq_iff {a b : ℝ} (hab : a < b)
    {p₁ p₂ : Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (heq : sphereSuspension a b p₁ = sphereSuspension a b p₂) :
    p₁.1 = p₂.1 ∧ (p₁.1.1 = a ∨ p₁.1.1 = b ∨ p₁.2 = p₂.2) := by
  have hcos : Real.cos (suspθ a b p₁.1.1) = Real.cos (suspθ a b p₂.1.1) :=
    congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 2) heq
  have hθ_eq := Real.strictAntiOn_cos.injOn (suspθ_mem_Icc hab p₁.1.2)
    (suspθ_mem_Icc hab p₂.1.2) hcos
  have h1 : p₁.1.1 - a = p₂.1.1 - a :=
    mul_left_cancel₀ Real.pi_pos.ne' ((div_left_inj₀ (sub_ne_zero.mpr hab.ne')).mp hθ_eq)
  have ht_eq : p₁.1 = p₂.1 := Subtype.ext (by linarith)
  refine ⟨ht_eq, ?_⟩
  by_cases hsin : Real.sin (suspθ a b p₁.1.1) = 0
  · rcases (sin_suspθ_eq_zero_iff hab p₁.1.2).mp hsin with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · refine Or.inr (Or.inr (Subtype.ext ?_))
    ext j; fin_cases j
    · exact mul_left_cancel₀ hsin (by
        simpa [sphereSuspension, ht_eq] using
          congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 0) heq)
    · exact mul_left_cancel₀ hsin (by
        simpa [sphereSuspension, ht_eq] using
          congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 1) heq)

private noncomputable def pinchCylMap (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (‖p‖, ((‖p‖ - a) * (b - ‖p‖)) • p)

private lemma continuous_pinchCylMap (a b : ℝ) : Continuous (pinchCylMap a b) :=
  continuous_norm.prodMk
    (((continuous_norm.sub continuous_const).mul
      (continuous_const.sub continuous_norm)).smul continuous_id)

private noncomputable def pinchCylCover (a b : ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))) :
    ℕ → Set (pinchCylMap a b '' K) :=
  let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 2)
  fun i ↦ match i with
    | 0 => {z | z.1.1 = a}
    | 1 => {z | z.1.1 = b}
    | n + 2 => {z | a + δ n ≤ z.1.1 ∧ z.1.1 ≤ b - δ n}

private lemma pinchCylCover_spec {a b : ℝ} (hab : a < b)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK_closed : IsClosed K) (hK_comp : IsCompact K)
    (hK_dim : HasCoveringDimLT K 2) (hK_norm : ∀ p ∈ K, a ≤ ‖p‖ ∧ ‖p‖ ≤ b) :
    (∀ i, IsClosed (pinchCylCover a b K i)) ∧
      (⋃ i, pinchCylCover a b K i) = univ ∧
      (∀ i, HasCoveringDimLT (pinchCylCover a b K i) 2) := by
  let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 2)
  let F := pinchCylCover a b K
  refine ⟨fun i ↦ ?_, eq_univ_of_forall fun ⟨z, ⟨p, hpK, hp_eq⟩⟩ ↦ ?_, fun i ↦ ?_⟩
  · have hc : Continuous (fun z : pinchCylMap a b '' K ↦ z.1.1) :=
      continuous_fst.comp continuous_subtype_val
    rcases i with _ | _ | n
    · exact isClosed_eq hc continuous_const
    · exact isClosed_eq hc continuous_const
    · exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · subst hp_eq; rw [mem_iUnion]
    by_cases hpa : ‖p‖ = a
    · exact ⟨0, hpa⟩
    · by_cases hpb : ‖p‖ = b
      · exact ⟨1, hpb⟩
      · let m : ℝ := min (‖p‖ - a) (b - ‖p‖)
        have hm_pos : 0 < m := lt_min
          (sub_pos.mpr (lt_of_le_of_ne (hK_norm p hpK).1 (Ne.symm hpa)))
          (sub_pos.mpr (lt_of_le_of_ne (hK_norm p hpK).2 hpb))
        obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / m)
        have hδ_lt : δ n < m := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2), mul_comm]
          exact (div_lt_iff₀ hm_pos).mp (by linarith)
        exact ⟨n + 2, by dsimp only [F, pinchCylCover, pinchCylMap]
                         linarith [hδ_lt.le.trans (min_le_left _ _)],
          by dsimp only [F, pinchCylCover, pinchCylMap]
             linarith [hδ_lt.le.trans (min_le_right _ _)]⟩
  · have hsub_pt {c : ℝ} (hc : c = a ∨ c = b) :
        Subsingleton {z : pinchCylMap a b '' K | z.1.1 = c} :=
      ⟨fun ⟨⟨z₁, ⟨p₁, _, hp₁⟩⟩, h1⟩ ⟨⟨z₂, ⟨p₂, _, hp₂⟩⟩, h2⟩ ↦ by
        subst hp₁; subst hp₂; change ‖p₁‖ = c at h1; change ‖p₂‖ = c at h2
        apply Subtype.ext; apply Subtype.ext; dsimp only [pinchCylMap]
        rcases hc with rfl | rfl <;> simp [h1, h2]⟩
    rcases i with _ | _ | n
    · have : Subsingleton (F 0) := hsub_pt (Or.inl rfl)
      exact (hasCoveringDimLE_zero_of_subsingleton (F 0)).mono (by decide)
    · have : Subsingleton (F 1) := hsub_pt (Or.inr rfl)
      exact (hasCoveringDimLE_zero_of_subsingleton (F 1)).mono (by decide)
    · let Kn : Set (EuclideanSpace ℝ (Fin 3)) := K ∩ {p | a + δ n ≤ ‖p‖ ∧ ‖p‖ ≤ b - δ n}
      have hKn_closed : IsClosed Kn := hK_closed.inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
      have : CompactSpace Kn :=
        isCompact_iff_compactSpace.mp (hK_comp.of_isClosed_subset hKn_closed inter_subset_left)
      let en : Kn → F (n + 2) := fun p ↦ ⟨⟨pinchCylMap a b p.1, ⟨p.1, p.2.1, rfl⟩⟩, p.2.2⟩
      have hen_cont : Continuous en :=
        (((continuous_pinchCylMap a b).comp continuous_subtype_val).subtype_mk _).subtype_mk _
      have hen_bij : Function.Bijective en := ⟨fun p₁ p₂ heq ↦ by
        have hψeq : pinchCylMap a b p₁.1 = pinchCylMap a b p₂.1 :=
          congrArg (fun x : F (n + 2) ↦ x.1.1) heq
        have hnorm_eq : ‖p₁.1‖ = ‖p₂.1‖ := congrArg Prod.fst hψeq
        have hsmul_eq : ((‖p₁.1‖ - a) * (b - ‖p₁.1‖)) • p₁.1 =
            ((‖p₂.1‖ - a) * (b - ‖p₂.1‖)) • p₂.1 := congrArg Prod.snd hψeq
        rw [← hnorm_eq] at hsmul_eq
        have hδn : 0 < δ n := div_pos (sub_pos.mpr hab) (by positivity)
        have hmul_pos : 0 < (‖p₁.1‖ - a) * (b - ‖p₁.1‖) :=
          mul_pos (by linarith [p₁.2.2.1]) (by linarith [p₁.2.2.2])
        exact Subtype.ext (smul_right_injective _ hmul_pos.ne' hsmul_eq),
        fun ⟨⟨z, ⟨p, hpK, hp_eq⟩⟩, hFmem⟩ ↦ by subst hp_eq; exact ⟨⟨p, hpK, hFmem⟩, rfl⟩⟩
      let homeo := (Equiv.ofBijective en hen_bij).toHomeomorphOfContinuousClosed
        hen_cont hen_cont.isClosedMap
      exact (homeo.hasCoveringDimLT 2).mp
        (hKn_closed.hasCoveringDimLT_of_subset inter_subset_left hK_dim)

private noncomputable def cylHorizNorm (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (w 0 ^ 2 + w 1 ^ 2)

private noncomputable def pinchSphereProjFun (a b : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let t := z.1; let w := z.2; let r := cylHorizNorm w
  if r = 0 then WithLp.toLp 2 ![0, 0, Real.cos (suspθ a b t)]
  else WithLp.toLp 2 ![Real.sin (suspθ a b t) * (w 0 / r),
    Real.sin (suspθ a b t) * (w 1 / r), Real.cos (suspθ a b t)]

private lemma pinchSphereProjFun_boundary {a b : ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK_xy_ne : ∀ p ∈ K, (p 0, p 1) ≠ (0, 0)) {z : pinchCylMap a b '' K}
    (hz : cylHorizNorm z.1.2 = 0) : z.1.1 = a ∨ z.1.1 = b := by
  rcases z.2 with ⟨p, hpK, hp_eq⟩
  have hw_sq : z.1.2 0 ^ 2 + z.1.2 1 ^ 2 = 0 := by
    have hsq := congrArg (· ^ 2) hz
    rwa [cylHorizNorm, Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsq
  have hw0 : ((‖p‖ - a) * (b - ‖p‖)) * p 0 = 0 := by
    have : z.1.2 0 = 0 := by nlinarith [sq_nonneg (z.1.2 0), sq_nonneg (z.1.2 1)]
    simpa [← hp_eq, pinchCylMap] using this
  have hw1 : ((‖p‖ - a) * (b - ‖p‖)) * p 1 = 0 := by
    have : z.1.2 1 = 0 := by nlinarith [sq_nonneg (z.1.2 0), sq_nonneg (z.1.2 1)]
    simpa [← hp_eq, pinchCylMap] using this
  by_cases hc : (‖p‖ - a) * (b - ‖p‖) = 0
  · rw [← hp_eq]; dsimp only [pinchCylMap]
    rcases mul_eq_zero.mp hc with h1 | h2 <;> [left; right] <;> linarith
  · exact False.elim (hK_xy_ne p hpK (Prod.ext (mul_eq_zero.mp hw0 |>.resolve_left hc)
      (mul_eq_zero.mp hw1 |>.resolve_left hc)))

private lemma pinchSphereProjFun_mem_sphere {a b : ℝ} (hab : a < b)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK_xy_ne : ∀ p ∈ K, (p 0, p 1) ≠ (0, 0))
    (z : pinchCylMap a b '' K) :
    pinchSphereProjFun a b z.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]; refine norm_fin3_eq_of_sq zero_le_one ?_
  dsimp only [pinchSphereProjFun]
  split_ifs with hr
  · rcases pinchSphereProjFun_boundary hK_xy_ne hr with hza | hzb
    · simp [suspθ, hza]
    · simp [suspθ, hzb, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
  · have hsum_sq : (z.1.2 0 / cylHorizNorm z.1.2) ^ 2 +
        (z.1.2 1 / cylHorizNorm z.1.2) ^ 2 = 1 := by
      have hr_sq : cylHorizNorm z.1.2 ^ 2 = z.1.2 0 ^ 2 + z.1.2 1 ^ 2 :=
        Real.sq_sqrt (by positivity)
      field_simp [hr]; exact hr_sq.symm
    change (Real.sin (suspθ a b z.1.1) * (z.1.2 0 / cylHorizNorm z.1.2)) ^ 2 +
      (Real.sin (suspθ a b z.1.1) * (z.1.2 1 / cylHorizNorm z.1.2)) ^ 2 +
      Real.cos (suspθ a b z.1.1) ^ 2 = 1 ^ 2
    calc _ = Real.sin (suspθ a b z.1.1) ^ 2 *
            ((z.1.2 0 / cylHorizNorm z.1.2) ^ 2 + (z.1.2 1 / cylHorizNorm z.1.2) ^ 2) +
            Real.cos (suspθ a b z.1.1) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hsum_sq, mul_one, Real.sin_sq_add_cos_sq, one_pow]

private lemma continuous_pinchSphereProjFun {a b : ℝ} (hab : a < b)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK_xy_ne : ∀ p ∈ K, (p 0, p 1) ≠ (0, 0)) :
    Continuous (fun z : pinchCylMap a b '' K ↦ pinchSphereProjFun a b z.1) := by
  rw [continuous_iff_continuousAt]; intro z
  have hcw (j : Fin 2) : Continuous (fun z' : pinchCylMap a b '' K ↦ z'.1.2 j.castSucc) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j.castSucc).comp
      (continuous_snd.comp continuous_subtype_val)
  have hr_cont : Continuous (fun z' : pinchCylMap a b '' K ↦ cylHorizNorm z'.1.2) :=
    Continuous.sqrt (((hcw 0).pow 2).add ((hcw 1).pow 2))
  have hθ_cont : Continuous (fun z' : pinchCylMap a b '' K ↦ suspθ a b z'.1.1) :=
    (continuous_const.mul ((continuous_fst.comp continuous_subtype_val).sub
      continuous_const)).div_const _
  by_cases hr : cylHorizNorm z.1.2 = 0
  · have hsin_z : Real.sin (suspθ a b z.1.1) = 0 := by
      rcases pinchSphereProjFun_boundary hK_xy_ne hr with hza | hzb
      · simp [suspθ, hza]
      · simp [suspθ, hzb, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
    have hcomp_bound (j : Fin 2) (z' : pinchCylMap a b '' K) :
        ‖pinchSphereProjFun a b z'.1 j.castSucc‖ ≤ |Real.sin (suspθ a b z'.1.1)| := by
      dsimp only [pinchSphereProjFun]
      split_ifs with hrz
      · fin_cases j <;> simp [abs_nonneg]
      · have hr_pos' : 0 < cylHorizNorm z'.1.2 :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrz)
        have hj_le : |z'.1.2 j.castSucc| ≤ cylHorizNorm z'.1.2 := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by fin_cases j <;> simp [sq_nonneg])
        have hdiv_le : |z'.1.2 j.castSucc / cylHorizNorm z'.1.2| ≤ 1 := by
          rw [abs_div, abs_of_pos hr_pos']; exact (div_le_one hr_pos').mpr hj_le
        have hmul_le : |Real.sin (suspθ a b z'.1.1) *
            (z'.1.2 j.castSucc / cylHorizNorm z'.1.2)| ≤ |Real.sin (suspθ a b z'.1.1)| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hdiv_le
        fin_cases j <;> exact hmul_le
    have hcomp_xy (j : Fin 2) : ContinuousAt
        (fun z' : pinchCylMap a b '' K ↦ pinchSphereProjFun a b z'.1 j.castSucc) z := by
      have hzj : pinchSphereProjFun a b z.1 j.castSucc = 0 := by
        dsimp only [pinchSphereProjFun]; simp only [hr, ↓reduceIte]
        fin_cases j <;> rfl
      rw [ContinuousAt, hzj, tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (hcomp_bound j)
        (by simpa [hsin_z] using
          (Real.continuous_sin.comp hθ_cont).abs.continuousAt (x := z) |>.tendsto)
    have hcomp2 :
        ContinuousAt (fun z' : pinchCylMap a b '' K ↦ pinchSphereProjFun a b z'.1 2) z := by
      have heq : (fun z' : pinchCylMap a b '' K ↦ pinchSphereProjFun a b z'.1 2) =
          fun z' ↦ Real.cos (suspθ a b z'.1.1) := by
        ext z'; dsimp only [pinchSphereProjFun]; split_ifs <;> rfl
      rw [heq]; exact (Real.continuous_cos.comp hθ_cont).continuousAt
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ by
        fin_cases i <;> [exact hcomp_xy 0; exact hcomp_xy 1; exact hcomp2])
  · have hnhds : {z' : pinchCylMap a b '' K | cylHorizNorm z'.1.2 ≠ 0} ∈ 𝓝 z :=
      (isOpen_ne.preimage hr_cont).mem_nhds hr
    have hf_loc : ContinuousAt (fun z' : pinchCylMap a b '' K ↦ WithLp.toLp 2
        ![Real.sin (suspθ a b z'.1.1) * (z'.1.2 0 / cylHorizNorm z'.1.2),
          Real.sin (suspθ a b z'.1.1) * (z'.1.2 1 / cylHorizNorm z'.1.2),
          Real.cos (suspθ a b z'.1.1)]) z :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.comp
        (continuousAt_pi.mpr fun i ↦ by
          fin_cases i
          · exact (Real.continuous_sin.comp hθ_cont).continuousAt.mul
              ((hcw 0).continuousAt.div hr_cont.continuousAt hr)
          · exact (Real.continuous_sin.comp hθ_cont).continuousAt.mul
              ((hcw 1).continuousAt.div hr_cont.continuousAt hr)
          · exact (Real.continuous_cos.comp hθ_cont).continuousAt)
    exact hf_loc.congr (Eventually.mono hnhds fun z' hz' ↦ by
      have hz'' : cylHorizNorm z'.1.2 ≠ 0 := hz'; simp [pinchSphereProjFun, hz''])

private noncomputable def pinchSphereProj {a b : ℝ} (hab : a < b)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK_xy_ne : ∀ p ∈ K, (p 0, p 1) ≠ (0, 0)) :
    C(pinchCylMap a b '' K, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun z ↦ ⟨pinchSphereProjFun a b z.1, pinchSphereProjFun_mem_sphere hab hK_xy_ne z⟩,
   (continuous_pinchSphereProjFun hab hK_xy_ne).subtype_mk _⟩

private lemma pinchSphereProj_eq_suspension_of_norm_eq {a b : ℝ} (hab : a < b)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK_xy_ne : ∀ p ∈ K, (p 0, p 1) ≠ (0, 0))
    (t : Icc a b) (w : EuclideanSpace ℝ (Fin 3)) (hw_norm : ‖w‖ = t.1)
    (hw_xy : (w 0, w 1) ≠ (0, 0)) (hz : pinchCylMap a b w ∈ pinchCylMap a b '' K)
    (hu : ‖(WithLp.toLp 2 ![w 0, w 1] : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
        (WithLp.toLp 2 ![w 0, w 1] : EuclideanSpace ℝ (Fin 2)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereSuspension a b (t, ⟨_, hu⟩) = pinchSphereProj hab hK_xy_ne ⟨pinchCylMap a b w, hz⟩ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w 0, w 1]
  let c : ℝ := (t.1 - a) * (b - t.1)
  have hc_nonneg : 0 ≤ c := mul_nonneg (sub_nonneg.mpr t.2.1) (sub_nonneg.mpr t.2.2)
  have hv_ne : v ≠ 0 := fun h0 ↦ hw_xy (Prod.ext (congrArg (· 0) h0) (congrArg (· 1) h0))
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hpc_eq : pinchCylMap a b w = (t.1, c • w) := by simp [pinchCylMap, hw_norm, c]
  have hr₂_eq : cylHorizNorm (pinchCylMap a b w).2 = c * ‖v‖ := by
    rw [hpc_eq, cylHorizNorm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.sqrt ((c * w 0) ^ 2 + (c * w 1) ^ 2) = c * Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
    rw [show (c * w 0) ^ 2 + (c * w 1) ^ 2 = c ^ 2 * (w 0 ^ 2 + w 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nonneg]
  have hxy (j : Fin 2) :
      (sphereSuspension a b (t, ⟨_, hu⟩)).1 j.castSucc =
        (pinchSphereProj hab hK_xy_ne ⟨pinchCylMap a b w, hz⟩).1 j.castSucc := by
    simp only [sphereSuspension, pinchSphereProj, ContinuousMap.coe_mk, pinchSphereProjFun]
    by_cases hc0 : c = 0
    · have hbd : t.1 = a ∨ t.1 = b := by
        rcases mul_eq_zero.mp hc0 with h1 | h2 <;> [left; right] <;> linarith
      have hsin : Real.sin (suspθ a b t.1) = 0 := (sin_suspθ_eq_zero_iff hab t.2).mpr hbd
      have hr0 : cylHorizNorm (pinchCylMap a b w).2 = 0 := by rw [hr₂_eq, hc0, zero_mul]
      simp only [hr0, ↓reduceIte]; fin_cases j <;> simp [hsin]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      have hr_ne : cylHorizNorm (pinchCylMap a b w).2 ≠ 0 := by rw [hr₂_eq]; positivity
      simp only [hr_ne, ↓reduceIte]; rw [hr₂_eq, hpc_eq]
      fin_cases j
      · change Real.sin (suspθ a b t.1) * (‖v‖⁻¹ * w 0) =
          Real.sin (suspθ a b t.1) * (c * w 0 / (c * ‖v‖))
        congr 1; field_simp [hc_pos.ne', hv_norm_pos.ne']
      · change Real.sin (suspθ a b t.1) * (‖v‖⁻¹ * w 1) =
          Real.sin (suspθ a b t.1) * (c * w 1 / (c * ‖v‖))
        congr 1; field_simp [hc_pos.ne', hv_norm_pos.ne']
  apply Subtype.ext; ext i; fin_cases i
  · exact hxy 0
  · exact hxy 1
  · simp only [sphereSuspension, pinchSphereProj, ContinuousMap.coe_mk, pinchSphereProjFun]
    split_ifs <;> simp [hpc_eq]

private noncomputable def betaHornCylEmb (β : ℝ) (ρ : ℝ → ℝ) {a b : ℝ}
    (p : Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ρ p.1.1 ^ β * p.2.1 0, ρ p.1.1 ^ β * p.2.1 1, ρ p.1.1]

private lemma continuous_betaHornCylEmb {β : ℝ} {ρ : ℝ → ℝ} {a b : ℝ}
    (hρ_cont : ContinuousOn ρ (Icc a b)) (hρ_pos : ∀ t ∈ Icc a b, 0 < ρ t) :
    Continuous (betaHornCylEmb β ρ (a := a) (b := b)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hρ_ab : Continuous (fun p : Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ρ p.1.1) :=
    hρ_cont.comp_continuous (continuous_subtype_val.comp continuous_fst) fun p ↦ p.1.2
  have hc (j : Fin 2) :
      Continuous (fun p : Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ p.2.1 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
      (continuous_subtype_val.comp continuous_snd)
  fin_cases i
  · exact (hρ_ab.rpow_const fun p ↦ Or.inl (hρ_pos p.1.1 p.1.2).ne').mul (hc 0)
  · exact (hρ_ab.rpow_const fun p ↦ Or.inl (hρ_pos p.1.1 p.1.2).ne').mul (hc 1)
  · exact hρ_ab

private lemma betaHornCylEmb_mem {β ε₀ a b : ℝ} (ha : 0 < a) (hb : b ≤ ε₀)
    {ρ : ℝ → ℝ} (hρ_eq : ∀ t ∈ Icc 0 ε₀, 0 ≤ ρ t ∧ ρ t ^ (2 * β) + ρ t ^ 2 = t ^ 2)
    (hρ_pos : ∀ t ∈ Ioc 0 ε₀, 0 < ρ t)
    (p : Icc a b × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    betaHornCylEmb β ρ p ∈ betaHorn β ∩ closedBall 0 ε₀ ∧ ‖betaHornCylEmb β ρ p‖ = p.1.1 := by
  have h := betaHorn_sphere_emb_mem (hρ_pos p.1.1 ⟨ha.trans_le p.1.2.1, p.1.2.2.trans hb⟩)
    (ha.le.trans p.1.2.1) (hρ_eq p.1.1 ⟨ha.le.trans p.1.2.1, p.1.2.2.trans hb⟩).2 p.2.2
  exact ⟨⟨h.1, mem_closedBall_zero_iff.mpr (h.2.symm ▸ (p.1.2.2.trans hb))⟩, h.2⟩

private lemma sphereSuspension_eq_of_eq_left {a b : ℝ} (hab : a < b)
    {t₁ t₂ : Icc a b} (ht : t₁ = t₂) (hbd : t₁.1 = a ∨ t₁.1 = b)
    (u₁ u₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereSuspension a b (t₁, u₁) = sphereSuspension a b (t₂, u₂) := by
  apply Subtype.ext; ext i; rcases hbd with ha | hb
  · fin_cases i <;> simp [sphereSuspension, ← ht, suspθ, ha]
  · fin_cases i <;>
      simp [sphereSuspension, ← ht, suspθ, hb, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]

private lemma suspension_normed_smul_eq {a b c : ℝ} (hc : 0 < c) (t : Icc a b)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v = c • u.1) (hvm : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereSuspension a b (t, ⟨‖v‖⁻¹ • v, hvm⟩) = sphereSuspension a b (t, u) := by
  have hnorm : ‖v‖ = c := by
    rw [hv, norm_smul, Real.norm_of_nonneg hc.le, norm_eq_of_mem_sphere u, mul_one]
  congr 2; apply Subtype.ext; change ‖v‖⁻¹ • v = u.1
  rw [hnorm, hv, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

private lemma slit_suspension_lift_contradiction {β ε₀ a b : ℝ} (hβ : 0 < β) (hε₀ : 0 < ε₀)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ ε₀)
    {Φ : EuclideanSpace ℝ (Fin 3) → unitInterval → EuclideanSpace ℝ (Fin 3)}
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) ((betaHorn β ∩ closedBall 0 ε₀) ×ˢ univ))
    (hΦ_zero : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, Φ y 0 = y)
    (hΦ_mem : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, ∀ s : unitInterval, Φ y s ∈ slitAmbient3D)
    (hΦ_norm : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, 0 < ‖y‖ →
      ∀ s : unitInterval, ‖Φ y s‖ = ‖y‖)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hΦ_U : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, ∀ s : unitInterval, Φ y s ∈ U)
    (hno : ∀ t ∈ Icc a b, WithLp.toLp 2 ![0, 0, -t] ∉ U)
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK_mem : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, ‖y‖ ∈ Icc a b → Φ y 1 ∈ K)
    (hK_xy_ne : ∀ p ∈ K, (p 0, p 1) ≠ (0, 0))
    (hπ'_null : (pinchSphereProj hab hK_xy_ne).Nullhomotopic) : False := by
  let S₁ := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let S₂ := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let q_S := sphereSuspension a b
  have hq_surj : Function.Surjective q_S := sphereSuspension_surjective hab
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hq_quot : IsQuotientMap q_S :=
    q_S.continuous.isClosedMap.isQuotientMap q_S.continuous hq_surj
  let qProd : C(I × (Icc a b × S₁), I × S₂) := ContinuousMap.prodMap (ContinuousMap.id I) q_S
  have hqProd_quot : IsQuotientMap qProd := qProd.continuous.isClosedMap.isQuotientMap
    qProd.continuous (Function.surjective_id.prodMap hq_surj)
  obtain ⟨ρ, hρ_cont, _, hρ_eq, hρ_pos⟩ := betaHorn_z_reparam hβ hε₀
  let emb : Icc a b × S₁ → EuclideanSpace ℝ (Fin 3) := betaHornCylEmb β ρ
  have hemb_cont : Continuous emb := continuous_betaHornCylEmb
    (hρ_cont.mono fun _ ht ↦ ⟨ha.le.trans ht.1, ht.2.trans hb⟩)
    fun _ ht ↦ hρ_pos _ ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have hemb_mem (p : Icc a b × S₁) :
      emb p ∈ betaHorn β ∩ closedBall 0 ε₀ ∧ ‖emb p‖ = p.1.1 :=
    betaHornCylEmb_mem ha hb hρ_eq hρ_pos p
  have hemb_pos (p : Icc a b × S₁) : 0 < ‖emb p‖ :=
    (hemb_mem p).2.symm ▸ (ha.trans_le p.1.2.1)
  have hΦ_emb_xy_ne (s : I) (p : Icc a b × S₁) : (Φ (emb p) s 0, Φ (emb p) s 1) ≠ (0, 0) :=
    slit_xy_ne_zero_of_norm_eq (ha.trans_le p.1.2.1) (hΦ_mem (emb p) (hemb_mem p).1 s)
      (hΦ_U (emb p) (hemb_mem p).1 s)
      ((hΦ_norm (emb p) (hemb_mem p).1 (hemb_pos p) s).trans (hemb_mem p).2) (hno p.1.1 p.1.2)
  let Φ_vec : I × (Icc a b × S₁) → EuclideanSpace ℝ (Fin 2) := fun q ↦
    WithLp.toLp 2 ![Φ (emb q.2) q.1 0, Φ (emb q.2) q.1 1]
  have hΦ_vec_ne (q : I × (Icc a b × S₁)) : Φ_vec q ≠ 0 := fun h0 ↦
    hΦ_emb_xy_ne q.1 q.2 (Prod.ext (congrArg (· 0) h0) (congrArg (· 1) h0))
  have hΦ_vec_cont : Continuous Φ_vec := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      have hΦ_emb_cont : Continuous (fun q : I × (Icc a b × S₁) ↦ Φ (emb q.2) q.1) :=
        hΦ_cont.comp_continuous ((hemb_cont.comp continuous_snd).prodMk continuous_fst)
          fun q ↦ ⟨(hemb_mem q.2).1, trivial⟩
      fin_cases i <;> exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp hΦ_emb_cont)
  let H₀ : C(I × (Icc a b × S₁), S₂) :=
    ⟨fun q ↦ q_S (q.2.1, ⟨‖Φ_vec q‖⁻¹ • Φ_vec q, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hΦ_vec_ne q))])⟩),
     q_S.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
       (((hΦ_vec_cont.norm.inv₀ fun q ↦ norm_ne_zero_iff.mpr (hΦ_vec_ne q)).smul
         hΦ_vec_cont).subtype_mk _))⟩
  have hH₀_fac : Function.FactorsThrough H₀ qProd := fun q₁ q₂ heq ↦ by
    obtain ⟨ht_eq, hcases⟩ := sphereSuspension_eq_iff hab (congrArg (fun x : I × S₂ ↦ x.2) heq)
    rcases hcases with ha_eq | hb_eq | hu_eq
    · exact sphereSuspension_eq_of_eq_left hab ht_eq (Or.inl ha_eq) _ _
    · exact sphereSuspension_eq_of_eq_left hab ht_eq (Or.inr hb_eq) _ _
    · have hfst : q₁.1 = q₂.1 := congrArg (fun x : I × S₂ ↦ x.1) heq
      have hsnd : q₁.2 = q₂.2 := Prod.ext ht_eq hu_eq
      rw [Prod.ext hfst hsnd]
  have hg₀_mem (p : Icc a b × S₁) : pinchCylMap a b (Φ (emb p) 1) ∈ pinchCylMap a b '' K :=
    ⟨Φ (emb p) 1, hK_mem (emb p) (hemb_mem p).1 ((hemb_mem p).2.symm ▸ p.1.2), rfl⟩
  let g₀ : C(Icc a b × S₁, pinchCylMap a b '' K) :=
    ⟨fun p ↦ ⟨pinchCylMap a b (Φ (emb p) 1), hg₀_mem p⟩,
     ((continuous_pinchCylMap a b).comp (hΦ_cont.comp_continuous (hemb_cont.prodMk continuous_const)
       fun p ↦ ⟨(hemb_mem p).1, trivial⟩)).subtype_mk _⟩
  have hg₀_fac : Function.FactorsThrough g₀ q_S := fun p₁ p₂ hq_eq ↦ by
    obtain ⟨ht_eq, hcases⟩ := sphereSuspension_eq_iff hab hq_eq
    rcases hcases with ha_eq | hb_eq | hu_eq
    · apply Subtype.ext
      change pinchCylMap a b (Φ (emb p₁) 1) = pinchCylMap a b (Φ (emb p₂) 1)
      dsimp only [pinchCylMap]
      rw [(hΦ_norm (emb p₁) (hemb_mem p₁).1 (hemb_pos p₁) 1).trans (hemb_mem p₁).2,
        (hΦ_norm (emb p₂) (hemb_mem p₂).1 (hemb_pos p₂) 1).trans (hemb_mem p₂).2,
        ← ht_eq, ha_eq]; simp
    · apply Subtype.ext
      change pinchCylMap a b (Φ (emb p₁) 1) = pinchCylMap a b (Φ (emb p₂) 1)
      dsimp only [pinchCylMap]
      rw [(hΦ_norm (emb p₁) (hemb_mem p₁).1 (hemb_pos p₁) 1).trans (hemb_mem p₁).2,
        (hΦ_norm (emb p₂) (hemb_mem p₂).1 (hemb_pos p₂) 1).trans (hemb_mem p₂).2,
        ← ht_eq, hb_eq]; simp
    · rw [Prod.ext ht_eq hu_eq]
  have hH₀_zero (p : Icc a b × S₁) : H₀ (0, p) = q_S p := by
    have hz := hΦ_zero (emb p) (hemb_mem p).1
    have hr_pos : 0 < ρ p.1.1 := hρ_pos p.1.1 ⟨ha.trans_le p.1.2.1, p.1.2.2.trans hb⟩
    exact suspension_normed_smul_eq (Real.rpow_pos_of_pos hr_pos β) p.1 p.2 (by
      dsimp only [Φ_vec]; rw [hz]; ext j; fin_cases j <;> simp [emb, betaHornCylEmb]) _
  let g' : C(S₂, pinchCylMap a b '' K) := hq_quot.lift g₀ hg₀_fac
  let Hfun : C(I × S₂, S₂) := hqProd_quot.lift H₀ hH₀_fac
  let H : ContinuousMap.Homotopy (ContinuousMap.id S₂) ((pinchSphereProj hab hK_xy_ne).comp g') :=
    { toContinuousMap := Hfun
      map_zero_left := fun x ↦ by
        obtain ⟨p, rfl⟩ := hq_surj x
        exact (congrFun (congrArg DFunLike.coe (hqProd_quot.lift_comp H₀ hH₀_fac)) (0, p)).trans
          (hH₀_zero p)
      map_one_left := fun x ↦ by
        obtain ⟨p, rfl⟩ := hq_surj x
        have h1 : H₀ (1, p) = pinchSphereProj hab hK_xy_ne (g₀ p) :=
          pinchSphereProj_eq_suspension_of_norm_eq hab hK_xy_ne p.1 (Φ (emb p) 1)
            ((hΦ_norm (emb p) (hemb_mem p).1 (hemb_pos p) 1).trans (hemb_mem p).2)
            (hΦ_emb_xy_ne 1 p) (hg₀_mem p) _
        exact (congrFun (congrArg DFunLike.coe (hqProd_quot.lift_comp H₀ hH₀_fac)) (1, p)).trans
          (h1.trans (congrArg (pinchSphereProj hab hK_xy_ne)
            (congrFun (congrArg DFunLike.coe (hq_quot.lift_comp g₀ hg₀_fac)) p).symm)) }
  rcases hπ'_null with ⟨c, ⟨hc⟩⟩
  exact not_nullhomotopic_id_sphere 3 ⟨c, ⟨H.trans (hc.compContinuousMap g')⟩⟩

private lemma exists_southPole_Icc_of_lt_two {β ε₀ : ℝ} (hβ : 1 < β) (hε₀ : 0 < ε₀)
    {Φ : EuclideanSpace ℝ (Fin 3) → unitInterval → EuclideanSpace ℝ (Fin 3)}
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) ((betaHorn β ∩ closedBall 0 ε₀) ×ˢ univ))
    (hΦ_zero : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, Φ y 0 = y)
    (hΦ_mem : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, ∀ s : unitInterval, Φ y s ∈ slitAmbient3D)
    (hΦ_norm : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, 0 < ‖y‖ →
      ∀ s : unitInterval, ‖Φ y s‖ = ‖y‖)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hΦ_U : ∀ y ∈ betaHorn β ∩ closedBall 0 ε₀, ∀ s : unitInterval, Φ y s ∈ U)
    (hY₁_lt2 : coveringDim ((fun y ↦ Φ y 1) '' (betaHorn β ∩ closedBall 0 ε₀)) < (2 : ℕ))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ ε₀) :
    ∃ t ∈ Icc a b, WithLp.toLp 2 ![0, 0, -t] ∈ U := by
  by_contra hno; simp only [not_exists, not_and] at hno
  let Y₀ : Set (EuclideanSpace ℝ (Fin 3)) := betaHorn β ∩ closedBall 0 ε₀
  let Y₁ : Set (EuclideanSpace ℝ (Fin 3)) := (fun y ↦ Φ y 1) '' Y₀
  have hY₀_comp : IsCompact Y₀ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) ε₀)
    |>.of_isClosed_subset ((isClosed_betaHorn (by linarith)).inter isClosed_closedBall)
    inter_subset_right
  have hY₁_comp : IsCompact Y₁ := by
    rw [show Y₁ = Function.uncurry Φ '' (Y₀ ×ˢ ({1} : Set unitInterval)) from by ext p; simp [Y₁]]
    exact (hY₀_comp.prod isCompact_singleton).image_of_continuousOn
      (hΦ_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Y₁ ∩ {p | a ≤ ‖p‖ ∧ ‖p‖ ≤ b}
  have hK_closed : IsClosed K := hY₁_comp.isClosed.inter
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  have hK_comp : IsCompact K := hY₁_comp.of_isClosed_subset hK_closed inter_subset_left
  have hK_dim : HasCoveringDimLT K 2 :=
    hK_closed.hasCoveringDimLT_of_subset inter_subset_left (coveringDim_lt_iff.mp hY₁_lt2)
  have hK_xy_ne : ∀ p ∈ K, (p 0, p 1) ≠ (0, 0) := fun p hp ↦ by
    rcases hp.1 with ⟨y, hy, rfl⟩
    exact slit_xy_ne_zero_of_norm_eq (ha.trans_le hp.2.1) (hΦ_mem y hy 1) (hΦ_U y hy 1) rfl
      (hno _ hp.2)
  have : CompactSpace (pinchCylMap a b '' K) :=
    isCompact_iff_compactSpace.mp (hK_comp.image (continuous_pinchCylMap a b))
  obtain ⟨hF_closed, hF_cov, hF_dim⟩ :=
    pinchCylCover_spec hab hK_closed hK_comp hK_dim fun _ hp ↦ hp.2
  have hπ'_null : (pinchSphereProj hab hK_xy_ne).Nullhomotopic :=
    nullhomotopic_sphere_of_countable_isClosed_cover hF_closed hF_cov hF_dim (by decide) _
  exact slit_suspension_lift_contradiction (K := K) (by linarith : 0 < β) hε₀ ha hab hb
    hΦ_cont hΦ_zero hΦ_mem hΦ_norm hΦ_U hno
    (fun y hy hy_norm ↦ by
      have hn := hΦ_norm y hy (ha.trans_le hy_norm.1) 1
      exact ⟨⟨y, hy, rfl⟩, ⟨hn.symm ▸ hy_norm.1, hn.symm ▸ hy_norm.2⟩⟩)
    hK_xy_ne hπ'_null

private lemma southPole_closure_of_exists_Icc {ε₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ a b : ℝ, 0 < a → a < b → b ≤ ε₀ →
      ∃ t ∈ Icc a b, WithLp.toLp 2 ![0, 0, -t] ∈ U) :
    ∀ t ∈ Ioc (0 : ℝ) ε₀, WithLp.toLp 2 ![0, 0, -t] ∈ closure U := fun t ht ↦ by
  let aseq : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
  have hpts (n : ℕ) : ∃ s ∈ Icc (aseq n) t, WithLp.toLp 2 ![0, 0, -s] ∈ U :=
    h (aseq n) t (mul_pos ht.1 (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))))
      (mul_lt_of_lt_one_right ht.1 (sub_lt_self 1 (by positivity))) ht.2
  choose s hs_mem hs_U using hpts
  have ha_tend : Tendsto aseq atTop (𝓝 t) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [Nat.cast_add]; ring_nf)
    simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := t)).mul hsub
  exact mem_closure_of_tendsto (b := atTop) (f := fun n ↦ WithLp.toLp 2 ![0, 0, -(s n)])
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ by
        fin_cases i
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · exact (tendsto_of_tendsto_of_tendsto_of_le_of_le ha_tend tendsto_const_nhds
            (fun n ↦ (hs_mem n).1) (fun n ↦ (hs_mem n).2)).neg))
    (Eventually.of_forall hs_U)

/-- Unconditional fast-cycle witness in the slit ambient space: for every `β > 1`, `betaHorn β` is
a fast cycle in `slitAmbient3D`. -/
theorem isFastCycle_slitBetaHorn {β : ℝ} (hβ : 1 < β) :
    IsFastCycle slitAmbient3D (betaHorn β) := by
  refine ⟨isThinGerm_betaHorn hβ, betaHorn_subset_slitAmbient3D, ?_⟩
  rintro ⟨ε₀, Φ, hε₀, ⟨⟨hΦ_cont, hΦ_zero, hΦ_mem, _, _, _⟩, U, hU_hornic, hΦ_U⟩,
    hΦ_norm, hY₁_nt⟩
  let Y₀ : Set (EuclideanSpace ℝ (Fin 3)) := betaHorn β ∩ closedBall 0 ε₀
  let Y₁ : Set (EuclideanSpace ℝ (Fin 3)) := (fun y ↦ Φ y 1) '' Y₀
  have hT_le : coveringDim (posTangentConeAt Y₁ 0) ≤ 1 :=
    coveringDim_posTangentConeAt_le_one_of_subset_betaHorn hβ
      (posTangentConeAt_subset_betaHorn_of_hornicLinkHomotopy hβ hε₀ hΦ_cont hΦ_norm hU_hornic hΦ_U)
  rw [isThinGerm_iff, not_lt] at hY₁_nt
  have hY₁_gdim : germCoveringDim Y₁ < (2 : ℕ) := (hY₁_nt.trans hT_le).trans_lt (by decide)
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, hY₁δ_lt2⟩ :=
    exists_lt_coveringDim_closedBall_of_germCoveringDim_lt hY₁_gdim hε₀
  let Y₀δ : Set (EuclideanSpace ℝ (Fin 3)) := betaHorn β ∩ closedBall 0 δ
  have hΦ_normδ : ∀ y ∈ Y₀δ, ∀ s : unitInterval, ‖Φ y s‖ = ‖y‖ :=
    fun y hy s ↦ hΦ_norm y ⟨hy.1, closedBall_subset_closedBall hδ_le hy.2⟩ s
  have himgδ : ((fun y ↦ Φ y 1) '' Y₀δ) = Y₁ ∩ closedBall 0 δ := by
    ext p; constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, ⟨hy.1, closedBall_subset_closedBall hδ_le hy.2⟩, rfl⟩,
        mem_closedBall_zero_iff.mpr ?_⟩
      rw [hΦ_normδ y hy 1]
      exact mem_closedBall_zero_iff.mp hy.2
    · rintro ⟨⟨y, ⟨hy_horn, hy_ball0⟩, rfl⟩, hp_ball⟩
      refine ⟨y, ⟨hy_horn, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
      rw [← hΦ_norm y ⟨hy_horn, hy_ball0⟩ 1]
      exact mem_closedBall_zero_iff.mp hp_ball
  have himgδ_lt2 : coveringDim ↥((fun y ↦ Φ y 1) '' Y₀δ) < (2 : ℕ) := by
    rwa [himgδ]
  have hsouth := southPole_closure_of_exists_Icc (ε₀ := δ) fun a b ha hab hb ↦
    exists_southPole_Icc_of_lt_two hβ hδ_pos
      (hΦ_cont.mono (prod_mono (inter_subset_inter_right _ (closedBall_subset_closedBall hδ_le))
        Subset.rfl))
      (fun y hy ↦ hΦ_zero y ⟨hy.1, closedBall_subset_closedBall hδ_le hy.2⟩)
      (fun y hy s ↦ hΦ_mem y ⟨hy.1, closedBall_subset_closedBall hδ_le hy.2⟩ s)
      (fun y hy _ s ↦ hΦ_normδ y hy s)
      (fun y hy s ↦ hΦ_U y ⟨hy.1, closedBall_subset_closedBall hδ_le hy.2⟩ s)
      himgδ_lt2 ha hab hb
  exact not_one_lt_hausdorffArcDist_slit_of_southPole hδ_pos inter_subset_left hsouth
    hU_hornic.one_lt_hausdorffArcDist

/-- Unconditional fast-loop witness in the slit ambient space: for every `β > 1`, `betaHorn β` is
a fast loop in `slitAmbient3D`. -/
theorem isFastLoop_slitBetaHorn {β : ℝ} (hβ : 1 < β) :
    IsFastLoop slitAmbient3D (betaHorn β) :=
  ⟨isFastCycle_slitBetaHorn hβ, 1, one_pos,
    fun _ hε ↦ germLink_betaHorn_homeomorph_circle (by linarith) hε.1⟩

/-- `SphereExtension` $S^2$-nullhomotopy obstruction in `slitAmbient3D`: any hornic link homotopy of
`betaHorn β` inside `slitAmbient3D` whose time-`1` image has tangent cone of covering dimension
`< 1` must map to a thin germ. -/
theorem isThinGerm_image_of_hornicLinkHomotopy_betaHorn_slit {β : ℝ} (hβ : 1 < β)
    {Φ : EuclideanSpace ℝ (Fin 3) → unitInterval → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsHornicLinkHomotopy slitAmbient3D (betaHorn β) Φ)
    (hcone_dim : coveringDim (posTangentConeAt ((fun y ↦ Φ y 1) '' betaHorn β) 0) < 1) :
    IsThinGerm ((fun y ↦ Φ y 1) '' betaHorn β) := by
  by_contra hnot
  rcases hΦ with ⟨⟨hΦ_cont, hΦ_zero, hΦ_mem, ε₀, hε₀, hΦ_link⟩, U, hU_hornic, hΦ_U⟩
  let Y₁ : Set (EuclideanSpace ℝ (Fin 3)) := (fun y ↦ Φ y 1) '' betaHorn β
  rw [isThinGerm_iff, not_lt] at hnot
  have hY₁_gdim : germCoveringDim Y₁ < (2 : ℕ) :=
    (hnot.trans_lt hcone_dim).trans (by decide)
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, hY₁δ_lt2⟩ :=
    exists_lt_coveringDim_closedBall_of_germCoveringDim_lt hY₁_gdim hε₀
  let Y₀δ : Set (EuclideanSpace ℝ (Fin 3)) := betaHorn β ∩ closedBall 0 δ
  let Y₁' : Set (EuclideanSpace ℝ (Fin 3)) := (fun y ↦ Φ y 1) '' Y₀δ
  have hY₀_comp : IsCompact Y₀δ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ).of_isClosed_subset
      ((isClosed_betaHorn (by linarith)).inter isClosed_closedBall) inter_subset_right
  have hY₁'_comp : IsCompact Y₁' := by
    rw [show Y₁' = Function.uncurry Φ '' (Y₀δ ×ˢ ({1} : Set unitInterval)) from by
      ext p; simp [Y₁']]
    exact (hY₀_comp.prod isCompact_singleton).image_of_continuousOn
      (hΦ_cont.mono (prod_mono inter_subset_left (subset_univ _)))
  have hΦ_norm : ∀ y ∈ Y₀δ, 0 < ‖y‖ → ∀ s : unitInterval, ‖Φ y s‖ = ‖y‖ :=
    fun y hy hy_pos s ↦ (mem_germLink_iff.mp (hΦ_link ‖y‖
      ⟨hy_pos, (mem_closedBall_zero_iff.mp hy.2).trans hδ_le⟩ y
      (mem_germLink_iff.mpr ⟨hy.1, rfl⟩) s)).2
  have hΦ_zero_norm : ‖Φ 0 1‖ = 0 := by
    let mer : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ WithLp.toLp 2 ![r ^ β, 0, r]
    have hmer0 : mer 0 = 0 := by
      ext i; fin_cases i <;> simp [mer, Real.zero_rpow (by linarith : β ≠ 0)]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ betaHorn β :=
      hmer0 ▸ (betaHorn_meridian_pt le_rfl).1
    have hmer_cont : ContinuousOn mer (Ici (0 : ℝ)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i ↦ by
        fin_cases i
        · exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
        · exact continuousOn_const
        · exact continuousOn_id)
    have hmer_tend : Tendsto mer (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hmer0 ▸ ((hmer_cont.continuousWithinAt le_rfl).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self))
    have hmer_within : Tendsto mer (𝓝[>] (0 : ℝ)) (𝓝[betaHorn β] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hmer_tend, by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact (betaHorn_meridian_pt hr.le).1⟩
    have hcont1 : ContinuousOn (fun y ↦ Φ y 1) (betaHorn β) :=
      hΦ_cont.comp (continuous_id.continuousOn.prodMk continuousOn_const)
        fun y hy ↦ ⟨hy, trivial⟩
    have hnorm_tend : Tendsto (fun r ↦ ‖Φ (mer r) 1‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖Φ 0 1‖) :=
      ((hcont1.continuousWithinAt h0_mem).tendsto.comp hmer_within).norm
    have hmer_norm_tend : Tendsto (fun r ↦ ‖mer r‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [norm_zero] using hmer_tend.norm
    have hnorm_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖Φ (mer r) 1‖ = ‖mer r‖ := by
      filter_upwards [self_mem_nhdsWithin, hmer_norm_tend.eventually (Iio_mem_nhds hδ_pos)] with
        r (hr : 0 < r) (hrδ : ‖mer r‖ < δ)
      have hmn := betaHorn_meridian_pt (β := β) hr.le
      have hmr_pos : 0 < ‖mer r‖ :=
        norm_pos_iff.mpr fun h0 ↦ hr.ne' (by simpa [mer] using congrArg (· 2) h0)
      exact hΦ_norm (mer r) ⟨hmn.1, mem_closedBall_zero_iff.mpr hrδ.le⟩ hmr_pos 1
    exact tendsto_nhds_unique hnorm_tend
      (hmer_norm_tend.congr' (hnorm_ev.mono fun _ h ↦ h.symm))
  have hY₁'_sub : Y₁' ⊆ Y₁ ∩ closedBall 0 δ := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y, hy.1, rfl⟩, mem_closedBall_zero_iff.mpr ?_⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hΦ_zero_norm]; exact hδ_pos.le
    · rw [hΦ_norm y hy (norm_pos_iff.mpr hy0) 1]
      exact mem_closedBall_zero_iff.mp hy.2
  have hY₁'_lt2 : coveringDim ↥Y₁' < (2 : ℕ) :=
    (hY₁'_comp.isClosed.coveringDim_le_of_subset hY₁'_sub).trans_lt hY₁δ_lt2
  have hsouth := southPole_closure_of_exists_Icc (ε₀ := δ) fun a b ha hab hb ↦
    exists_southPole_Icc_of_lt_two hβ hδ_pos
      (hΦ_cont.mono (prod_mono inter_subset_left Subset.rfl))
      (fun y hy ↦ hΦ_zero y hy.1) (fun y hy s ↦ hΦ_mem y hy.1 s) hΦ_norm
      (fun y hy s ↦ hΦ_U y hy.1 s) hY₁'_lt2 ha hab hb
  exact not_one_lt_hausdorffArcDist_slit_of_southPole hδ_pos Subset.rfl hsouth
    hU_hornic.one_lt_hausdorffArcDist

/-- Tangent-cone upper-hemisphere specialization of
`isThinGerm_image_of_hornicLinkHomotopy_betaHorn_slit`: if the tangent cone of `Φ(betaHorn β, 1)`
at `0` has covering dimension `≤ 0` (e.g. degenerates to a point or empty set), then
`Φ(betaHorn β, 1)` is thin. -/
theorem isThinGerm_image_of_tangentCone_hornicLinkHomotopy_betaHorn_slit {β : ℝ} (hβ : 1 < β)
    {Φ : EuclideanSpace ℝ (Fin 3) → unitInterval → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsHornicLinkHomotopy slitAmbient3D (betaHorn β) Φ)
    (hcone : posTangentConeAt ((fun y ↦ Φ y 1) '' betaHorn β) 0 ⊆ {0}) :
    IsThinGerm ((fun y ↦ Φ y 1) '' betaHorn β) := by
  refine isThinGerm_image_of_hornicLinkHomotopy_betaHorn_slit hβ hΦ ?_
  have hsubsingleton : Subsingleton (posTangentConeAt ((fun y ↦ Φ y 1) '' betaHorn β) 0) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((mem_singleton_iff.mp (hcone ha)).trans
      (mem_singleton_iff.mp (hcone hb)).symm)⟩
  exact lt_of_le_of_lt (coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton _))
    (by decide)

end SlitAmbientFastLoop

end LipschitzSingularity
