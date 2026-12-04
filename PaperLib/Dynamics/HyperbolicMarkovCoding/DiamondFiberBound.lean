module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.SymbolicCoding

import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovCells
import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovInvariance

/-!
# Bowen's Diamond Lemma and Uniform Finite-to-One Fiber Bound

Establishes Bowen's (1973, §4) diamond matching lemma and the resulting uniform finite-to-one fiber
bound for the symbolic suspension projection `ℳ.symFlowProj` on `specialPhaseSpace ℳ.symRoof`:

1. `abs_retTimeBack_sub_le`, `retIter_lipschitz_of_same_disks`, and
   `retIterBack_lipschitz_of_same_disks`: uniform forward and backward Lipschitz control of return
   orbits and cumulative return times along shared transverse-disk itineraries.
2. `holonomy_unstable_along_orbit`: uniform unstable holonomy along any finite Markov word, with
   tolerance independent of the reference orbit.
3. `diamond_match_shifted` and `fiber_encard_le_symFlowProj`: Bowen's diamond lemma forces two
   symbolic orbits meeting at matching boundary rectangles and flow times to coincide on the entire
   intervening segment, bounding every fiber by `K = (bHit * ℳ.count) ^ 2`.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped BigOperators Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section DiamondFiberBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Every Markov partition of a nonempty hyperbolic basic set has at least one rectangle. -/
public lemma bowenMarkovPartition_count_pos (ℳ : BowenMarkovPartition 𝒟)
    (hΛne : Λ.Nonempty) : 0 < ℳ.count := by
  obtain ⟨y, hy⟩ := hΛne
  obtain ⟨t, _, hhit⟩ := 𝒟.exists_forward_hit_coreOpen hy
  have hS : φ t y ∈ ℳ.secSet := ℳ.coreOpen_subset_secSet hhit
  rw [ℳ.secSet_eq] at hS
  obtain ⟨a, _⟩ := Set.mem_iUnion.mp hS
  exact a.pos

private lemma flowBracket_left_self (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x y : M}
    (hx : x ∈ 𝒟.outerDisk k ∩ Λ) (hy : y ∈ 𝒟.outerDisk k ∩ Λ) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k)
      (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) x = x :=
  (B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hx.2 hy.2 hx.2
    (𝒟.dist_center_le_ρBrInner hx.1) (𝒟.dist_center_le_ρBrInner hy.1)
    (𝒟.dist_center_le_ρBrInner hx.1)).trans
    (B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hx.2
      (𝒟.outerDisk_subset_rBox k hx.1) (𝒟.dist_center_le_ρBr hx.1))

private lemma flowBracket_right_self (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x y : M}
    (hx : x ∈ 𝒟.outerDisk k ∩ Λ) (hy : y ∈ 𝒟.outerDisk k ∩ Λ) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) y
      (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) = y :=
  (B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hy.2 hx.2 hy.2
    (𝒟.dist_center_le_ρBrInner hy.1) (𝒟.dist_center_le_ρBrInner hx.1)
    (𝒟.dist_center_le_ρBrInner hy.1)).trans
    (B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hy.2
      (𝒟.outerDisk_subset_rBox k hy.1) (𝒟.dist_center_le_ρBr hy.1))

private lemma abs_retTimeBack_sub_le (𝒟 : CrossSectionFamily B) {k l : Fin 𝒟.count}
    {x₁ x₂ : M} {t₁ t₂ : ℝ}
    (hx₁ : x₁ ∈ 𝒟.outerDisk k ∩ Λ) (hx₂ : x₂ ∈ 𝒟.outerDisk k ∩ Λ)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) (3 * 𝒟.α / 8))
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) (3 * 𝒟.α / 8))
    (hφ₁ : φ (-t₁) x₁ ∈ 𝒟.outerDisk l ∩ Λ)
    (hφ₂ : φ (-t₂) x₂ ∈ 𝒟.outerDisk l ∩ Λ) :
    |t₂ - t₁| ≤ (2 * P.BCh / 𝒜.cDist) * B.Lsp * dist x₂ x₁ := by
  have hd_le : dist x₂ x₁ ≤ B.ρBrInner / 2 := by
    have h1 := 𝒟.dist_center_le_ρBrInner_quarter hx₂.1
    have h2 := 𝒟.dist_center_le_ρBrInner_quarter hx₁.1
    have htri := dist_triangle x₂ (𝒟.center k) x₁
    rw [dist_comm (𝒟.center k) x₁] at htri; linarith
  have ht₁_Icc : -t₁ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ht₁.2, three_alpha_div_eight_le_one 𝒟], by linarith [ht₁.1]⟩
  have hlip := B.flow_space_lip (-t₁) ht₁_Icc x₂ hx₂.2 x₁ hx₁.2
  have hL_bd : B.Lsp * (B.ρBrInner / 2) ≤ B.δProj / 8 := by
    have hhol := B.ρBrInner_hol.trans (min_le_left _ _)
    have hcoef : 2 * B.Lsp ≤ 2 * B.Lsp * (B.Cbr + 1) + 1 := by
      nlinarith [B.Lsp_pos, B.Cbr_pos]
    have hprod : 2 * B.Lsp * B.ρBrInner ≤ (2 * B.Lsp * (B.Cbr + 1) + 1) * B.ρBrInner :=
      mul_le_mul_of_nonneg_right hcoef B.ρBrInner_pos.le
    linarith
  have hφ_dist : dist (φ (-t₁) x₂) (φ (-t₁) x₁) ≤ B.δProj / 8 :=
    hlip.trans ((mul_le_mul_of_nonneg_left hd_le B.Lsp_pos.le).trans hL_bd)
  have hc₁ : dist (φ (-t₁) x₁) (𝒟.center l) ≤ B.δProj / 4 :=
    (Metric.mem_closedBall.mp (𝒟.outerDisk_subset_closedBall l hφ₁.1)).trans
      ((𝒟.rad_le_br l).trans (min_le_right _ _))
  have hb₁ : φ (-t₁) x₁ ∈ Metric.ball (𝒟.center l)
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk hφ₁.1
  have hb₂ : φ (-t₁) x₂ ∈ Metric.ball (𝒟.center l)
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq, Metric.mem_ball]
    have htri := dist_triangle (φ (-t₁) x₂) (φ (-t₁) x₁) (𝒟.center l)
    linarith [B.δProj_pos]
  have hdt_le : |t₂ - t₁| ≤ P.rBox / (4 * max P.BCh 1) := by
    have h1 : |t₂ - t₁| ≤ 3 * 𝒟.α / 8 :=
      abs_le.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
    have hB1 : 1 ≤ max P.BCh 1 := le_max_right _ _
    have hα : 𝒟.α ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1) :=
      𝒟.α_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : P.rBox / (4 * max P.BCh 1 * max P.BCh 1) ≤ P.rBox / (4 * max P.BCh 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : max P.BCh 1 ≤ max P.BCh 1 * max P.BCh 1 :=
        le_mul_of_one_le_right (by positivity) hB1
      nlinarith [P.rBox_pos]
    linarith [𝒟.α_pos]
  have hshift : φ (-t₁) x₂ = φ (t₂ - t₁) (φ (-t₂) x₂) := by
    rw [← h.1.add_apply, show (t₂ - t₁) + -t₂ = -t₁ by ring]
  have hpr₂ := (projToDisk_flow_outerDisk 𝒟 hφ₂.1 hdt_le).2.1
  rw [← hshift] at hpr₂
  have hpr₁ := (projToDisk_flow_outerDisk 𝒟 hφ₁.1 (s := 0)
    (by rw [abs_zero]; positivity [P.rBox_pos])).2.1
  rw [h.1.zero_apply, neg_zero] at hpr₁
  have htm := (projToDisk_lipschitz_on_ball P (𝒟.center_mem l)
    (𝒟.chart_cover l) hb₂ hb₁).2.1
  rw [hpr₂, hpr₁, sub_zero, abs_neg] at htm
  calc |t₂ - t₁| ≤ (2 * P.BCh / 𝒜.cDist) * dist (φ (-t₁) x₂) (φ (-t₁) x₁) := htm
    _ ≤ (2 * P.BCh / 𝒜.cDist) * (B.Lsp * dist x₂ x₁) :=
        mul_le_mul_of_nonneg_left hlip (by positivity [P.BCh_pos, 𝒜.cDist_pos])
    _ = (2 * P.BCh / 𝒜.cDist) * B.Lsp * dist x₂ x₁ := by ring

private lemma retIter_lipschitz_of_same_disks (ℳ : BowenMarkovPartition 𝒟)
    {x₁ x₂ : M} (hx₁S : x₁ ∈ ℳ.secSet) (hx₂S : x₂ ∈ ℳ.secSet)
    {d : ℕ} {c : ℕ → Fin ℳ.count}
    (hdisk : ∀ r ≤ d,
      ℳ.retMap^[r] x₁ ∈ 𝒟.outerDisk (ℳ.diskOf (c r)) ∩ Λ ∧
      ℳ.retMap^[r] x₂ ∈ 𝒟.outerDisk (ℳ.diskOf (c r)) ∩ Λ) :
    let Lt := (2 * P.BCh / 𝒜.cDist) * B.Lsp
    let Cstep := B.Lsp + B.Ltm * Lt
    ∀ r ≤ d,
      dist (ℳ.retMap^[r] x₂) (ℳ.retMap^[r] x₁) ≤ Cstep ^ r * dist x₂ x₁ ∧
      |ℳ.retOrbTime x₂ (r : ℤ) - ℳ.retOrbTime x₁ (r : ℤ)| ≤
        (r : ℝ) * Lt * Cstep ^ r * dist x₂ x₁ := by
  intro Lt Cstep r
  have hLt_pos : 0 < Lt := by positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos]
  have hC1 : 1 ≤ Cstep := by
    dsimp only [Cstep]; linarith [B.Lsp_ge_one, mul_pos B.Ltm_pos hLt_pos]
  induction r with
  | zero =>
    intro _
    simp [pow_zero, one_mul, ℳ.retOrbTime_zero]
  | succ r ih =>
    intro hr
    obtain ⟨hd_r, ht_r⟩ := ih (Nat.le_of_succ_le hr)
    let y₁ := ℳ.retMap^[r] x₁
    let y₂ := ℳ.retMap^[r] x₂
    have hy₁S : y₁ ∈ ℳ.secSet := ℳ.retIter_mem_secSet hx₁S (r : ℤ)
    have hy₂S : y₂ ∈ ℳ.secSet := ℳ.retIter_mem_secSet hx₂S (r : ℤ)
    have hsp₁ := ℳ.retTime_spec hy₁S
    have hsp₂ := ℳ.retTime_spec hy₂S
    have hφ₁ : φ (ℳ.retTime y₁) y₁ = ℳ.retMap^[r + 1] x₁ := by
      rw [Function.iterate_succ_apply', BowenMarkovPartition.retMap_eq, firstRetMap_eq,
        ← BowenMarkovPartition.retTime_eq]
    have hφ₂ : φ (ℳ.retTime y₂) y₂ = ℳ.retMap^[r + 1] x₂ := by
      rw [Function.iterate_succ_apply', BowenMarkovPartition.retMap_eq, firstRetMap_eq,
        ← BowenMarkovPartition.retTime_eq]
    have hdt : |ℳ.retTime y₂ - ℳ.retTime y₁| ≤ Lt * dist y₂ y₁ :=
      (abs_retTime_sub_le 𝒟 (hdisk r (Nat.le_of_succ_le hr)).1
        (hdisk r (Nat.le_of_succ_le hr)).2
        ⟨𝒟.τD_pos.le.trans hsp₁.1.1.le, hsp₁.1.2.le⟩
        ⟨𝒟.τD_pos.le.trans hsp₂.1.1.le, hsp₂.1.2.le⟩
        (hφ₁.symm ▸ (hdisk (r + 1) hr).1) (hφ₂.symm ▸ (hdisk (r + 1) hr).2)).1
    have ht₁_Icc : ℳ.retTime y₁ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [𝒟.τD_pos, hsp₁.1.1],
        hsp₁.1.2.le.trans (three_alpha_div_eight_le_one 𝒟)⟩
    have hd_next : dist (ℳ.retMap^[r + 1] x₂) (ℳ.retMap^[r + 1] x₁) ≤
        Cstep ^ (r + 1) * dist x₂ x₁ := by
      rw [← hφ₁, ← hφ₂]
      calc dist (φ (ℳ.retTime y₂) y₂) (φ (ℳ.retTime y₁) y₁)
          ≤ dist (φ (ℳ.retTime y₂) y₂) (φ (ℳ.retTime y₁) y₂) +
            dist (φ (ℳ.retTime y₁) y₂) (φ (ℳ.retTime y₁) y₁) := dist_triangle _ _ _
        _ ≤ B.Ltm * |ℳ.retTime y₂ - ℳ.retTime y₁| + B.Lsp * dist y₂ y₁ :=
            add_le_add (B.flow_time_lip y₂ (hdisk r (Nat.le_of_succ_le hr)).2.2 _ _)
              (B.flow_space_lip _ ht₁_Icc y₂ (hdisk r (Nat.le_of_succ_le hr)).2.2
                y₁ (hdisk r (Nat.le_of_succ_le hr)).1.2)
        _ ≤ B.Ltm * (Lt * dist y₂ y₁) + B.Lsp * dist y₂ y₁ := by
            linarith [mul_le_mul_of_nonneg_left hdt B.Ltm_pos.le]
        _ = Cstep * dist y₂ y₁ := by dsimp only [Cstep]; ring
        _ ≤ Cstep * (Cstep ^ r * dist x₂ x₁) :=
            mul_le_mul_of_nonneg_left hd_r (by linarith)
        _ = Cstep ^ (r + 1) * dist x₂ x₁ := by rw [pow_succ']; ring
    have hC_pow : Cstep ^ r ≤ Cstep ^ (r + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) r) hC1
    refine ⟨hd_next, ?_⟩
    have hts1 : ℳ.retOrbTime x₁ ((r + 1 : ℕ) : ℤ) =
        ℳ.retOrbTime x₁ (r : ℤ) + ℳ.retTime y₁ := by
      rw [Nat.cast_add, Nat.cast_one, ℳ.retOrbTime_succ]; rfl
    have hts2 : ℳ.retOrbTime x₂ ((r + 1 : ℕ) : ℤ) =
        ℳ.retOrbTime x₂ (r : ℤ) + ℳ.retTime y₂ := by
      rw [Nat.cast_add, Nat.cast_one, ℳ.retOrbTime_succ]; rfl
    rw [hts1, hts2, show (ℳ.retOrbTime x₂ (r : ℤ) + ℳ.retTime y₂) -
        (ℳ.retOrbTime x₁ (r : ℤ) + ℳ.retTime y₁) =
        (ℳ.retOrbTime x₂ (r : ℤ) - ℳ.retOrbTime x₁ (r : ℤ)) +
        (ℳ.retTime y₂ - ℳ.retTime y₁) by ring]
    calc |(ℳ.retOrbTime x₂ (r : ℤ) - ℳ.retOrbTime x₁ (r : ℤ)) +
            (ℳ.retTime y₂ - ℳ.retTime y₁)|
        ≤ |ℳ.retOrbTime x₂ (r : ℤ) - ℳ.retOrbTime x₁ (r : ℤ)| +
          |ℳ.retTime y₂ - ℳ.retTime y₁| := abs_add_le _ _
      _ ≤ (r : ℝ) * Lt * Cstep ^ r * dist x₂ x₁ + Lt * (Cstep ^ r * dist x₂ x₁) :=
          add_le_add ht_r (hdt.trans (mul_le_mul_of_nonneg_left hd_r hLt_pos.le))
      _ = ((r + 1 : ℕ) : ℝ) * Lt * Cstep ^ r * dist x₂ x₁ := by push_cast; ring
      _ ≤ ((r + 1 : ℕ) : ℝ) * Lt * Cstep ^ (r + 1) * dist x₂ x₁ := by
          have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) * Lt * dist x₂ x₁ :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLt_pos.le) dist_nonneg
          nlinarith

private lemma retIterBack_lipschitz_of_same_disks (ℳ : BowenMarkovPartition 𝒟)
    {x₁ x₂ : M} (hx₁S : x₁ ∈ ℳ.secSet) (hx₂S : x₂ ∈ ℳ.secSet)
    {d : ℕ} {c : ℕ → Fin ℳ.count}
    (hdisk : ∀ r ≤ d,
      ℳ.retMapBack^[r] x₁ ∈ 𝒟.outerDisk (ℳ.diskOf (c r)) ∩ Λ ∧
      ℳ.retMapBack^[r] x₂ ∈ 𝒟.outerDisk (ℳ.diskOf (c r)) ∩ Λ) :
    let Lt := (2 * P.BCh / 𝒜.cDist) * B.Lsp
    let Cstep := B.Lsp + B.Ltm * Lt
    ∀ r ≤ d,
      dist (ℳ.retMapBack^[r] x₂) (ℳ.retMapBack^[r] x₁) ≤ Cstep ^ r * dist x₂ x₁ ∧
      |ℳ.retOrbTime x₂ (-(r : ℤ)) - ℳ.retOrbTime x₁ (-(r : ℤ))| ≤
        (r : ℝ) * Lt * Cstep ^ r * dist x₂ x₁ := by
  intro Lt Cstep r
  have hLt_pos : 0 < Lt := by positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos]
  have hC1 : 1 ≤ Cstep := by
    dsimp only [Cstep]; linarith [B.Lsp_ge_one, mul_pos B.Ltm_pos hLt_pos]
  have hiter_neg : ∀ (x : M) (k : ℕ), ℳ.retIter (-(k : ℤ)) x = ℳ.retMapBack^[k] x :=
    fun x k ↦ by
      cases k with
      | zero => simp
      | succ k => rfl
  induction r with
  | zero =>
    intro _
    simp [pow_zero, one_mul, ℳ.retOrbTime_zero]
  | succ r ih =>
    intro hr
    obtain ⟨hd_r, ht_r⟩ := ih (Nat.le_of_succ_le hr)
    let y₁ := ℳ.retMapBack^[r] x₁
    let y₂ := ℳ.retMapBack^[r] x₂
    have hy₁S : y₁ ∈ ℳ.secSet := by
      dsimp only [y₁]; rw [← hiter_neg x₁ r]; exact ℳ.retIter_mem_secSet hx₁S (-(r : ℤ))
    have hy₂S : y₂ ∈ ℳ.secSet := by
      dsimp only [y₂]; rw [← hiter_neg x₂ r]; exact ℳ.retIter_mem_secSet hx₂S (-(r : ℤ))
    have hsp₁ := ℳ.retTimeBack_spec hy₁S
    have hsp₂ := ℳ.retTimeBack_spec hy₂S
    have hφ₁ : φ (-ℳ.retTimeBack y₁) y₁ = ℳ.retMapBack^[r + 1] x₁ := by
      rw [Function.iterate_succ_apply', BowenMarkovPartition.retMapBack_eq, firstRetMapBack_eq,
        ← BowenMarkovPartition.retTimeBack_eq]
    have hφ₂ : φ (-ℳ.retTimeBack y₂) y₂ = ℳ.retMapBack^[r + 1] x₂ := by
      rw [Function.iterate_succ_apply', BowenMarkovPartition.retMapBack_eq, firstRetMapBack_eq,
        ← BowenMarkovPartition.retTimeBack_eq]
    have hdt : |ℳ.retTimeBack y₂ - ℳ.retTimeBack y₁| ≤ Lt * dist y₂ y₁ :=
      abs_retTimeBack_sub_le 𝒟 (hdisk r (Nat.le_of_succ_le hr)).1
        (hdisk r (Nat.le_of_succ_le hr)).2
        ⟨𝒟.τD_pos.le.trans hsp₁.1.1.le, hsp₁.1.2.le⟩
        ⟨𝒟.τD_pos.le.trans hsp₂.1.1.le, hsp₂.1.2.le⟩
        (hφ₁.symm ▸ (hdisk (r + 1) hr).1) (hφ₂.symm ▸ (hdisk (r + 1) hr).2)
    have ht₁_Icc : -ℳ.retTimeBack y₁ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hsp₁.1.2, three_alpha_div_eight_le_one 𝒟],
        by linarith [𝒟.τD_pos, hsp₁.1.1]⟩
    have hd_next : dist (ℳ.retMapBack^[r + 1] x₂) (ℳ.retMapBack^[r + 1] x₁) ≤
        Cstep ^ (r + 1) * dist x₂ x₁ := by
      rw [← hφ₁, ← hφ₂]
      have hlip_tm := B.flow_time_lip y₂ (hdisk r (Nat.le_of_succ_le hr)).2.2
        (-ℳ.retTimeBack y₂) (-ℳ.retTimeBack y₁)
      have hsub_neg : -ℳ.retTimeBack y₂ - -ℳ.retTimeBack y₁ =
          -(ℳ.retTimeBack y₂ - ℳ.retTimeBack y₁) := by ring
      rw [hsub_neg, abs_neg] at hlip_tm
      calc dist (φ (-ℳ.retTimeBack y₂) y₂) (φ (-ℳ.retTimeBack y₁) y₁)
          ≤ dist (φ (-ℳ.retTimeBack y₂) y₂) (φ (-ℳ.retTimeBack y₁) y₂) +
            dist (φ (-ℳ.retTimeBack y₁) y₂) (φ (-ℳ.retTimeBack y₁) y₁) :=
              dist_triangle _ _ _
        _ ≤ B.Ltm * |ℳ.retTimeBack y₂ - ℳ.retTimeBack y₁| + B.Lsp * dist y₂ y₁ :=
            add_le_add hlip_tm
              (B.flow_space_lip _ ht₁_Icc y₂ (hdisk r (Nat.le_of_succ_le hr)).2.2
                y₁ (hdisk r (Nat.le_of_succ_le hr)).1.2)
        _ ≤ B.Ltm * (Lt * dist y₂ y₁) + B.Lsp * dist y₂ y₁ := by
            linarith [mul_le_mul_of_nonneg_left hdt B.Ltm_pos.le]
        _ = Cstep * dist y₂ y₁ := by dsimp only [Cstep]; ring
        _ ≤ Cstep * (Cstep ^ r * dist x₂ x₁) :=
            mul_le_mul_of_nonneg_left hd_r (by linarith)
        _ = Cstep ^ (r + 1) * dist x₂ x₁ := by rw [pow_succ']; ring
    have hC_pow : Cstep ^ r ≤ Cstep ^ (r + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) r) hC1
    have htb : ∀ {x : M}, x ∈ ℳ.secSet →
        ℳ.retOrbTime x (-((r + 1 : ℕ) : ℤ)) =
          ℳ.retOrbTime x (-(r : ℤ)) - ℳ.retTimeBack (ℳ.retMapBack^[r] x) := by
      intro x hxS
      have heq : -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 := by push_cast; ring
      rw [heq, ℳ.retOrbTime_pred, ℳ.retIter_pred hxS, hiter_neg]
      have hback : ℳ.retTime (ℳ.retMapBack (ℳ.retMapBack^[r] x)) =
          ℳ.retTimeBack (ℳ.retMapBack^[r] x) :=
        firstRetTime_firstRetMapBack 𝒟 ℳ.isCompact_secSet ℳ.coreOpen_subset_secSet
          ℳ.secSet_subset_outerUnion (hiter_neg x r ▸ ℳ.retIter_mem_secSet hxS (-(r : ℤ)))
      rw [hback]
    refine ⟨hd_next, ?_⟩
    rw [htb hx₁S, htb hx₂S,
      show (ℳ.retOrbTime x₂ (-(r : ℤ)) - ℳ.retTimeBack y₂) -
        (ℳ.retOrbTime x₁ (-(r : ℤ)) - ℳ.retTimeBack y₁) =
        (ℳ.retOrbTime x₂ (-(r : ℤ)) - ℳ.retOrbTime x₁ (-(r : ℤ))) +
        -(ℳ.retTimeBack y₂ - ℳ.retTimeBack y₁) by ring]
    calc |(ℳ.retOrbTime x₂ (-(r : ℤ)) - ℳ.retOrbTime x₁ (-(r : ℤ))) +
            -(ℳ.retTimeBack y₂ - ℳ.retTimeBack y₁)|
        ≤ |ℳ.retOrbTime x₂ (-(r : ℤ)) - ℳ.retOrbTime x₁ (-(r : ℤ))| +
          |ℳ.retTimeBack y₂ - ℳ.retTimeBack y₁| := by
            simpa only [abs_neg] using
              abs_add_le (ℳ.retOrbTime x₂ (-(r : ℤ)) - ℳ.retOrbTime x₁ (-(r : ℤ)))
                (-(ℳ.retTimeBack y₂ - ℳ.retTimeBack y₁))
      _ ≤ (r : ℝ) * Lt * Cstep ^ r * dist x₂ x₁ + Lt * (Cstep ^ r * dist x₂ x₁) :=
          add_le_add ht_r (hdt.trans (mul_le_mul_of_nonneg_left hd_r hLt_pos.le))
      _ = ((r + 1 : ℕ) : ℝ) * Lt * Cstep ^ r * dist x₂ x₁ := by push_cast; ring
      _ ≤ ((r + 1 : ℕ) : ℝ) * Lt * Cstep ^ (r + 1) * dist x₂ x₁ := by
          have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) * Lt * dist x₂ x₁ :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLt_pos.le) dist_nonneg
          nlinarith

private lemma holonomy_bracket_eq_outer
    (𝒟 : CrossSectionFamily B) {k l : Fin 𝒟.count}
    {u v x y w : M} {t s₁ s₂ : ℝ}
    (hu : u ∈ 𝒟.outerDisk k ∩ Λ) (hv : v ∈ 𝒟.outerDisk k ∩ Λ)
    (hx : x ∈ 𝒟.outerDisk l ∩ Λ) (hy : y ∈ 𝒟.outerDisk l ∩ Λ)
    (hw : w ∈ 𝒟.outerDisk l)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hs₁ : |s₁| ≤ B.τBr)
    (hs₂ : |s₂| ≤ P.rBox / (4 * max P.BCh 1))
    (hφu : φ t u = x) (hφv : φ t v = φ s₁ y)
    (hφbr : φ t (flowBracket P (𝒟.chartIdx k) (𝒟.center k) u v) = φ s₂ w) :
    w = flowBracket P (𝒟.chartIdx l) (𝒟.center l) x y := by
  have hhol := (B.projToDisk_flow_flowBracket (𝒟.center_mem k) (𝒟.chart_cover k)
    (𝒟.center_mem l) (𝒟.chart_cover l) hu.2 hv.2 ht
    (𝒟.dist_center_le_ρBrInner hu.1) (𝒟.dist_center_le_ρBrInner hv.1)
    (hφu.symm ▸ 𝒟.dist_center_le_ρBrInner hx.1)).2.2
  have hpr := (projToDisk_flow_outerDisk 𝒟 hw hs₂).2.2
  have hfl := B.flowBracket_flow (𝒟.center_mem l) (𝒟.chart_cover l) hx.2 hy.2
    ((𝒟.dist_center_le_ρBrInner_quarter hx.1).trans
      ((div_le_div_of_nonneg_right B.ρBrInner_le (by norm_num)).trans (by linarith [B.ρBr_pos])))
    ((𝒟.dist_center_le_ρBrInner_quarter hy.1).trans
      ((div_le_div_of_nonneg_right B.ρBrInner_le (by norm_num)).trans (by linarith [B.ρBr_pos])))
    (by rw [abs_zero]; exact B.τBr_pos.le) hs₁
  rw [h.1.zero_apply] at hfl
  rw [← hpr, ← hφbr, hhol, hφu, hφv, hfl]

private lemma holonomy_unstable_along_orbit (ℳ : BowenMarkovPartition 𝒟)
    (d : ℕ) (c : ℕ → Fin ℳ.count) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (q z : M), q ∈ ℳ.secSet →
        z ∈ 𝒟.outerDisk (ℳ.diskOf (c 0)) ∩ Λ →
        (∀ r ≤ d, ℳ.retMap^[r] q ∈ ℳ.openRect (c r)) →
        flowBracket P (𝒟.chartIdx (ℳ.diskOf (c 0)))
          (𝒟.center (ℳ.diskOf (c 0))) z q = z →
        dist z q < δ →
        ∃ (S : ℝ) (w : M),
          w ∈ 𝒟.outerDisk (ℳ.diskOf (c d)) ∩ Λ ∧
          φ S z = w ∧
          |S - ℳ.retOrbTime q (d : ℤ)| < ε ∧
          dist w (ℳ.retMap^[d] q) < ε ∧
          flowBracket P (𝒟.chartIdx (ℳ.diskOf (c d))) (𝒟.center (ℳ.diskOf (c d)))
            w (ℳ.retMap^[d] q) = w := by
  induction d generalizing ε with
  | zero =>
    refine ⟨ε, hε, fun q z _ hzO _ hbr hdzq ↦
      ⟨0, z, hzO, h.1.zero_apply z, ?_, hdzq, hbr⟩⟩
    simpa [ℳ.retOrbTime_zero] using hε
  | succ d ih =>
    let k := ℳ.diskOf (c d)
    let l := ℳ.diskOf (c (d + 1))
    have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
    let Lt := (2 * P.BCh / 𝒜.cDist) * B.Lsp
    let Lp := (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * B.Lsp
    have hLt_pos : 0 < Lt := by positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos]
    have hLp_pos : 0 < Lp := by positivity [hCNorm_pos, P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos]
    let εp : ℝ := min (min (ε / 2) (B.δProj / (2 * B.Lsp)))
      (min (min (𝒟.rad l / (2 * Lt)) (B.τBr / Lt)) (min (ε / (2 * Lt)) (ε / (2 * Lp))))
    have hεp_pos : 0 < εp :=
      lt_min (lt_min (half_pos hε) (div_pos B.δProj_pos (by positivity [B.Lsp_pos])))
        (lt_min (lt_min (div_pos (𝒟.rad_pos l) (by positivity)) (div_pos B.τBr_pos hLt_pos))
          (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity))))
    obtain ⟨δ, hδ_pos, hδ⟩ := ih hεp_pos
    refine ⟨δ, hδ_pos, fun q z hqS hzO hq_rect hbr0 hdzq ↦ ?_⟩
    obtain ⟨Sd, wd, hwdO, hφSd, hSd_close, hwd_close, hbr_d⟩ :=
      hδ q z hqS hzO (fun r hr ↦ hq_rect r (Nat.le_succ_of_le hr)) hbr0 hdzq
    let qd := ℳ.retMap^[d] q
    let qd1 := ℳ.retMap^[d + 1] q
    have hqd_rect : qd ∈ ℳ.openRect (c d) := hq_rect d (Nat.le_succ d)
    have hqd1_rect : qd1 ∈ ℳ.openRect (c (d + 1)) := hq_rect (d + 1) le_rfl
    have hqdO : qd ∈ 𝒟.outerDisk k ∩ Λ := ℳ.openRect_subset_outerDisk (c d) hqd_rect
    have hqd1M : qd1 ∈ 𝒟.midDisk l ∩ Λ := ℳ.openRect_subset_mid (c (d + 1)) hqd1_rect
    have hqd1O : qd1 ∈ 𝒟.outerDisk l ∩ Λ :=
      ⟨𝒟.midDisk_subset_outerDisk l hqd1M.1, hqd1M.2⟩
    have hqdS : qd ∈ ℳ.secSet := ℳ.openRect_subset_secSet (c d) hqd_rect
    have hsp := ℳ.retTime_spec hqdS
    let tq := ℳ.retTime qd
    have htq_Icc : tq ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [𝒟.τD_pos, hsp.1.1],
        hsp.1.2.le.trans (three_alpha_div_eight_le_one 𝒟)⟩
    have hφ_qd : φ tq qd = qd1 := by
      dsimp only [qd1, qd, tq]
      rw [Function.iterate_succ_apply', BowenMarkovPartition.retMap_eq, firstRetMap_eq,
        ← BowenMarkovPartition.retTime_eq]
    let yw := φ tq wd
    have hyw_dist : dist yw qd1 < B.Lsp * εp := by
      rw [← hφ_qd]
      exact (B.flow_space_lip tq htq_Icc wd hwdO.2 qd hqdO.2).trans_lt
        (mul_lt_mul_of_pos_left hwd_close B.Lsp_pos)
    have hεp_δProj : B.Lsp * εp ≤ B.δProj / 2 := by
      have h1 : εp ≤ B.δProj / (2 * B.Lsp) := (min_le_left _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 B.Lsp_pos.le
      rwa [show B.Lsp * (B.δProj / (2 * B.Lsp)) = B.δProj / 2 by field_simp [B.Lsp_pos.ne']] at h2
    have hqd1_cen : dist qd1 (𝒟.center l) ≤ B.δProj / 4 :=
      (Metric.mem_closedBall.mp (𝒟.outerDisk_subset_closedBall l hqd1O.1)).trans
        ((𝒟.rad_le_br l).trans (min_le_right _ _))
    have hbq : qd1 ∈ Metric.ball (𝒟.center l)
        (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
      rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk hqd1O.1
    have hbw : yw ∈ Metric.ball (𝒟.center l)
        (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
      rw [← B.δProj_eq, Metric.mem_ball]
      have htri := dist_triangle yw qd1 (𝒟.center l)
      linarith [B.δProj_pos]
    have hΩw := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (𝒟.chart_cover l) hbw
    have hfp := (flowBoxDomain_props P (𝒟.center_mem l) (𝒟.chart_cover l)).1 yw hΩw
    have hlip := projToDisk_lipschitz_on_ball P (𝒟.center_mem l) (𝒟.chart_cover l) hbw hbq
    have hpr_q := projToDisk_flow_outerDisk 𝒟 hqd1O.1 (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply, neg_zero] at hpr_q
    have hdc_q_lt :
        ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) qd1‖ < 𝒟.rad l / 2 := by
      have hp_src : 𝒟.center l ∈ (𝒜.chart (𝒟.chartIdx l)).source :=
        𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
          (𝒟.chart_cover l (Metric.mem_ball_self 𝒜.δAt_pos)))
      obtain ⟨v, hv0, hvn, hfv⟩ :=
        (mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem l) hp_src).mp
          (midDisk_subset_halfOpen 𝒟 l hqd1M.1)
      have hpr_v := (projToDisk_flow_flowBox P (𝒟.center_mem l) (𝒟.chart_cover l) hv0
        (hvn.le.trans (by linarith [𝒟.rad_le_rBox_quarter l, 𝒟.rad_pos l])) (s := 0)
        (by rw [abs_zero]; positivity [P.rBox_pos])).1
      rw [h.1.zero_apply, hfv] at hpr_v
      rwa [hpr_v]
    let τ := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) yw
    let wd1 := projToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) yw
    let Sd1 := Sd + tq + τ
    have hφSd1 : φ Sd1 z = wd1 := by
      dsimp only [Sd1]
      rw [add_comm (Sd + tq) τ, h.1.add_apply, add_comm Sd tq, h.1.add_apply, hφSd]
      exact hfp.2.2.2
    have hLt_rad : Lt * εp ≤ 𝒟.rad l / 2 := by
      have h1 : εp ≤ 𝒟.rad l / (2 * Lt) :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 hLt_pos.le
      rwa [show Lt * (𝒟.rad l / (2 * Lt)) = 𝒟.rad l / 2 by field_simp [hLt_pos.ne']] at h2
    have hLt_τBr : Lt * εp ≤ B.τBr := by
      have h1 : εp ≤ B.τBr / Lt :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 hLt_pos.le
      rwa [mul_div_cancel₀ _ hLt_pos.ne'] at h2
    have hLt_ε : Lt * εp ≤ ε / 2 := by
      have h1 : εp ≤ ε / (2 * Lt) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 hLt_pos.le
      rwa [show Lt * (ε / (2 * Lt)) = ε / 2 by field_simp [hLt_pos.ne']] at h2
    have hLp_ε : Lp * εp ≤ ε / 2 := by
      have h1 : εp ≤ ε / (2 * Lp) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 hLp_pos.le
      rwa [show Lp * (ε / (2 * Lp)) = ε / 2 by field_simp [hLp_pos.ne']] at h2
    have hwd1_dc :
        ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) yw‖ ≤ 𝒟.rad l := by
      have hdiff : ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) yw -
          diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) qd1‖ < Lt * εp := by
        calc _ ≤ (2 * P.BCh / 𝒜.cDist) * dist yw qd1 := hlip.1
          _ < (2 * P.BCh / 𝒜.cDist) * (B.Lsp * εp) :=
              mul_lt_mul_of_pos_left hyw_dist (by positivity [P.BCh_pos, 𝒜.cDist_pos])
          _ = Lt * εp := by dsimp only [Lt]; ring
      have htri := norm_add_le
        (diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) yw -
          diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) qd1)
        (diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) qd1)
      rw [sub_add_cancel] at htri
      linarith
    have hwd1O : wd1 ∈ 𝒟.outerDisk l ∩ Λ := by
      refine ⟨?_, hφSd1 ▸ h.mem_of_flow Sd1 hzO.2⟩
      have hp_src : 𝒟.center l ∈ (𝒜.chart (𝒟.chartIdx l)).source :=
        𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
          (𝒟.chart_cover l (Metric.mem_ball_self 𝒜.δAt_pos)))
      rw [𝒟.outerDisk_eq, mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem l) hp_src]
      exact ⟨diskCoord h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) yw, hfp.1, hwd1_dc, rfl⟩
    have hτ_lt : |τ| < Lt * εp := by
      have h1 := hlip.2.1
      rw [hpr_q.2.1, sub_zero] at h1
      calc |τ| ≤ (2 * P.BCh / 𝒜.cDist) * dist yw qd1 := h1
        _ < (2 * P.BCh / 𝒜.cDist) * (B.Lsp * εp) :=
            mul_lt_mul_of_pos_left hyw_dist (by positivity [P.BCh_pos, 𝒜.cDist_pos])
        _ = Lt * εp := by dsimp only [Lt]; ring
    have hSd1_close : |Sd1 - ℳ.retOrbTime q ((d + 1 : ℕ) : ℤ)| < ε := by
      have hsucc : ℳ.retOrbTime q ((d + 1 : ℕ) : ℤ) = ℳ.retOrbTime q (d : ℤ) + tq := by
        rw [Nat.cast_add, Nat.cast_one, ℳ.retOrbTime_succ]; rfl
      rw [hsucc, show Sd1 - (ℳ.retOrbTime q (d : ℤ) + tq) =
          (Sd - ℳ.retOrbTime q (d : ℤ)) + τ by dsimp only [Sd1]; ring]
      have hεp_half : εp ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hwd1_dist : dist wd1 qd1 < ε := by
      have h1 := hlip.2.2
      rw [hpr_q.2.2] at h1
      calc dist wd1 qd1 ≤ (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist yw qd1 := h1
        _ < (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * (B.Lsp * εp) :=
            mul_lt_mul_of_pos_left hyw_dist (by positivity [hCNorm_pos, P.BCh_pos, 𝒜.cDist_pos])
        _ = Lp * εp := by dsimp only [Lp]; ring
        _ < ε := by linarith
    have hbr_d1 : flowBracket P (𝒟.chartIdx l) (𝒟.center l) wd1 qd1 = wd1 := by
      have hbr_swap : flowBracket P (𝒟.chartIdx k) (𝒟.center k) qd wd = qd :=
        (𝒟.flowBracket_eq_left_iff hwdO hqdO).mp hbr_d
      have hφ_wd_eq : φ tq wd = φ (-τ) wd1 := by
        have h1 := congrArg (φ (-τ)) hfp.2.2.2
        rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at h1
        exact h1
      have hhol := holonomy_bracket_eq_outer 𝒟 hqdO hwdO hqd1O hwd1O hqd1O.1 htq_Icc
        (by rw [abs_neg]; linarith) (by rw [abs_zero]; positivity [P.rBox_pos])
        hφ_qd hφ_wd_eq (by rw [hbr_swap, hφ_qd, h.1.zero_apply])
      exact (𝒟.flowBracket_eq_left_iff hqd1O hwd1O).mp hhol.symm
    exact ⟨Sd1, wd1, hwd1O, hφSd1, hSd1_close, hwd1_dist, hbr_d1⟩

private lemma exists_open_nhd_retMap_iter (ℳ : BowenMarkovPartition 𝒟)
    (d : ℕ) : ∀ (c : ℕ → Fin ℳ.count) (x : M),
    (∀ r ≤ d, ℳ.retMap^[r] x ∈ ℳ.openRect (c r)) →
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ ℳ.openRect (c 0), ∀ r ≤ d, ℳ.retMap^[r] y ∈ ℳ.openRect (c r) := by
  induction d with
  | zero =>
    intro c x _
    refine ⟨Set.univ, isOpen_univ, trivial, fun y hy r hr ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hr
    exact hy.2
  | succ d ih =>
    intro c x hx
    obtain ⟨V, hVo, hfxV, hV⟩ := ih (fun r ↦ c (r + 1)) (ℳ.retMap x) fun r hr ↦ by
      rw [← Function.iterate_succ_apply]; exact hx (r + 1) (Nat.succ_le_succ hr)
    obtain ⟨U, hUo, hxU, hU⟩ := ℳ.exists_open_nhd_retMap
      (hx 0 (Nat.zero_le _)) (by simpa using hx 1 (by omega)) hVo hfxV one_pos
    refine ⟨U, hUo, hxU, fun y hy r hr ↦ ?_⟩
    cases r with
    | zero => exact hy.2
    | succ r =>
      rw [Function.iterate_succ_apply]
      exact hV (ℳ.retMap y) (hU y hy).1 r (Nat.le_of_succ_le_succ hr)

private lemma retMapBack_iter_retMap_iter (ℳ : BowenMarkovPartition 𝒟) {x : M}
    (hxS : x ∈ ℳ.secSet) {d r : ℕ} (hr : r ≤ d) :
    ℳ.retMapBack^[r] (ℳ.retMap^[d] x) = ℳ.retMap^[d - r] x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (Nat.le_of_succ_le hr)
    rw [Function.iterate_succ_apply', h1]
    have hsub : d - r = (d - (r + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply']
    have hmem : ℳ.retMap^[d - (r + 1)] x ∈ ℳ.secSet :=
      ℳ.retIter_mem_secSet hxS ((d - (r + 1) : ℕ) : ℤ)
    exact ℳ.retMapBack_retMap hmem

private lemma diamond_sample_points (ℳ : BowenMarkovPartition 𝒟)
    {w₁ w₂ : TwoSidedMarkovSpace ℳ.trans} {d₁ d₂ : ℕ}
    (ha0 : w₁.1 0 = w₂.1 0)
    (hp0 : ℳ.symProj w₁ = ℳ.symProj w₂)
    (htd : ℳ.symOrbTime w₁ (d₁ : ℤ) = ℳ.symOrbTime w₂ (d₂ : ℤ))
    {ε η : ℝ} (hε0 : 0 < ε) (hη_pos : 0 < η) :
    ∃ (u₁ u₂ z p q : M),
      u₁ ∈ ℳ.secSet ∧ u₂ ∈ ℳ.secSet ∧
      (∀ r ≤ d₁, ℳ.retMap^[r] u₁ ∈ ℳ.openRect (w₁.1 (r : ℤ))) ∧
      (∀ r ≤ d₂, ℳ.retMap^[r] u₂ ∈ ℳ.openRect (w₂.1 (r : ℤ))) ∧
      dist (ℳ.retMap^[d₁] u₁)
        (φ (ℳ.symOrbTime w₁ (d₁ : ℤ)) (ℳ.symProj w₁)) < η ∧
      dist (ℳ.retMap^[d₂] u₂)
        (φ (ℳ.symOrbTime w₁ (d₁ : ℤ)) (ℳ.symProj w₁)) < η ∧
      (∀ r ≤ d₁, |ℳ.retOrbTime u₁ (r : ℤ) - ℳ.symOrbTime w₁ (r : ℤ)| < ε / 4) ∧
      (∀ r ≤ d₂, |ℳ.retOrbTime u₂ (r : ℤ) - ℳ.symOrbTime w₂ (r : ℤ)| < ε / 4) ∧
      z ∈ ℳ.openRect (w₁.1 0) ∧ (∀ t : ℝ, φ t z ∉ ℳ.badSet) ∧
      (∀ r ≤ d₁, ℳ.retMap^[r] p ∈ ℳ.openRect (w₁.1 (r : ℤ))) ∧
      (∀ r ≤ d₂, ℳ.retMap^[r] q ∈ ℳ.openRect (w₂.1 (r : ℤ))) ∧
      dist p u₁ < η ∧ dist q u₂ < η ∧ dist z p < 4 * η ∧ dist z q < 4 * η ∧
      flowBracket P (𝒟.chartIdx (ℳ.diskOf (w₁.1 0)))
        (𝒟.center (ℳ.diskOf (w₁.1 0))) p z = z ∧
      flowBracket P (𝒟.chartIdx (ℳ.diskOf (w₁.1 0)))
        (𝒟.center (ℳ.diskOf (w₁.1 0))) z q = z := by
  let a0 := w₁.1 0
  let k0 := ℳ.diskOf a0
  let p0 := ℳ.symProj w₁
  let pd := φ (ℳ.symOrbTime w₁ (d₁ : ℤ)) p0
  have hp0O : p0 ∈ 𝒟.outerDisk k0 ∩ Λ :=
    ℳ.closedRect_subset_outerDisk a0 (ℳ.symProj_mem_closedRect w₁)
  have hpd1_eq : ℳ.symProj ((twoSidedMarkovShift ℳ.trans ^ (d₁ : ℤ)) w₁) = pd :=
    (ℳ.flow_symOrbTime w₁ (d₁ : ℤ)).symm
  have hpd2_eq : ℳ.symProj ((twoSidedMarkovShift ℳ.trans ^ (d₂ : ℤ)) w₂) = pd := by
    rw [← ℳ.flow_symOrbTime w₂ (d₂ : ℤ), ← hp0, ← htd]
  let br0 := flowBracket P (𝒟.chartIdx k0) (𝒟.center k0)
  have huc := Metric.uniformContinuousOn_iff.mp
    (B.uniformContinuousOn_flowBracket (𝒟.center_mem k0) (𝒟.chart_cover k0))
  obtain ⟨δbr, hδbr_pos, hδbr⟩ := huc η hη_pos
  have hbr_p0 : br0 p0 p0 = p0 :=
    B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k0) (𝒟.chart_cover k0) hp0O.2
      (𝒟.outerDisk_subset_rBox k0 hp0O.1) (𝒟.dist_center_le_ρBr hp0O.1)
  let dmax := max d₁ d₂
  let u1s : ℕ → M := fun n ↦ Classical.choose (ℳ.openCyl_nonempty w₁ (n + dmax + 1))
  let u2s : ℕ → M := fun n ↦ Classical.choose (ℳ.openCyl_nonempty w₂ (n + dmax + 1))
  have hu1s : ∀ n, u1s n ∈ ℳ.openCyl w₁ (n + dmax + 1) :=
    fun n ↦ Classical.choose_spec (ℳ.openCyl_nonempty w₁ (n + dmax + 1))
  have hu2s : ∀ n, u2s n ∈ ℳ.openCyl w₂ (n + dmax + 1) :=
    fun n ↦ Classical.choose_spec (ℳ.openCyl_nonempty w₂ (n + dmax + 1))
  have hev1_0 : ∀ᶠ n in atTop, dist (u1s n) p0 < min η δbr := by
    have ht := ℳ.tendsto_symProj_of_openCyl w₁
      (fun n ↦ ℳ.openCyl_anti w₁ (by omega : n ≤ n + dmax + 1) (hu1s n))
    exact Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp ht (min η δbr) (lt_min hη_pos hδbr_pos))
  have hev2_0 : ∀ᶠ n in atTop, dist (u2s n) p0 < min η δbr := by
    have ht := ℳ.tendsto_symProj_of_openCyl w₂
      (fun n ↦ ℳ.openCyl_anti w₂ (by omega : n ≤ n + dmax + 1) (hu2s n))
    rw [← hp0] at ht
    exact Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp ht (min η δbr) (lt_min hη_pos hδbr_pos))
  have hev1_d : ∀ᶠ n in atTop, dist (ℳ.retMap^[d₁] (u1s n)) pd < η := by
    have ht := ℳ.tendsto_symProj_of_openCyl ((twoSidedMarkovShift ℳ.trans ^ (d₁ : ℤ)) w₁)
      (x := fun n ↦ ℳ.retIter (d₁ : ℤ) (u1s n)) fun n ↦
        ℳ.retIter_mem_openCyl (ℳ.openCyl_anti w₁ (by
          change n + d₁ ≤ n + dmax + 1; omega) (hu1s n))
    rw [hpd1_eq] at ht
    exact Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht η hη_pos)
  have hev2_d : ∀ᶠ n in atTop, dist (ℳ.retMap^[d₂] (u2s n)) pd < η := by
    have ht := ℳ.tendsto_symProj_of_openCyl ((twoSidedMarkovShift ℳ.trans ^ (d₂ : ℤ)) w₂)
      (x := fun n ↦ ℳ.retIter (d₂ : ℤ) (u2s n)) fun n ↦
        ℳ.retIter_mem_openCyl (ℳ.openCyl_anti w₂ (by
          change n + d₂ ≤ n + dmax + 1; omega) (hu2s n))
    rw [hpd2_eq] at ht
    exact Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht η hη_pos)
  have hev1_t : ∀ᶠ n in atTop, ∀ r ∈ Finset.range (d₁ + 1),
      |ℳ.retOrbTime (u1s n) (r : ℤ) - ℳ.symOrbTime w₁ (r : ℤ)| < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro r hr
    have hrl : r ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have ht := ℳ.tendsto_symOrbTime_of_openCyl w₁ (r : ℤ) (x := u1s) fun n ↦
      ℳ.openCyl_anti w₁ (by change n + r + 1 ≤ n + dmax + 1; omega) (hu1s n)
    exact Filter.eventually_atTop.mpr
      (by simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp ht (ε / 4) (by positivity))
  have hev2_t : ∀ᶠ n in atTop, ∀ r ∈ Finset.range (d₂ + 1),
      |ℳ.retOrbTime (u2s n) (r : ℤ) - ℳ.symOrbTime w₂ (r : ℤ)| < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro r hr
    have hrl : r ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have ht := ℳ.tendsto_symOrbTime_of_openCyl w₂ (r : ℤ) (x := u2s) fun n ↦
      ℳ.openCyl_anti w₂ (by change n + r + 1 ≤ n + dmax + 1; omega) (hu2s n)
    exact Filter.eventually_atTop.mpr
      (by simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp ht (ε / 4) (by positivity))
  obtain ⟨N, ⟨h1_0, h2_0, h1_d, h2_d, h1_t, h2_t⟩⟩ :=
    (hev1_0.and (hev2_0.and (hev1_d.and (hev2_d.and (hev1_t.and hev2_t))))).exists
  let u₁ := u1s N
  let u₂ := u2s N
  have hu1_rect : ∀ r ≤ d₁, ℳ.retMap^[r] u₁ ∈ ℳ.openRect (w₁.1 (r : ℤ)) :=
    fun r hr ↦ (hu1s N).2 (r : ℤ)
      (by rw [abs_of_nonneg (Int.natCast_nonneg r)]; exact_mod_cast (by omega))
  have hu2_rect : ∀ r ≤ d₂, ℳ.retMap^[r] u₂ ∈ ℳ.openRect (w₂.1 (r : ℤ)) :=
    fun r hr ↦ (hu2s N).2 (r : ℤ)
      (by rw [abs_of_nonneg (Int.natCast_nonneg r)]; exact_mod_cast (by omega))
  have hu1_0 : u₁ ∈ ℳ.openRect a0 := hu1_rect 0 (Nat.zero_le _)
  have hu2_0 : u₂ ∈ ℳ.openRect a0 := by
    dsimp only [a0]; rw [ha0]; exact hu2_rect 0 (Nat.zero_le _)
  have hu1O : u₁ ∈ 𝒟.outerDisk k0 ∩ Λ := ℳ.openRect_subset_outerDisk a0 hu1_0
  have hu2O : u₂ ∈ 𝒟.outerDisk k0 ∩ Λ := ℳ.openRect_subset_outerDisk a0 hu2_0
  obtain ⟨U₁, hU₁o, hu₁U₁, hU₁⟩ :=
    exists_open_nhd_retMap_iter ℳ d₁ (fun r ↦ w₁.1 (r : ℤ)) u₁ hu1_rect
  obtain ⟨U₂, hU₂o, hu₂U₂, hU₂⟩ :=
    exists_open_nhd_retMap_iter ℳ d₂ (fun r ↦ w₂.1 (r : ℤ)) u₂ hu2_rect
  let v0 := br0 u₁ u₂
  have hv0_rect : v0 ∈ ℳ.openRect a0 := ℳ.openRect_bracket_closed a0 u₁ hu1_0 u₂ hu2_0
  have hv0O : v0 ∈ 𝒟.outerDisk k0 ∩ Λ := ℳ.openRect_subset_outerDisk a0 hv0_rect
  have hv0_p0 : dist v0 p0 < η := by
    have hd_prod : dist (u₁, u₂) (p0, p0) < δbr := by
      rw [Prod.dist_eq]
      exact max_lt (h1_0.trans_le (min_le_right _ _)) (h2_0.trans_le (min_le_right _ _))
    have h1 := hδbr (u₁, u₂)
      ⟨⟨hu1O.2, 𝒟.dist_center_le_ρBr hu1O.1⟩,
       ⟨hu2O.2, 𝒟.dist_center_le_ρBr hu2O.1⟩⟩
      (p0, p0)
      ⟨⟨hp0O.2, 𝒟.dist_center_le_ρBr hp0O.1⟩,
       ⟨hp0O.2, 𝒟.dist_center_le_ρBr hp0O.1⟩⟩
      hd_prod
    simpa only [v0, br0, hbr_p0] using h1
  let D0 := ↥(𝒟.outerDisk k0 ∩ Λ)
  let Nset : Set D0 :=
    ((fun z : D0 ↦ br0 z.1 u₁) ⁻¹' (U₁ ∩ Metric.ball u₁ η)) ∩
    ((fun z : D0 ↦ br0 u₂ z.1) ⁻¹' (U₂ ∩ Metric.ball u₂ η)) ∩
    ((Subtype.val : D0 → M) ⁻¹' Metric.ball v0 η)
  have hNo : IsOpen Nset :=
    (((hU₁o.inter Metric.isOpen_ball).preimage (continuous_br_left 𝒟 k0 hu1O)).inter
      ((hU₂o.inter Metric.isOpen_ball).preimage (continuous_br_right 𝒟 k0 hu2O))).inter
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  obtain ⟨WN, hWNo, hWN_pre⟩ := isOpen_induced_iff.mp hNo
  have hv0_WN : v0 ∈ WN := by
    have hv0N : (⟨v0, hv0O⟩ : D0) ∈ Nset := by
      refine ⟨⟨?_, ?_⟩, Metric.mem_ball_self hη_pos⟩
      · change br0 (br0 u₁ u₂) u₁ ∈ U₁ ∩ Metric.ball u₁ η
        dsimp only [br0]
        rw [flowBracket_left_self 𝒟 hu1O hu2O]
        exact ⟨hu₁U₁, Metric.mem_ball_self hη_pos⟩
      · change br0 u₂ (br0 u₁ u₂) ∈ U₂ ∩ Metric.ball u₂ η
        dsimp only [br0]
        rw [flowBracket_right_self 𝒟 hu1O hu2O]
        exact ⟨hu₂U₂, Metric.mem_ball_self hη_pos⟩
    have hv0_pre : (⟨v0, hv0O⟩ : D0) ∈ (Subtype.val : D0 → M) ⁻¹' WN := by
      rw [hWN_pre]; exact hv0N
    exact hv0_pre
  obtain ⟨z, ⟨hzWN, hz_rect⟩, hz_core⟩ :=
    ℳ.exists_core_mem_of_open_in_openRect hWNo ⟨v0, hv0_WN, hv0_rect⟩
  have hzO : z ∈ 𝒟.outerDisk k0 ∩ Λ := ℳ.openRect_subset_outerDisk a0 hz_rect
  have hzN : (⟨z, hzO⟩ : D0) ∈ Nset := by rw [← hWN_pre]; exact hzWN
  let p := br0 z u₁
  let q := br0 u₂ z
  have hp_rect : p ∈ ℳ.openRect a0 := ℳ.openRect_bracket_closed a0 z hz_rect u₁ hu1_0
  have hq_rect : q ∈ ℳ.openRect a0 := ℳ.openRect_bracket_closed a0 u₂ hu2_0 z hz_rect
  have hdp_u1 : dist p u₁ < η := hzN.1.1.2
  have hdq_u2 : dist q u₂ < η := hzN.1.2.2
  have hdz_v0 : dist z v0 < η := hzN.2
  have hdz_p : dist z p < 4 * η := by
    have h1 := dist_triangle z v0 p0
    have h2 := dist_triangle z p0 u₁
    have h3 := dist_triangle z u₁ p
    have h1_0' : dist u₁ p0 < η := h1_0.trans_le (min_le_left _ _)
    rw [dist_comm p0 u₁] at h2
    rw [dist_comm u₁ p] at h3
    linarith
  have hdz_q : dist z q < 4 * η := by
    have h1 := dist_triangle z v0 p0
    have h2 := dist_triangle z p0 u₂
    have h3 := dist_triangle z u₂ q
    have h2_0' : dist u₂ p0 < η := h2_0.trans_le (min_le_left _ _)
    rw [dist_comm p0 u₂] at h2
    rw [dist_comm u₂ q] at h3
    linarith
  exact ⟨u₁, u₂, z, p, q, (hu1s N).1, (hu2s N).1, hu1_rect, hu2_rect, h1_d, h2_d,
    fun r hr ↦ h1_t r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)),
    fun r hr ↦ h2_t r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)),
    hz_rect, hz_core, hU₁ p ⟨hzN.1.1.1, hp_rect⟩, hU₂ q ⟨hzN.1.2.1, ha0 ▸ hq_rect⟩,
    hdp_u1, hdq_u2, hdz_p, hdz_q,
    flowBracket_left_self 𝒟 hzO hu1O, flowBracket_right_self 𝒟 hu2O hzO⟩

private lemma diamond_match_approx (ℳ : BowenMarkovPartition 𝒟)
    {w₁ w₂ : TwoSidedMarkovSpace ℳ.trans} {d₁ d₂ : ℕ}
    (ha0 : w₁.1 0 = w₂.1 0)
    (had : w₁.1 (d₁ : ℤ) = w₂.1 (d₂ : ℤ))
    (hp0 : ℳ.symProj w₁ = ℳ.symProj w₂)
    (htd : ℳ.symOrbTime w₁ (d₁ : ℤ) = ℳ.symOrbTime w₂ (d₂ : ℤ))
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 𝒟.τD / 8) :
    d₁ = d₂ ∧ ∀ r : ℕ, r ≤ d₁ →
      w₁.1 (r : ℤ) = w₂.1 (r : ℤ) ∧
      |ℳ.symOrbTime w₁ (r : ℤ) - ℳ.symOrbTime w₂ (r : ℤ)| < 2 * ε := by
  let a0 := w₁.1 0
  let k0 := ℳ.diskOf a0
  let ad := w₁.1 (d₁ : ℤ)
  let kd := ℳ.diskOf ad
  let pd := φ (ℳ.symOrbTime w₁ (d₁ : ℤ)) (ℳ.symProj w₁)
  let Lt := (2 * P.BCh / 𝒜.cDist) * B.Lsp
  let Cstep := B.Lsp + B.Ltm * Lt
  have hLt_pos : 0 < Lt := by positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos]
  have hC1 : 1 ≤ Cstep := by
    dsimp only [Cstep]; linarith [B.Lsp_ge_one, mul_pos B.Ltm_pos hLt_pos]
  let M1 : ℝ := max 1 (((d₁ : ℝ) * Lt + 1) * Cstep ^ d₁)
  let M2 : ℝ := max 1 (((d₂ : ℝ) * Lt + 1) * Cstep ^ d₂)
  let Mall : ℝ := max M1 M2
  have hM1_ge1 : 1 ≤ M1 := le_max_left _ _
  have hMall_ge1 : 1 ≤ Mall := hM1_ge1.trans (le_max_left _ _)
  have hMall_pos : 0 < Mall := by linarith
  have hM1_le : M1 ≤ Mall := le_max_left _ _
  have hM2_le : M2 ≤ Mall := le_max_right _ _
  have hC_d1 : Cstep ^ d₁ ≤ M1 := by
    have hnn : 0 ≤ (d₁ : ℝ) * Lt * Cstep ^ d₁ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLt_pos.le) (pow_nonneg (by linarith) _)
    exact (by linarith : Cstep ^ d₁ ≤ ((d₁ : ℝ) * Lt + 1) * Cstep ^ d₁).trans
      (le_max_right _ _)
  have hd1Lt_le : (d₁ : ℝ) * Lt * Cstep ^ d₁ ≤ M1 := by
    have hnn : 0 ≤ Cstep ^ d₁ := pow_nonneg (by linarith) _
    exact (by linarith : (d₁ : ℝ) * Lt * Cstep ^ d₁ ≤
      ((d₁ : ℝ) * Lt + 1) * Cstep ^ d₁).trans (le_max_right _ _)
  have hC_d2 : Cstep ^ d₂ ≤ M2 := by
    have hnn : 0 ≤ (d₂ : ℝ) * Lt * Cstep ^ d₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLt_pos.le) (pow_nonneg (by linarith) _)
    exact (by linarith : Cstep ^ d₂ ≤ ((d₂ : ℝ) * Lt + 1) * Cstep ^ d₂).trans
      (le_max_right _ _)
  have hd2Lt_le : (d₂ : ℝ) * Lt * Cstep ^ d₂ ≤ M2 := by
    have hnn : 0 ≤ Cstep ^ d₂ := pow_nonneg (by linarith) _
    exact (by linarith : (d₂ : ℝ) * Lt * Cstep ^ d₂ ≤
      ((d₂ : ℝ) * Lt + 1) * Cstep ^ d₂).trans (le_max_right _ _)
  obtain ⟨δhol, hδhol_pos, hhol⟩ :=
    holonomy_unstable_along_orbit ℳ d₂ (fun r ↦ w₂.1 (r : ℤ)) (by positivity : 0 < ε / 4)
  let η : ℝ := min (ε / (32 * Mall * Mall)) (δhol / 4)
  have hη_pos : 0 < η := lt_min (div_pos hε0 (by positivity)) (by positivity)
  have hη_δhol : 4 * η ≤ δhol := by
    linarith [min_le_right (ε / (32 * Mall * Mall)) (δhol / 4)]
  have hη_M2 : 32 * Mall * Mall * η ≤ ε := by
    have h1 : η ≤ ε / (32 * Mall * Mall) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * Mall * Mall by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  have hη_M : 32 * Mall * η ≤ ε := by
    calc 32 * Mall * η = 32 * Mall * 1 * η := by ring
      _ ≤ 32 * Mall * Mall * η := by gcongr
      _ ≤ ε := hη_M2
  have hη_le_Mη : η ≤ Mall * η := le_mul_of_one_le_left hη_pos.le hMall_ge1
  obtain ⟨u₁, u₂, z, p, q, hu1S, hu2S, hu1_rect, hu2_rect, h1_d, h2_d, h1_t, h2_t,
    hz_rect, hz_core, hp_it, hq_it, hdp_u1, hdq_u2, hdz_p, hdz_q, hbr_pz, hbr_zq⟩ :=
    diamond_sample_points ℳ ha0 hp0 htd hε0 hη_pos
  have hzO : z ∈ 𝒟.outerDisk k0 ∩ Λ := ℳ.openRect_subset_outerDisk a0 hz_rect
  have hzS : z ∈ ℳ.secSet := ℳ.openRect_subset_secSet a0 hz_rect
  have hpS : p ∈ ℳ.secSet := ℳ.openRect_subset_secSet _ (hp_it 0 (Nat.zero_le _))
  have hqS : q ∈ ℳ.secSet := ℳ.openRect_subset_secSet _ (hq_it 0 (Nat.zero_le _))
  -- Step A: Forward Markov invariance (`p → z`) and Lipschitz bounds for `d₁` steps.
  have hfwd_z : ∀ r ≤ d₁,
      ℳ.retMap^[r] z ∈ ℳ.openRect (w₁.1 (r : ℤ)) ∧
      flowBracket P (𝒟.chartIdx (ℳ.diskOf (w₁.1 (r : ℤ))))
        (𝒟.center (ℳ.diskOf (w₁.1 (r : ℤ)))) (ℳ.retMap^[r] p) (ℳ.retMap^[r] z) =
        ℳ.retMap^[r] z := by
    intro r
    induction r with
    | zero => intro _; exact ⟨hz_rect, hbr_pz⟩
    | succ r ihr =>
      intro hr
      obtain ⟨hzr, hbrr⟩ := ihr (Nat.le_of_succ_le hr)
      have hpr := hp_it r (Nat.le_of_succ_le hr)
      have hpr1 :
          ℳ.retMap (ℳ.retMap^[r] p) ∈ ℳ.openRect (w₁.1 ((r + 1 : ℕ) : ℤ)) := by
        rw [← Function.iterate_succ_apply' ℳ.retMap r p]; exact hp_it (r + 1) hr
      have hm := ℳ.forward_markov_open (w₁.1 (r : ℤ)) (w₁.1 ((r + 1 : ℕ) : ℤ))
        (ℳ.retMap^[r] p) hpr hpr1 (ℳ.retMap^[r] z) hzr hbrr
      have hz1_ou : ℳ.retMap (ℳ.retMap^[r] z) ∈ ℳ.openUnion := by
        rw [← ℳ.secSet_diff_badSet]
        have hS1 : ℳ.retMap^[r + 1] z ∈ ℳ.secSet :=
          ℳ.retIter_mem_secSet hzS ((r + 1 : ℕ) : ℤ)
        rw [Function.iterate_succ_apply' ℳ.retMap r z] at hS1
        refine ⟨hS1, ?_⟩
        rw [← Function.iterate_succ_apply' ℳ.retMap r z, ← BowenMarkovPartition.retIter_ofNat,
          ← ℳ.flow_retOrbTime hzS]
        exact hz_core _
      rw [Function.iterate_succ_apply' ℳ.retMap r z, Function.iterate_succ_apply' ℳ.retMap r p]
      exact ⟨hm.2.1 hz1_ou, hm.2.2⟩
  have hlip_zp := retIter_lipschitz_of_same_disks ℳ hpS hzS (d := d₁)
    (c := fun r ↦ w₁.1 (r : ℤ)) fun r hr ↦
      ⟨ℳ.openRect_subset_outerDisk _ (hp_it r hr),
       ℳ.openRect_subset_outerDisk _ (hfwd_z r hr).1⟩
  have hlip_pu1 := retIter_lipschitz_of_same_disks ℳ hu1S hpS (d := d₁)
    (c := fun r ↦ w₁.1 (r : ℤ)) fun r hr ↦
      ⟨ℳ.openRect_subset_outerDisk _ (hu1_rect r hr),
       ℳ.openRect_subset_outerDisk _ (hp_it r hr)⟩
  have htz_w1 :
      ∀ r ≤ d₁, |ℳ.retOrbTime z (r : ℤ) - ℳ.symOrbTime w₁ (r : ℤ)| < ε / 2 := by
    intro r hr
    have h1 := (hlip_zp r hr).2
    have h2 := (hlip_pu1 r hr).2
    have h3 := h1_t r hr
    have hCr : (r : ℝ) * Lt * Cstep ^ r ≤ M1 := by
      have hrle : (r : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hr
      have hpow : Cstep ^ r ≤ Cstep ^ d₁ := pow_le_pow_right₀ hC1 hr
      have hmul : (r : ℝ) * Lt * Cstep ^ r ≤ (d₁ : ℝ) * Lt * Cstep ^ d₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hrle hLt_pos.le) hpow
          (pow_nonneg (by linarith) _) (mul_nonneg (Nat.cast_nonneg _) hLt_pos.le)
      exact hmul.trans hd1Lt_le
    have hb1 : |ℳ.retOrbTime z (r : ℤ) - ℳ.retOrbTime p (r : ℤ)| < 4 * Mall * η := by
      calc _ ≤ (r : ℝ) * Lt * Cstep ^ r * dist z p := h1
        _ ≤ Mall * dist z p := mul_le_mul_of_nonneg_right (hCr.trans hM1_le) dist_nonneg
        _ < Mall * (4 * η) := mul_lt_mul_of_pos_left hdz_p hMall_pos
        _ = 4 * Mall * η := by ring
    have hb2 : |ℳ.retOrbTime p (r : ℤ) - ℳ.retOrbTime u₁ (r : ℤ)| < Mall * η := by
      calc _ ≤ (r : ℝ) * Lt * Cstep ^ r * dist p u₁ := h2
        _ ≤ Mall * dist p u₁ := mul_le_mul_of_nonneg_right (hCr.trans hM1_le) dist_nonneg
        _ < Mall * η := mul_lt_mul_of_pos_left hdp_u1 hMall_pos
    have htri := abs_sub_le (ℳ.retOrbTime z (r : ℤ)) (ℳ.retOrbTime p (r : ℤ))
      (ℳ.symOrbTime w₁ (r : ℤ))
    have htri2 := abs_sub_le (ℳ.retOrbTime p (r : ℤ)) (ℳ.retOrbTime u₁ (r : ℤ))
      (ℳ.symOrbTime w₁ (r : ℤ))
    linarith
  let wEnd := ℳ.retMap^[d₁] z
  have hwEnd_rect : wEnd ∈ ℳ.openRect ad := (hfwd_z d₁ le_rfl).1
  have hwEndO : wEnd ∈ 𝒟.outerDisk kd ∩ Λ := ℳ.openRect_subset_outerDisk ad hwEnd_rect
  have hwEndS : wEnd ∈ ℳ.secSet := ℳ.openRect_subset_secSet ad hwEnd_rect
  have hwEnd_pd : dist wEnd pd < 6 * Mall * η := by
    have h1 : dist wEnd (ℳ.retMap^[d₁] p) < 4 * Mall * η := by
      calc dist wEnd (ℳ.retMap^[d₁] p)
          ≤ Cstep ^ d₁ * dist z p := (hlip_zp d₁ le_rfl).1
        _ ≤ Mall * dist z p := mul_le_mul_of_nonneg_right (hC_d1.trans hM1_le) dist_nonneg
        _ < Mall * (4 * η) := mul_lt_mul_of_pos_left hdz_p hMall_pos
        _ = 4 * Mall * η := by ring
    have h2 : dist (ℳ.retMap^[d₁] p) (ℳ.retMap^[d₁] u₁) < Mall * η := by
      calc dist (ℳ.retMap^[d₁] p) (ℳ.retMap^[d₁] u₁)
          ≤ Cstep ^ d₁ * dist p u₁ := (hlip_pu1 d₁ le_rfl).1
        _ ≤ Mall * dist p u₁ := mul_le_mul_of_nonneg_right (hC_d1.trans hM1_le) dist_nonneg
        _ < Mall * η := mul_lt_mul_of_pos_left hdp_u1 hMall_pos
    have htri1 := dist_triangle wEnd (ℳ.retMap^[d₁] p) pd
    have htri2 := dist_triangle (ℳ.retMap^[d₁] p) (ℳ.retMap^[d₁] u₁) pd
    linarith [h1_d]
  -- Step B: Unstable holonomy (`q → z`, `d₂` steps) identifies `wEnd` and `[wEnd, v_q] = wEnd`.
  obtain ⟨S, wHol, hwHolO, hφS, hS_q, _, hbr_hol⟩ := hhol q z hqS
    (by dsimp only [k0, a0] at hzO; simpa only [Nat.cast_zero, ← ha0] using hzO) hq_it
    (by simpa only [Nat.cast_zero, ← ha0] using hbr_zq) (hdz_q.trans_le hη_δhol)
  let vq := ℳ.retMap^[d₂] q
  have hvq_rect : vq ∈ ℳ.openRect ad := by dsimp only [ad]; rw [had]; exact hq_it d₂ le_rfl
  have hvqS : vq ∈ ℳ.secSet := ℳ.openRect_subset_secSet ad hvq_rect
  have hlip_qu2 := retIter_lipschitz_of_same_disks ℳ hu2S hqS (d := d₂)
    (c := fun r ↦ w₂.1 (r : ℤ)) fun r hr ↦
      ⟨ℳ.openRect_subset_outerDisk _ (hu2_rect r hr),
       ℳ.openRect_subset_outerDisk _ (hq_it r hr)⟩
  have hvq_pd : dist vq pd < 2 * Mall * η := by
    have h1 : dist vq (ℳ.retMap^[d₂] u₂) < Mall * η := by
      calc dist vq (ℳ.retMap^[d₂] u₂)
          ≤ Cstep ^ d₂ * dist q u₂ := (hlip_qu2 d₂ le_rfl).1
        _ ≤ Mall * dist q u₂ := mul_le_mul_of_nonneg_right (hC_d2.trans hM2_le) dist_nonneg
        _ < Mall * η := mul_lt_mul_of_pos_left hdq_u2 hMall_pos
    have htri := dist_triangle vq (ℳ.retMap^[d₂] u₂) pd
    linarith [h2_d]
  have htq_u2 :
      ∀ r ≤ d₂, |ℳ.retOrbTime q (r : ℤ) - ℳ.retOrbTime u₂ (r : ℤ)| < Mall * η := by
    intro r hr
    have hCr : (r : ℝ) * Lt * Cstep ^ r ≤ M2 := by
      have hrle : (r : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hr
      have hpow : Cstep ^ r ≤ Cstep ^ d₂ := pow_le_pow_right₀ hC1 hr
      have hmul : (r : ℝ) * Lt * Cstep ^ r ≤ (d₂ : ℝ) * Lt * Cstep ^ d₂ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hrle hLt_pos.le) hpow
          (pow_nonneg (by linarith) _) (mul_nonneg (Nat.cast_nonneg _) hLt_pos.le)
      exact hmul.trans hd2Lt_le
    calc |ℳ.retOrbTime q (r : ℤ) - ℳ.retOrbTime u₂ (r : ℤ)|
        ≤ (r : ℝ) * Lt * Cstep ^ r * dist q u₂ := (hlip_qu2 r hr).2
      _ ≤ Mall * dist q u₂ := mul_le_mul_of_nonneg_right (hCr.trans hM2_le) dist_nonneg
      _ < Mall * η := mul_lt_mul_of_pos_left hdq_u2 hMall_pos
  let S1 := ℳ.retOrbTime z (d₁ : ℤ)
  have hS_eq_S1 : S = S1 := by
    have h1 := hS_q
    have h2 := htq_u2 d₂ le_rfl
    have h3 := h2_t d₂ le_rfl
    have h4 := htz_w1 d₁ le_rfl
    have hdiff : |S - S1| ≤ 𝒟.τD := by
      have ha1 := abs_sub_le S (ℳ.retOrbTime q (d₂ : ℤ)) S1
      have ha2 := abs_sub_le (ℳ.retOrbTime q (d₂ : ℤ)) (ℳ.retOrbTime u₂ (d₂ : ℤ)) S1
      have ha3 :=
        abs_sub_le (ℳ.retOrbTime u₂ (d₂ : ℤ)) (ℳ.symOrbTime w₂ (d₂ : ℤ)) S1
      rw [← htd, abs_sub_comm (ℳ.symOrbTime w₁ (d₁ : ℤ)) S1] at ha3
      rw [← htd] at h3
      linarith
    have hφ_shift : φ (S - S1) wEnd = wHol := by
      have hw1 : φ S1 z = wEnd := ℳ.flow_retOrbTime hzS (d₁ : ℤ)
      rw [← hw1, ← h.1.add_apply, sub_add_cancel, hφS]
    have hwHol_kd : φ (S - S1) wEnd ∈ 𝒟.outerDisk kd := by
      rw [hφ_shift]; dsimp only [kd, ad]; rw [had]; exact hwHolO.1
    have hzero := (𝒟.return_sep kd kd wEnd hwEndO.1 (S - S1) hdiff hwHol_kd).2
    linarith
  have hwHol_eq : wHol = wEnd := by
    rw [← hφS, hS_eq_S1]; exact ℳ.flow_retOrbTime hzS (d₁ : ℤ)
  have hbr_end : flowBracket P (𝒟.chartIdx kd) (𝒟.center kd) wEnd vq = wEnd := by
    have h1 : flowBracket P (𝒟.chartIdx (ℳ.diskOf (w₂.1 (d₂ : ℤ))))
        (𝒟.center (ℳ.diskOf (w₂.1 (d₂ : ℤ)))) wEnd vq = wEnd := hwHol_eq ▸ hbr_hol
    simpa only [kd, ad, had] using h1
  -- Step C: Backward Markov invariance (`vq → wEnd`, `d₂` steps) forces `d₁ = d₂`.
  have hback_vq :
      ∀ r ≤ d₂, ℳ.retMapBack^[r] vq ∈ ℳ.openRect (w₂.1 ((d₂ - r : ℕ) : ℤ)) :=
    fun r hr ↦ by
      rw [retMapBack_iter_retMap_iter ℳ hqS hr]
      exact hq_it (d₂ - r) (Nat.sub_le d₂ r)
  have hback_w : ∀ r ≤ d₂,
      ℳ.retMapBack^[r] wEnd ∈ ℳ.openRect (w₂.1 ((d₂ - r : ℕ) : ℤ)) ∧
      flowBracket P (𝒟.chartIdx (ℳ.diskOf (w₂.1 ((d₂ - r : ℕ) : ℤ))))
        (𝒟.center (ℳ.diskOf (w₂.1 ((d₂ - r : ℕ) : ℤ))))
        (ℳ.retMapBack^[r] wEnd) (ℳ.retMapBack^[r] vq) = ℳ.retMapBack^[r] wEnd := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Function.iterate_zero_apply, Nat.sub_zero]
      exact ⟨by dsimp only [ad] at hwEnd_rect; rwa [← had],
        by simpa only [kd, ad, had] using hbr_end⟩
    | succ r ihr =>
      intro hr
      obtain ⟨hwr, hbrr⟩ := ihr (Nat.le_of_succ_le hr)
      have hvqr := hback_vq r (Nat.le_of_succ_le hr)
      have hvqr1 : ℳ.retMapBack (ℳ.retMapBack^[r] vq) ∈
          ℳ.openRect (w₂.1 ((d₂ - (r + 1) : ℕ) : ℤ)) := by
        rw [← Function.iterate_succ_apply' ℳ.retMapBack r vq]; exact hback_vq (r + 1) hr
      have hm := ℳ.backward_markov_open (w₂.1 ((d₂ - (r + 1) : ℕ) : ℤ))
        (w₂.1 ((d₂ - r : ℕ) : ℤ)) (ℳ.retMapBack^[r] vq) hvqr hvqr1
        (ℳ.retMapBack^[r] wEnd) hwr hbrr
      have hw1_ou : ℳ.retMapBack (ℳ.retMapBack^[r] wEnd) ∈ ℳ.openUnion := by
        rw [← ℳ.secSet_diff_badSet]
        have hiter_neg :
            ℳ.retIter (-((r + 1 : ℕ) : ℤ)) wEnd = ℳ.retMapBack^[r + 1] wEnd := rfl
        have hS1 : ℳ.retMapBack^[r + 1] wEnd ∈ ℳ.secSet :=
          hiter_neg ▸ ℳ.retIter_mem_secSet hwEndS (-((r + 1 : ℕ) : ℤ))
        rw [Function.iterate_succ_apply' ℳ.retMapBack r wEnd] at hS1
        refine ⟨hS1, ?_⟩
        have hwEnd_flow : φ (ℳ.retOrbTime z (d₁ : ℤ)) z = wEnd :=
          ℳ.flow_retOrbTime hzS (d₁ : ℤ)
        rw [← Function.iterate_succ_apply' ℳ.retMapBack r wEnd, ← hiter_neg,
          ← ℳ.flow_retOrbTime hwEndS, ← hwEnd_flow, ← h.1.add_apply]
        exact hz_core _
      rw [Function.iterate_succ_apply' ℳ.retMapBack r wEnd,
        Function.iterate_succ_apply' ℳ.retMapBack r vq]
      exact ⟨hm.2.1 hw1_ou, hm.2.2⟩
  have hlip_back := retIterBack_lipschitz_of_same_disks ℳ hvqS hwEndS (d := d₂)
    (c := fun r ↦ w₂.1 ((d₂ - r : ℕ) : ℤ)) fun r hr ↦
      ⟨ℳ.openRect_subset_outerDisk _ (hback_vq r hr),
       ℳ.openRect_subset_outerDisk _ (hback_w r hr).1⟩
  have hdw_vq : dist wEnd vq < 8 * Mall * η := by
    have htri := dist_triangle wEnd pd vq
    rw [dist_comm pd vq] at htri; linarith
  have htback_close : ∀ r ≤ d₂,
      |ℳ.retOrbTime wEnd (-(r : ℤ)) - ℳ.retOrbTime vq (-(r : ℤ))| < ε / 4 := by
    intro r hr
    have hCr : (r : ℝ) * Lt * Cstep ^ r ≤ M2 := by
      have hrle : (r : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hr
      have hpow : Cstep ^ r ≤ Cstep ^ d₂ := pow_le_pow_right₀ hC1 hr
      have hmul : (r : ℝ) * Lt * Cstep ^ r ≤ (d₂ : ℝ) * Lt * Cstep ^ d₂ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hrle hLt_pos.le) hpow
          (pow_nonneg (by linarith) _) (mul_nonneg (Nat.cast_nonneg _) hLt_pos.le)
      exact hmul.trans hd2Lt_le
    calc |ℳ.retOrbTime wEnd (-(r : ℤ)) - ℳ.retOrbTime vq (-(r : ℤ))|
        ≤ (r : ℝ) * Lt * Cstep ^ r * dist wEnd vq := (hlip_back r hr).2
      _ ≤ Mall * dist wEnd vq := mul_le_mul_of_nonneg_right (hCr.trans hM2_le) dist_nonneg
      _ < Mall * (8 * Mall * η) := mul_lt_mul_of_pos_left hdw_vq hMall_pos
      _ = 8 * Mall * Mall * η := by ring
      _ ≤ ε / 4 := by linarith
  have hvq_neg : ∀ r ≤ d₂, ℳ.retOrbTime vq (-((d₂ - r : ℕ) : ℤ)) =
      ℳ.retOrbTime q (r : ℤ) - ℳ.retOrbTime q (d₂ : ℤ) := fun r hr ↦ by
    have h1 := ℳ.retOrbTime_add hqS (-((d₂ - r : ℕ) : ℤ)) (d₂ : ℤ)
    have hsum : -((d₂ - r : ℕ) : ℤ) + (d₂ : ℤ) = (r : ℤ) := by omega
    rw [hsum] at h1
    change ℳ.retOrbTime q (r : ℤ) = ℳ.retOrbTime q (d₂ : ℤ) +
      ℳ.retOrbTime vq (-((d₂ - r : ℕ) : ℤ)) at h1
    linarith
  have hd_eq : d₁ = d₂ := by
    have htot : ℳ.retOrbTime z ((d₁ : ℤ) - (d₂ : ℤ)) =
        ℳ.retOrbTime wEnd (-(d₂ : ℤ)) + S1 := by
      rw [sub_eq_add_neg, add_comm, ℳ.retOrbTime_add hzS (-(d₂ : ℤ)) (d₁ : ℤ), add_comm]
      rfl
    have hsmall : |ℳ.retOrbTime wEnd (-(d₂ : ℤ)) + S1| ≤ 𝒟.τD := by
      have hv0 := hvq_neg 0 (Nat.zero_le d₂)
      simp only [Nat.sub_zero, Nat.cast_zero, ℳ.retOrbTime_zero, zero_sub] at hv0
      have h1 := htback_close d₂ le_rfl
      rw [hv0, sub_neg_eq_add] at h1
      have h2 : |S1 - ℳ.retOrbTime q (d₂ : ℤ)| < ε / 4 := hS_eq_S1 ▸ hS_q
      have htri := abs_add_le (ℳ.retOrbTime wEnd (-(d₂ : ℤ)) + ℳ.retOrbTime q (d₂ : ℤ))
        (S1 - ℳ.retOrbTime q (d₂ : ℤ))
      have hsum_r : (ℳ.retOrbTime wEnd (-(d₂ : ℤ)) + ℳ.retOrbTime q (d₂ : ℤ)) +
          (S1 - ℳ.retOrbTime q (d₂ : ℤ)) = ℳ.retOrbTime wEnd (-(d₂ : ℤ)) + S1 := by ring
      rw [hsum_r] at htri
      linarith
    have hz'_rect : ℳ.retIter (-(d₂ : ℤ)) wEnd ∈ ℳ.openRect a0 := by
      have hiter_neg : ℳ.retIter (-(d₂ : ℤ)) wEnd = ℳ.retMapBack^[d₂] wEnd := by
        cases d₂ with
        | zero => simp
        | succ _ => rfl
      rw [hiter_neg]
      dsimp only [a0]; rw [ha0]
      simpa only [Nat.sub_self, Nat.cast_zero] using (hback_w d₂ le_rfl).1
    have hφ_z' :
        φ (ℳ.retOrbTime wEnd (-(d₂ : ℤ)) + S1) z = ℳ.retIter (-(d₂ : ℤ)) wEnd := by
      rw [h.1.add_apply, ℳ.flow_retOrbTime hzS (d₁ : ℤ)]
      exact ℳ.flow_retOrbTime hwEndS (-(d₂ : ℤ))
    have hzero := (𝒟.return_sep k0 k0 z hzO.1 (ℳ.retOrbTime wEnd (-(d₂ : ℤ)) + S1) hsmall
      (hφ_z'.symm ▸ (ℳ.openRect_subset_outerDisk a0 hz'_rect).1)).2
    rw [← htot] at hzero
    have hmono := ℳ.retOrbTime_strictMono hzS
    have h0z : (d₁ : ℤ) - (d₂ : ℤ) = 0 :=
      hmono.injective (hzero.trans (ℳ.retOrbTime_zero z).symm)
    omega
  refine ⟨hd_eq, fun r hr ↦ ?_⟩
  have hr2 : r ≤ d₂ := hd_eq ▸ hr
  have hit_eq : ℳ.retMap^[r] z = ℳ.retMapBack^[d₂ - r] wEnd := by
    have h1 : ℳ.retMap^[r] z = ℳ.retIter (r : ℤ) z := rfl
    have h2 : ℳ.retIter (-((d₂ - r : ℕ) : ℤ)) wEnd = ℳ.retMapBack^[d₂ - r] wEnd := by
      cases d₂ - r with
      | zero => simp
      | succ _ => rfl
    rw [h1, ← h2]
    have hadd := ℳ.retIter_add hzS (-((d₂ - r : ℕ) : ℤ)) (d₁ : ℤ)
    have hsum : -((d₂ - r : ℕ) : ℤ) + (d₁ : ℤ) = (r : ℤ) := by omega
    rw [hsum] at hadd
    exact hadd
  have hsym_eq : w₁.1 (r : ℤ) = w₂.1 (r : ℤ) := by
    by_contra hne
    have h1 := (hfwd_z r hr).1
    have h2 := (hback_w (d₂ - r) (Nat.sub_le d₂ r)).1
    rw [Nat.sub_sub_self hr2] at h2
    exact Set.disjoint_left.mp (ℳ.openRect_pairwise_disjoint _ _ hne) h1 (hit_eq ▸ h2)
  refine ⟨hsym_eq, ?_⟩
  have htz_add :
      ℳ.retOrbTime z (r : ℤ) = ℳ.retOrbTime wEnd (-((d₂ - r : ℕ) : ℤ)) + S1 := by
    have hadd := ℳ.retOrbTime_add hzS (-((d₂ - r : ℕ) : ℤ)) (d₁ : ℤ)
    have hsum : -((d₂ - r : ℕ) : ℤ) + (d₁ : ℤ) = (r : ℤ) := by omega
    rw [hsum, add_comm] at hadd; exact hadd
  have htz_q : |ℳ.retOrbTime z (r : ℤ) - ℳ.retOrbTime q (r : ℤ)| < ε / 2 := by
    rw [htz_add]
    have h1 := htback_close (d₂ - r) (Nat.sub_le d₂ r)
    rw [hvq_neg r hr2] at h1
    have h2 : |S1 - ℳ.retOrbTime q (d₂ : ℤ)| < ε / 4 := hS_eq_S1 ▸ hS_q
    have htri := abs_add_le
      (ℳ.retOrbTime wEnd (-((d₂ - r : ℕ) : ℤ)) -
        (ℳ.retOrbTime q (r : ℤ) - ℳ.retOrbTime q (d₂ : ℤ)))
      (S1 - ℳ.retOrbTime q (d₂ : ℤ))
    have hsum_r : (ℳ.retOrbTime wEnd (-((d₂ - r : ℕ) : ℤ)) -
        (ℳ.retOrbTime q (r : ℤ) - ℳ.retOrbTime q (d₂ : ℤ))) +
        (S1 - ℳ.retOrbTime q (d₂ : ℤ)) =
        ℳ.retOrbTime wEnd (-((d₂ - r : ℕ) : ℤ)) + S1 - ℳ.retOrbTime q (r : ℤ) := by ring
    rw [hsum_r] at htri
    linarith
  have h1 := htz_w1 r hr
  have h2 := htq_u2 r hr2
  have h3 := h2_t r hr2
  have ha1 := abs_sub_le (ℳ.symOrbTime w₁ (r : ℤ)) (ℳ.retOrbTime z (r : ℤ))
    (ℳ.symOrbTime w₂ (r : ℤ))
  have ha2 := abs_sub_le (ℳ.retOrbTime z (r : ℤ)) (ℳ.retOrbTime q (r : ℤ))
    (ℳ.symOrbTime w₂ (r : ℤ))
  have ha3 := abs_sub_le (ℳ.retOrbTime q (r : ℤ)) (ℳ.retOrbTime u₂ (r : ℤ))
    (ℳ.symOrbTime w₂ (r : ℤ))
  rw [abs_sub_comm (ℳ.symOrbTime w₁ (r : ℤ)) (ℳ.retOrbTime z (r : ℤ))] at ha1
  linarith

private lemma diamond_match_shifted (ℳ : BowenMarkovPartition 𝒟)
    {w₁ w₂ : TwoSidedMarkovSpace ℳ.trans} {d₁ d₂ : ℕ}
    (ha0 : w₁.1 0 = w₂.1 0)
    (had : w₁.1 (d₁ : ℤ) = w₂.1 (d₂ : ℤ))
    (hp0 : ℳ.symProj w₁ = ℳ.symProj w₂)
    (htd : ℳ.symOrbTime w₁ (d₁ : ℤ) = ℳ.symOrbTime w₂ (d₂ : ℤ)) :
    d₁ = d₂ ∧ ∀ r : ℕ, r ≤ d₁ →
      w₁.1 (r : ℤ) = w₂.1 (r : ℤ) ∧
      ℳ.symOrbTime w₁ (r : ℤ) = ℳ.symOrbTime w₂ (r : ℤ) := by
  have hbase := diamond_match_approx ℳ ha0 had hp0 htd
    (ε := 𝒟.τD / 16) (by positivity [𝒟.τD_pos]) (by linarith [𝒟.τD_pos])
  refine ⟨hbase.1, fun r hr ↦ ⟨(hbase.2 r hr).1, ?_⟩⟩
  by_contra hne
  have hpos : 0 < |ℳ.symOrbTime w₁ (r : ℤ) - ℳ.symOrbTime w₂ (r : ℤ)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  let δt := |ℳ.symOrbTime w₁ (r : ℤ) - ℳ.symOrbTime w₂ (r : ℤ)|
  let ε := min (δt / 2) (𝒟.τD / 16)
  have happrox := diamond_match_approx ℳ ha0 had hp0 htd
    (ε := ε) (lt_min (half_pos hpos) (by positivity [𝒟.τD_pos]))
    ((min_le_right _ _).trans_lt (by linarith [𝒟.τD_pos]))
  have hlt := (happrox.2 r hr).2
  have hle : 2 * ε ≤ δt := by
    have := min_le_left (δt / 2) (𝒟.τD / 16)
    linarith
  linarith

private lemma symOrbTime_nat_bounds (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (n : ℕ) :
    (n : ℝ) * 𝒟.τD ≤ ℳ.symOrbTime w (n : ℤ) ∧
    ℳ.symOrbTime w (n : ℤ) ≤ (n : ℝ) * (3 * 𝒟.α / 8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := ℳ.symOrbTime_step_bounds w (n : ℤ)
    push_cast at hstep ⊢
    exact ⟨by linarith, by linarith⟩

private lemma symOrbTime_neg_nat_bounds (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (n : ℕ) :
    -((n : ℝ) * (3 * 𝒟.α / 8)) ≤ ℳ.symOrbTime w (-(n : ℤ)) ∧
    ℳ.symOrbTime w (-(n : ℤ)) ≤ -((n : ℝ) * 𝒟.τD) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := ℳ.symOrbTime_step_bounds w (-((n + 1 : ℕ) : ℤ))
    have hadd : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    rw [hadd] at hstep
    push_cast at hstep ⊢
    exact ⟨by linarith, by linarith⟩

/-- Uniform finite-to-one fiber bound `K = (bHit * ℳ.count) ^ 2` for `ℳ.symFlowProj` on
`specialPhaseSpace ℳ.symRoof`. -/
public theorem fiber_encard_le_symFlowProj (ℳ : BowenMarkovPartition 𝒟)
    (hΛne : Λ.Nonempty) :
    let bHit := ⌊(3 * 𝒟.α / 8) / 𝒟.τD⌋₊ + 1
    let K := (bHit * ℳ.count) ^ 2
    0 < K ∧ ∀ y ∈ Λ, Set.encard {p : TwoSidedMarkovSpace ℳ.trans × ℝ |
      p ∈ specialPhaseSpace ℳ.symRoof ∧ ℳ.symFlowProj p = y} ≤ K := by
  classical
  intro bHit K
  have hcnt_pos : 0 < ℳ.count := bowenMarkovPartition_count_pos ℳ hΛne
  have hbHit_pos : 0 < bHit := Nat.succ_pos _
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨hK_pos, fun y _ ↦ ?_⟩
  let F : Set (TwoSidedMarkovSpace ℳ.trans × ℝ) :=
    {p | p ∈ specialPhaseSpace ℳ.symRoof ∧ ℳ.symFlowProj p = y}
  have hfin_card : ∀ S : Finset (TwoSidedMarkovSpace ℳ.trans × ℝ),
      (S : Set (TwoSidedMarkovSpace ℳ.trans × ℝ)) ⊆ F → S.card ≤ K := by
    intro S hSF
    let diffIdx : (TwoSidedMarkovSpace ℳ.trans × ℝ) ×
        (TwoSidedMarkovSpace ℳ.trans × ℝ) → ℕ := fun q ↦
      if hex : ∃ k : ℤ, q.1.1.1 k ≠ q.2.1.1 k then (Classical.choose hex).natAbs else 0
    let m0 : ℕ := (S ×ˢ S).sup diffIdx
    let t0 : ℝ := ((m0 + 2 : ℕ) : ℝ) * (3 * 𝒟.α / 8)
    let Tfun : TwoSidedMarkovSpace ℳ.trans × ℝ → ℤ → ℝ :=
      fun p k ↦ ℳ.symOrbTime p.1 k - p.2
    have hhit_pos : ∀ p ∈ S, ∃ k : ℤ, (m0 : ℤ) < k ∧
        Tfun p k ∈ Set.Ico t0 (t0 + 3 * 𝒟.α / 8) := by
      intro p hp
      have hpF := hSF hp
      have hhex : ∃ n : ℕ, t0 ≤ Tfun p (n : ℤ) := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((t0 + p.2) / 𝒟.τD)
        refine ⟨n, ?_⟩
        have h1 : t0 + p.2 < (n : ℝ) * 𝒟.τD := (div_lt_iff₀ 𝒟.τD_pos).mp hn
        have h2 := (symOrbTime_nat_bounds ℳ p.1 n).1
        dsimp only [Tfun]; linarith
      let n := Nat.find hhex
      have hn_ge : t0 ≤ Tfun p (n : ℤ) := Nat.find_spec hhex
      have hm0_lt : Tfun p (m0 : ℤ) < t0 := by
        have h1 := (symOrbTime_nat_bounds ℳ p.1 m0).2
        dsimp only [Tfun, t0]; push_cast; linarith [hpF.1.1, 𝒟.α_pos]
      have hn_gt : m0 < n := by
        by_contra hle
        have hmono := (ℳ.symOrbTime_strictMono p.1).monotone
          (show (n : ℤ) ≤ (m0 : ℤ) by omega)
        dsimp only [Tfun] at hn_ge hm0_lt; linarith
      have hprev_lt : Tfun p ((n - 1 : ℕ) : ℤ) < t0 :=
        lt_of_not_ge (Nat.find_min hhex (by omega : n - 1 < n))
      have hstep := (ℳ.symOrbTime_step_bounds p.1 ((n - 1 : ℕ) : ℤ)).2
      have hsucc : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      rw [hsucc] at hstep
      refine ⟨(n : ℤ), by omega, hn_ge, ?_⟩
      dsimp only [Tfun] at hprev_lt ⊢; linarith
    have hhit_neg : ∀ p ∈ S, ∃ k : ℤ, k < -(m0 : ℤ) ∧
        Tfun p k ∈ Set.Ico (-t0 - 3 * 𝒟.α / 8) (-t0) := by
      intro p hp
      have hpF := hSF hp
      have hhex : ∃ n : ℕ, Tfun p (-(n : ℤ)) < -t0 := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((t0 - p.2) / 𝒟.τD)
        refine ⟨n, ?_⟩
        have h1 : t0 - p.2 < (n : ℝ) * 𝒟.τD := (div_lt_iff₀ 𝒟.τD_pos).mp hn
        have h2 := (symOrbTime_neg_nat_bounds ℳ p.1 n).2
        dsimp only [Tfun]; linarith
      let n := Nat.find hhex
      have hn_lt : Tfun p (-(n : ℤ)) < -t0 := Nat.find_spec hhex
      have hm0_gt : -t0 < Tfun p (-(m0 : ℤ)) := by
        have h1 := (symOrbTime_neg_nat_bounds ℳ p.1 m0).1
        have h2 : p.2 < 3 * 𝒟.α / 8 := hpF.1.2.trans_le (ℳ.symRoof_bounds p.1).2
        dsimp only [Tfun, t0]; push_cast; linarith [𝒟.α_pos]
      have hn_gt : m0 < n := by
        by_contra hle
        have hmono := (ℳ.symOrbTime_strictMono p.1).monotone
          (show -(m0 : ℤ) ≤ -(n : ℤ) by omega)
        dsimp only [Tfun] at hn_lt hm0_gt; linarith
      have hprev_ge : -t0 ≤ Tfun p (-((n - 1 : ℕ) : ℤ)) :=
        le_of_not_gt (Nat.find_min hhex (by omega : n - 1 < n))
      have hstep := (ℳ.symOrbTime_step_bounds p.1 (-(n : ℤ))).2
      have hsucc : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
      rw [hsucc] at hstep
      refine ⟨-(n : ℤ), by omega, ?_, hn_lt⟩
      dsimp only [Tfun] at hprev_ge ⊢; linarith
    let kNeg : TwoSidedMarkovSpace ℳ.trans × ℝ → ℤ := fun p ↦
      if hp : p ∈ S then Classical.choose (hhit_neg p hp) else 0
    let kPos : TwoSidedMarkovSpace ℳ.trans × ℝ → ℤ := fun p ↦
      if hp : p ∈ S then Classical.choose (hhit_pos p hp) else 0
    have hkNeg : ∀ p ∈ S, kNeg p < -(m0 : ℤ) ∧
        Tfun p (kNeg p) ∈ Set.Ico (-t0 - 3 * 𝒟.α / 8) (-t0) := fun p hp ↦ by
      simp only [kNeg, hp, ↓reduceDIte]; exact Classical.choose_spec (hhit_neg p hp)
    have hkPos : ∀ p ∈ S, (m0 : ℤ) < kPos p ∧
        Tfun p (kPos p) ∈ Set.Ico t0 (t0 + 3 * 𝒟.α / 8) := fun p hp ↦ by
      simp only [kPos, hp, ↓reduceDIte]; exact Classical.choose_spec (hhit_pos p hp)
    let bucket : ℝ → ℝ → Fin bHit := fun a x ↦
      if hlt : ⌊(x - a) / 𝒟.τD⌋₊ < bHit then ⟨⌊(x - a) / 𝒟.τD⌋₊, hlt⟩
      else ⟨0, hbHit_pos⟩
    have hbucket_lt : ∀ {a x : ℝ}, x ∈ Set.Ico a (a + 3 * 𝒟.α / 8) →
        ⌊(x - a) / 𝒟.τD⌋₊ < bHit := fun {a x} hx ↦ by
      have hle : (x - a) / 𝒟.τD ≤ (3 * 𝒟.α / 8) / 𝒟.τD :=
        div_le_div_of_nonneg_right (by linarith [hx.2]) 𝒟.τD_pos.le
      exact Nat.lt_succ_of_le (Nat.floor_mono hle)
    have hbucket_close : ∀ {a x₁ x₂ : ℝ},
        x₁ ∈ Set.Ico a (a + 3 * 𝒟.α / 8) → x₂ ∈ Set.Ico a (a + 3 * 𝒟.α / 8) →
        bucket a x₁ = bucket a x₂ → |x₁ - x₂| < 𝒟.τD := by
      intro a x₁ x₂ h1 h2 heq
      have hl1 := hbucket_lt h1
      have hl2 := hbucket_lt h2
      simp only [bucket, hl1, hl2, ↓reduceDIte, Fin.mk.injEq] at heq
      set b := ⌊(x₁ - a) / 𝒟.τD⌋₊
      have hb1_lo : (b : ℝ) ≤ (x₁ - a) / 𝒟.τD :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr h1.1) 𝒟.τD_pos.le)
      have hb1_hi : (x₁ - a) / 𝒟.τD < (b : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb2_lo : (b : ℝ) ≤ (x₂ - a) / 𝒟.τD := by
        rw [heq]; exact Nat.floor_le (div_nonneg (sub_nonneg.mpr h2.1) 𝒟.τD_pos.le)
      have hb2_hi : (x₂ - a) / 𝒟.τD < (b : ℝ) + 1 := by
        rw [heq]; exact Nat.lt_floor_add_one _
      have hdiv : |(x₁ - a) / 𝒟.τD - (x₂ - a) / 𝒟.τD| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos 𝒟.τD_pos,
        div_lt_one 𝒟.τD_pos] at hdiv
      exact hdiv
    let tag : TwoSidedMarkovSpace ℳ.trans × ℝ →
        Fin bHit × Fin ℳ.count × Fin bHit × Fin ℳ.count := fun p ↦
      (bucket (-t0 - 3 * 𝒟.α / 8) (Tfun p (kNeg p)), p.1.1 (kNeg p),
       bucket t0 (Tfun p (kPos p)), p.1.1 (kPos p))
    have htag_inj : Set.InjOn tag (S : Set (TwoSidedMarkovSpace ℳ.trans × ℝ)) := by
      intro p₁ hp₁ p₂ hp₂ htag
      have hp₁F := hSF hp₁
      have hp₂F := hSF hp₂
      have hbn : bucket (-t0 - 3 * 𝒟.α / 8) (Tfun p₁ (kNeg p₁)) =
          bucket (-t0 - 3 * 𝒟.α / 8) (Tfun p₂ (kNeg p₂)) := congrArg Prod.fst htag
      have ha_neg : p₁.1.1 (kNeg p₁) = p₂.1.1 (kNeg p₂) := congrArg (fun z ↦ z.2.1) htag
      have hbp : bucket t0 (Tfun p₁ (kPos p₁)) = bucket t0 (Tfun p₂ (kPos p₂)) :=
        congrArg (fun z ↦ z.2.2.1) htag
      have ha_pos : p₁.1.1 (kPos p₁) = p₂.1.1 (kPos p₂) := congrArg (fun z ↦ z.2.2.2) htag
      have hmem_out : ∀ (p : TwoSidedMarkovSpace ℳ.trans × ℝ), p ∈ F → ∀ k : ℤ,
          φ (Tfun p k) y ∈ 𝒟.outerUnion := fun p hp k ↦ by
        rw [← hp.2, ℳ.symFlowProj_apply, ← h.1.add_apply,
          show Tfun p k + p.2 = ℳ.symOrbTime p.1 k by dsimp only [Tfun]; ring,
          ℳ.flow_symOrbTime p.1 k]
        exact (ℳ.secSet_subset_outerUnion (ℳ.symProj_mem_secSet _)).1
      have heq_time : ∀ {k₁ k₂ : ℤ}, |Tfun p₁ k₁ - Tfun p₂ k₂| < 𝒟.τD →
          Tfun p₁ k₁ = Tfun p₂ k₂ := fun {k₁ k₂} hlt ↦ by
        by_contra hne
        have hshift :
            φ (Tfun p₁ k₁ - Tfun p₂ k₂) (φ (Tfun p₂ k₂) y) ∈ 𝒟.outerUnion := by
          rw [← h.1.add_apply, sub_add_cancel]; exact hmem_out p₁ hp₁F k₁
        have hgt := 𝒟.tauD_lt_of_flow_mem_outerUnion (hmem_out p₂ hp₂F k₂) hshift
          (sub_ne_zero.mpr hne)
        linarith
      have hTn : Tfun p₁ (kNeg p₁) = Tfun p₂ (kNeg p₂) :=
        heq_time (hbucket_close (by simpa [sub_add_cancel] using (hkNeg p₁ hp₁).2)
          (by simpa [sub_add_cancel] using (hkNeg p₂ hp₂).2) hbn)
      have hTp : Tfun p₁ (kPos p₁) = Tfun p₂ (kPos p₂) :=
        heq_time (hbucket_close (hkPos p₁ hp₁).2 (hkPos p₂ hp₂).2 hbp)
      let w₁' := (twoSidedMarkovShift ℳ.trans ^ kNeg p₁) p₁.1
      let w₂' := (twoSidedMarkovShift ℳ.trans ^ kNeg p₂) p₂.1
      let d₁ : ℕ := (kPos p₁ - kNeg p₁).toNat
      let d₂ : ℕ := (kPos p₂ - kNeg p₂).toNat
      have hd₁_eq : (d₁ : ℤ) = kPos p₁ - kNeg p₁ :=
        Int.toNat_of_nonneg (by linarith [(hkNeg p₁ hp₁).1, (hkPos p₁ hp₁).1])
      have hd₂_eq : (d₂ : ℤ) = kPos p₂ - kNeg p₂ :=
        Int.toNat_of_nonneg (by linarith [(hkNeg p₂ hp₂).1, (hkPos p₂ hp₂).1])
      have ha0' : w₁'.1 0 = w₂'.1 0 := by
        simpa only [w₁', w₂', twoSidedMarkovShift_zpow_coe_apply, zero_add] using ha_neg
      have had' : w₁'.1 (d₁ : ℤ) = w₂'.1 (d₂ : ℤ) := by
        simpa only [w₁', w₂', twoSidedMarkovShift_zpow_coe_apply, hd₁_eq, hd₂_eq,
          sub_add_cancel] using ha_pos
      have hp0' : ℳ.symProj w₁' = ℳ.symProj w₂' := by
        rw [← ℳ.flow_symOrbTime p₁.1 (kNeg p₁), ← ℳ.flow_symOrbTime p₂.1 (kNeg p₂)]
        have h1 : φ (ℳ.symOrbTime p₁.1 (kNeg p₁)) (ℳ.symProj p₁.1) =
            φ (Tfun p₁ (kNeg p₁)) y := by
          rw [← hp₁F.2, ℳ.symFlowProj_apply, ← h.1.add_apply]
          rw [show Tfun p₁ (kNeg p₁) + p₁.2 = ℳ.symOrbTime p₁.1 (kNeg p₁) by
            dsimp only [Tfun]; ring]
        have h2 : φ (ℳ.symOrbTime p₂.1 (kNeg p₂)) (ℳ.symProj p₂.1) =
            φ (Tfun p₂ (kNeg p₂)) y := by
          rw [← hp₂F.2, ℳ.symFlowProj_apply, ← h.1.add_apply]
          rw [show Tfun p₂ (kNeg p₂) + p₂.2 = ℳ.symOrbTime p₂.1 (kNeg p₂) by
            dsimp only [Tfun]; ring]
        rw [h1, h2, hTn]
      have htd' : ℳ.symOrbTime w₁' (d₁ : ℤ) = ℳ.symOrbTime w₂' (d₂ : ℤ) := by
        have h1 := ℳ.symOrbTime_add p₁.1 (d₁ : ℤ) (kNeg p₁)
        have h2 := ℳ.symOrbTime_add p₂.1 (d₂ : ℤ) (kNeg p₂)
        have hs1 : (d₁ : ℤ) + kNeg p₁ = kPos p₁ := by omega
        have hs2 : (d₂ : ℤ) + kNeg p₂ = kPos p₂ := by omega
        rw [hs1] at h1
        rw [hs2] at h2
        dsimp only [Tfun, w₁', w₂'] at hTn hTp ⊢
        linarith
      obtain ⟨hd12, hmatch⟩ := diamond_match_shifted ℳ ha0' had' hp0' htd'
      have hT_match : ∀ r ≤ d₁,
          Tfun p₁ (kNeg p₁ + (r : ℤ)) = Tfun p₂ (kNeg p₂ + (r : ℤ)) := by
        intro r hr
        have h1 := ℳ.symOrbTime_add p₁.1 (r : ℤ) (kNeg p₁)
        have h2 := ℳ.symOrbTime_add p₂.1 (r : ℤ) (kNeg p₂)
        have hm := (hmatch r hr).2
        rw [add_comm] at h1 h2
        dsimp only [Tfun, w₁', w₂'] at hTn hm ⊢; linarith
      let r0 : ℕ := (-kNeg p₁).toNat
      have hr0_eq : (r0 : ℤ) = -kNeg p₁ :=
        Int.toNat_of_nonneg (by linarith [(hkNeg p₁ hp₁).1])
      have hr0_le : r0 + 1 ≤ d₁ := by
        have : (r0 : ℤ) + 1 ≤ (d₁ : ℤ) := by
          rw [hr0_eq, hd₁_eq]; linarith [(hkPos p₁ hp₁).1]
        omega
      let j0 : ℤ := kNeg p₂ + (r0 : ℤ)
      have hj0_eq : ℳ.symOrbTime p₂.1 j0 = p₂.2 - p₁.2 := by
        have h1 := hT_match r0 (Nat.le_of_succ_le hr0_le)
        rw [hr0_eq, add_neg_cancel] at h1
        dsimp only [Tfun] at h1
        rw [ℳ.symOrbTime_zero] at h1
        dsimp only [j0]; rw [hr0_eq]; linarith
      have hj0_succ : ℳ.symOrbTime p₂.1 (j0 + 1) = ℳ.symRoof p₁.1 - p₁.2 + p₂.2 := by
        have h1 := hT_match (r0 + 1) hr0_le
        have hsum1 : kNeg p₁ + ((r0 + 1 : ℕ) : ℤ) = 1 := by push_cast; omega
        have hsum2 : kNeg p₂ + ((r0 + 1 : ℕ) : ℤ) = j0 + 1 := by
          dsimp only [j0]; push_cast; ring
        rw [hsum1, hsum2] at h1
        have h1r : ℳ.symOrbTime p₁.1 1 = ℳ.symRoof p₁.1 := by
          simpa [ℳ.symOrbTime_zero] using ℳ.symOrbTime_succ p₁.1 0
        dsimp only [Tfun] at h1; linarith
      have h1r2 : ℳ.symOrbTime p₂.1 1 = ℳ.symRoof p₂.1 := by
        simpa [ℳ.symOrbTime_zero] using ℳ.symOrbTime_succ p₂.1 0
      have hj0_lt : j0 < 1 := by
        by_contra hge
        have hmono := (ℳ.symOrbTime_strictMono p₂.1).monotone (le_of_not_gt hge)
        linarith [hp₁F.1.1, hp₂F.1.2]
      have hj0_gt : 0 < j0 + 1 := by
        by_contra hle
        have hmono := (ℳ.symOrbTime_strictMono p₂.1).monotone (le_of_not_gt hle)
        rw [ℳ.symOrbTime_zero] at hmono
        linarith [hp₁F.1.2, hp₂F.1.1]
      have hj0 : j0 = 0 := by omega
      have hs_eq : p₁.2 = p₂.2 := by
        rw [hj0, ℳ.symOrbTime_zero] at hj0_eq; linarith
      have hk_eq : kNeg p₁ = kNeg p₂ := by dsimp only [j0] at hj0; omega
      have hw_eq : p₁.1 = p₂.1 := by
        by_contra hne
        have hex : ∃ k : ℤ, p₁.1.1 k ≠ p₂.1.1 k := by
          by_contra hall
          exact hne (Subtype.ext (funext fun k ↦ by
            by_contra hk; exact hall ⟨k, hk⟩))
        let k := Classical.choose hex
        have hk_ne : p₁.1.1 k ≠ p₂.1.1 k := Classical.choose_spec hex
        have hk_le : k.natAbs ≤ m0 := by
          have hmem : (p₁, p₂) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hp₁, hp₂⟩
          have hsup := Finset.le_sup (f := diffIdx) hmem
          simpa only [diffIdx, hex, ↓reduceDIte] using hsup
        have hk_abs : |k| ≤ (m0 : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hk_le
        let rk : ℕ := (k - kNeg p₁).toNat
        have hrk_eq : (rk : ℤ) = k - kNeg p₁ :=
          Int.toNat_of_nonneg (by linarith [(hkNeg p₁ hp₁).1, (abs_le.mp hk_abs).1])
        have hrk_le : rk ≤ d₁ := by
          have : (rk : ℤ) ≤ (d₁ : ℤ) := by
            rw [hrk_eq, hd₁_eq]; linarith [(hkPos p₁ hp₁).1, (abs_le.mp hk_abs).2]
          omega
        have hm := (hmatch rk hrk_le).1
        simp only [w₁', w₂', twoSidedMarkovShift_zpow_coe_apply, ← hk_eq, hrk_eq,
          sub_add_cancel] at hm
        exact hk_ne hm
      exact Prod.ext hw_eq hs_eq
    have hcard := Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _) htag_inj
    simpa [Fintype.card_prod, K, sq, mul_assoc] using hcard
  have hF_fin : F.Finite := by
    by_contra hinf
    obtain ⟨S, hSF, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 1)
    have hle := hfin_card S hSF
    omega
  rw [hF_fin.encard_eq_coe_toFinset_card]
  exact_mod_cast hfin_card hF_fin.toFinset (by simp)

end DiamondFiberBound

end Dynamics
