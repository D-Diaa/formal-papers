module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovSubdivision
public import PaperLib.Dynamics.HyperbolicMarkovCoding.PrimitiveReduction

import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovCells

/-!
# Symbolic Coding Map, Hölder Roof Function, and Suspension Semiconjugacy

Given a finite Bowen Markov partition `ℳ : BowenMarkovPartition 𝒟` on a hyperbolic flow basic
set `Λ`, this module constructs the symbolic coding data over `TwoSidedMarkovSpace ℳ.trans`:

1. Quantitative return-time Lipschitz estimate (`abs_retTime_sub_le`) and windowed exponential
   separation (`dist_le_of_same_disks_window`).
2. Bi-infinite return iteration `ℳ.retIter` and cumulative return times `ℳ.retOrbTime`.
3. Open symbolic cylinders `ℳ.openCyl`, the continuous symbolic projection `ℳ.symProj` with
   exponentially decaying cylinder diameters, the Hölder roof function `ℳ.symRoof`, the
   suspension projection `ℳ.symFlowProj` semiconjugating `specialSemiflow` to `φ`, and
   bi-infinite symbolic orbit times `ℳ.symOrbTime`.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped BigOperators Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Return-Time Lipschitz Estimate and Windowed Exponential Separation -/

section ReturnSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Prefactor in the exponential separation bound for orbits sharing transverse disks. -/
@[expose] public noncomputable def bowenSepConst
    (P : FlowShadowingParams h 𝒜 1 1) : ℝ :=
  (4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)) / P.θ ^ 2

/-- Contraction ratio `P.θ ^ 𝒟.τD ∈ (0, 1)` per discrete return step. -/
@[expose] public noncomputable def bowenSepRatio (𝒟 : CrossSectionFamily B) : ℝ :=
  P.θ ^ 𝒟.τD

@[simp] public lemma bowenSepConst_eq (P : FlowShadowingParams h 𝒜 1 1) :
    bowenSepConst P =
      (4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)) / P.θ ^ 2 := rfl

@[simp] public lemma bowenSepRatio_eq (𝒟 : CrossSectionFamily B) :
    bowenSepRatio 𝒟 = P.θ ^ 𝒟.τD := rfl

public lemma bowenSepConst_pos (P : FlowShadowingParams h 𝒜 1 1) :
    0 < bowenSepConst P := by
  have hCN : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  rw [bowenSepConst_eq]
  positivity [P.BCh_pos, P.ρH_pos, 𝒜.cDist_pos, P.cE_pos, P.θ_pos]

public lemma bowenSepRatio_pos (𝒟 : CrossSectionFamily B) : 0 < bowenSepRatio 𝒟 :=
  Real.rpow_pos_of_pos P.θ_pos 𝒟.τD

public lemma bowenSepRatio_lt_one (𝒟 : CrossSectionFamily B) : bowenSepRatio 𝒟 < 1 :=
  Real.rpow_lt_one P.θ_pos.le P.θ_lt_one 𝒟.τD_pos

public lemma three_alpha_div_eight_le_one (𝒟 : CrossSectionFamily B) :
    3 * 𝒟.α / 8 ≤ 1 := by
  have hα : 𝒟.α ≤ 1 / 4 := 𝒟.α_le.trans (min_le_left _ _)
  linarith [𝒟.α_pos]

private lemma three_alpha_div_eight_le_rBox (𝒟 : CrossSectionFamily B) :
    3 * 𝒟.α / 8 ≤ P.rBox / (4 * max P.BCh 1) := by
  have hB1 : 1 ≤ max P.BCh 1 := le_max_right _ _
  have hB1p : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos hB1
  have h1 : 𝒟.α ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1) :=
    𝒟.α_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2 : P.rBox / (4 * max P.BCh 1 * max P.BCh 1) ≤ P.rBox / (4 * max P.BCh 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : max P.BCh 1 ≤ max P.BCh 1 * max P.BCh 1 :=
      le_mul_of_one_le_right hB1p.le hB1
    nlinarith [P.rBox_pos]
  linarith [𝒟.α_pos, h1.trans h2]

private lemma dist_le_ρBrInner_half (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count}
    {x₁ x₂ : M} (hx₁ : x₁ ∈ 𝒟.outerDisk k) (hx₂ : x₂ ∈ 𝒟.outerDisk k) :
    dist x₂ x₁ ≤ B.ρBrInner / 2 := by
  have h1 := 𝒟.dist_center_le_ρBrInner_quarter hx₁
  have h2 := 𝒟.dist_center_le_ρBrInner_quarter hx₂
  have htri := dist_triangle_right x₂ x₁ (𝒟.center k)
  linarith

private lemma Lsp_mul_ρBrInner_half_le (B : FlowBracketParams P) :
    B.Lsp * (B.ρBrInner / 2) ≤ min (B.δProj / 8) (B.ρBr / 8) ∧
    (2 * P.BCh / 𝒜.cDist) * (B.Lsp * (B.ρBrInner / 2)) ≤ min (B.δT / 32) (1 / 32) := by
  have hcoef : 2 * B.Lsp ≤ 2 * B.Lsp * (B.Cbr + 1) + 1 := by
    nlinarith [B.Lsp_pos, B.Cbr_pos]
  have h1 : 2 * B.Lsp * B.ρBrInner ≤ (2 * B.Lsp * (B.Cbr + 1) + 1) * B.ρBrInner :=
    mul_le_mul_of_nonneg_right hcoef B.ρBrInner_pos.le
  have hhol := B.ρBrInner_hol
  have hholT := B.ρBrInner_holTime
  constructor
  · refine le_min ?_ ?_
    · have := h1.trans (hhol.trans (min_le_left _ _)); linarith
    · have := h1.trans (hhol.trans (min_le_right _ _)); linarith
  · have hmul : (2 * P.BCh / 𝒜.cDist) * (2 * B.Lsp * B.ρBrInner) ≤
        (2 * P.BCh / 𝒜.cDist) * (2 * B.Lsp * (B.Cbr + 1) + 1) * B.ρBrInner := by
      have hpos : 0 ≤ 2 * P.BCh / 𝒜.cDist := by positivity [P.BCh_pos, 𝒜.cDist_pos]
      calc (2 * P.BCh / 𝒜.cDist) * (2 * B.Lsp * B.ρBrInner)
          ≤ (2 * P.BCh / 𝒜.cDist) * ((2 * B.Lsp * (B.Cbr + 1) + 1) * B.ρBrInner) :=
            mul_le_mul_of_nonneg_left h1 hpos
        _ = (2 * P.BCh / 𝒜.cDist) * (2 * B.Lsp * (B.Cbr + 1) + 1) * B.ρBrInner := by ring
    refine le_min ?_ ?_
    · have := hmul.trans (hholT.trans (min_le_left _ _)); linarith
    · have := hmul.trans (hholT.trans (min_le_right _ _)); linarith

/-- One-step return-time Lipschitz bound between two points on the same outer disk `k` whose
short flow images land on the same outer disk `l`. -/
public lemma abs_retTime_sub_le (𝒟 : CrossSectionFamily B) {k l : Fin 𝒟.count}
    {x₁ x₂ : M} {t₁ t₂ : ℝ}
    (hx₁ : x₁ ∈ 𝒟.outerDisk k ∩ Λ) (hx₂ : x₂ ∈ 𝒟.outerDisk k ∩ Λ)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) (3 * 𝒟.α / 8))
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) (3 * 𝒟.α / 8))
    (hφ₁ : φ t₁ x₁ ∈ 𝒟.outerDisk l ∩ Λ)
    (hφ₂ : φ t₂ x₂ ∈ 𝒟.outerDisk l ∩ Λ) :
    |t₂ - t₁| ≤ (2 * P.BCh / 𝒜.cDist) * B.Lsp * dist x₂ x₁ ∧
    |t₂ - t₁| ≤ min (B.δT / 32) (1 / 32) := by
  have hd_le : dist x₂ x₁ ≤ B.ρBrInner / 2 := dist_le_ρBrInner_half 𝒟 hx₁.1 hx₂.1
  have ht₁_Icc : t₁ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ht₁.1], ht₁.2.trans (three_alpha_div_eight_le_one 𝒟)⟩
  have hlip := B.flow_space_lip t₁ ht₁_Icc x₂ hx₂.2 x₁ hx₁.2
  have hL := Lsp_mul_ρBrInner_half_le B
  have hφ_dist : dist (φ t₁ x₂) (φ t₁ x₁) ≤ B.δProj / 8 :=
    hlip.trans ((mul_le_mul_of_nonneg_left hd_le B.Lsp_pos.le).trans
      (hL.1.trans (min_le_left _ _)))
  have hc₁ : dist (φ t₁ x₁) (𝒟.center l) ≤ B.δProj / 4 :=
    (Metric.mem_closedBall.mp (𝒟.outerDisk_subset_closedBall l hφ₁.1)).trans
      ((𝒟.rad_le_br l).trans (min_le_right _ _))
  have hb₁ : φ t₁ x₁ ∈ Metric.ball (𝒟.center l)
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk hφ₁.1
  have hb₂ : φ t₁ x₂ ∈ Metric.ball (𝒟.center l)
      (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq, Metric.mem_ball]
    have htri := dist_triangle (φ t₁ x₂) (φ t₁ x₁) (𝒟.center l)
    linarith [B.δProj_pos]
  have hdt_le : |t₁ - t₂| ≤ P.rBox / (4 * max P.BCh 1) := by
    have h1 : |t₁ - t₂| ≤ 3 * 𝒟.α / 8 := abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2],
      by linarith [ht₁.2, ht₂.1]⟩
    exact h1.trans (three_alpha_div_eight_le_rBox 𝒟)
  have hshift : φ t₁ x₂ = φ (t₁ - t₂) (φ t₂ x₂) := by
    rw [← h.1.add_apply, sub_add_cancel]
  have hpr₂ := (projToDisk_flow_outerDisk 𝒟 hφ₂.1 hdt_le).2.1
  rw [← hshift, neg_sub] at hpr₂
  have hpr₁ := (projToDisk_flow_outerDisk 𝒟 hφ₁.1 (s := 0)
    (by rw [abs_zero]; positivity [P.rBox_pos])).2.1
  rw [h.1.zero_apply, neg_zero] at hpr₁
  have htm := (projToDisk_lipschitz_on_ball P (𝒟.center_mem l)
    (𝒟.chart_cover l) hb₂ hb₁).2.1
  rw [hpr₂, hpr₁, sub_zero] at htm
  have hbd1 : |t₂ - t₁| ≤ (2 * P.BCh / 𝒜.cDist) * B.Lsp * dist x₂ x₁ := by
    calc |t₂ - t₁| ≤ (2 * P.BCh / 𝒜.cDist) * dist (φ t₁ x₂) (φ t₁ x₁) := htm
      _ ≤ (2 * P.BCh / 𝒜.cDist) * (B.Lsp * dist x₂ x₁) :=
          mul_le_mul_of_nonneg_left hlip (by positivity [P.BCh_pos, 𝒜.cDist_pos])
      _ = (2 * P.BCh / 𝒜.cDist) * B.Lsp * dist x₂ x₁ := by ring
  refine ⟨hbd1, ?_⟩
  calc |t₂ - t₁| ≤ (2 * P.BCh / 𝒜.cDist) * B.Lsp * dist x₂ x₁ := hbd1
    _ ≤ (2 * P.BCh / 𝒜.cDist) * B.Lsp * (B.ρBrInner / 2) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos])
    _ = (2 * P.BCh / 𝒜.cDist) * (B.Lsp * (B.ρBrInner / 2)) := by ring
    _ ≤ min (B.δT / 32) (1 / 32) := hL.2

/-- Drift reset over any block `[a, b]` of return steps with total orbit-1 elapsed time `≤ 1`. -/
private lemma abs_block_time_drift_le (𝒟 : CrossSectionFamily B)
    {x₁ x₂ : M} {s₁ s₂ : ℤ → ℝ} {d : ℤ → Fin 𝒟.count} {a : ℤ}
    (hx₁ : x₁ ∈ Λ) (hx₂ : x₂ ∈ Λ) :
    ∀ m : ℕ,
      (∀ j : ℤ, a ≤ j → j ≤ a + (m : ℤ) →
        φ (s₁ j) x₁ ∈ 𝒟.outerDisk (d j) ∧ φ (s₂ j) x₂ ∈ 𝒟.outerDisk (d j)) →
      (∀ j : ℤ, a ≤ j → j < a + (m : ℤ) →
        s₁ (j + 1) - s₁ j ∈ Set.Icc (0 : ℝ) (3 * 𝒟.α / 8) ∧
        s₂ (j + 1) - s₂ j ∈ Set.Icc (0 : ℝ) (3 * 𝒟.α / 8)) →
      s₁ (a + (m : ℤ)) - s₁ a ≤ 1 →
      |(s₂ (a + (m : ℤ)) - s₂ a) - (s₁ (a + (m : ℤ)) - s₁ a)| ≤
        min (B.δT / 32) (1 / 32) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _
    simp only [Nat.cast_zero, add_zero, sub_self, abs_zero]
    exact le_min (by positivity [B.δT_pos]) (by norm_num)
  | succ m ih =>
    intro hdisk hstep htot
    let j : ℤ := a + (m : ℤ)
    have hjm : a + ((m + 1 : ℕ) : ℤ) = j + 1 := by dsimp only [j]; push_cast; ring
    have hstep_j := hstep j (by dsimp only [j]; omega) (by rw [hjm]; omega)
    have htot_m : s₁ j - s₁ a ≤ 1 := by
      have : s₁ (j + 1) - s₁ a ≤ 1 := hjm ▸ htot
      linarith [hstep_j.1.1]
    have hih := ih (fun k hk1 hk2 ↦ hdisk k hk1 (by rw [hjm]; omega))
      (fun k hk1 hk2 ↦ hstep k hk1 (by rw [hjm]; omega)) htot_m
    have hdj := hdisk j (by dsimp only [j]; omega) (by rw [hjm]; omega)
    have hdj1 := hdisk (j + 1) (by dsimp only [j]; omega) (by rw [hjm])
    have hda := hdisk a le_rfl (by omega)
    have hstep_bd := (abs_retTime_sub_le 𝒟
      ⟨hdj.1, h.mem_of_flow _ hx₁⟩ ⟨hdj.2, h.mem_of_flow _ hx₂⟩
      hstep_j.1 hstep_j.2
      ⟨by rw [← h.1.add_apply, sub_add_cancel]; exact hdj1.1,
        h.mem_of_flow _ (h.mem_of_flow _ hx₁)⟩
      ⟨by rw [← h.1.add_apply, sub_add_cancel]; exact hdj1.2,
        h.mem_of_flow _ (h.mem_of_flow _ hx₂)⟩).2
    let Δ : ℝ := (s₂ (j + 1) - s₂ a) - (s₁ (j + 1) - s₁ a)
    have hΔ_eq : Δ = ((s₂ j - s₂ a) - (s₁ j - s₁ a)) +
        ((s₂ (j + 1) - s₂ j) - (s₁ (j + 1) - s₁ j)) := by dsimp only [Δ]; ring
    have hΔ_le : |Δ| ≤ min (B.δT / 16) (1 / 16) := by
      have htri := hΔ_eq ▸ abs_add_le ((s₂ j - s₂ a) - (s₁ j - s₁ a))
        ((s₂ (j + 1) - s₂ j) - (s₁ (j + 1) - s₁ j))
      refine le_min ?_ ?_
      · linarith [hih.trans (min_le_left _ _), hstep_bd.trans (min_le_left _ _)]
      · linarith [hih.trans (min_le_right _ _), hstep_bd.trans (min_le_right _ _)]
    have hΔ_rBox : |-Δ| ≤ P.rBox / (4 * max P.BCh 1) := by
      rw [abs_neg]
      have h1 : |Δ| ≤ B.δT / 16 := hΔ_le.trans (min_le_left _ _)
      rw [B.δT_eq] at h1
      have hB1p : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hpos : 0 < P.rBox / (4 * max P.BCh 1) := div_pos P.rBox_pos (by positivity)
      have h32 : P.rBox / (8 * max P.BCh 1) / 16 = (P.rBox / (4 * max P.BCh 1)) / 32 := by ring
      linarith
    have hs₁_nn : 0 ≤ s₁ (j + 1) - s₁ a := by
      have hmono : ∀ r : ℕ, r ≤ m + 1 → s₁ a ≤ s₁ (a + (r : ℤ)) := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ihr =>
          intro hr
          have h1 := ihr (Nat.le_of_succ_le hr)
          have h2 := (hstep (a + (r : ℤ)) (by omega) (by omega)).1.1
          have hcast : a + ((r + 1 : ℕ) : ℤ) = a + (r : ℤ) + 1 := by push_cast; ring
          rw [hcast]; linarith
      have := hmono (m + 1) le_rfl
      rw [hjm] at this; linarith
    have ht_Icc : s₁ (j + 1) - s₁ a ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith, hjm ▸ htot⟩
    let y₂ := φ (s₁ (j + 1) - s₁ a) (φ (s₂ a) x₂)
    let y₁ := φ (s₁ (j + 1)) x₁
    have hy₁_eq : y₁ = φ (s₁ (j + 1) - s₁ a) (φ (s₁ a) x₁) := by
      dsimp only [y₁]; rw [← h.1.add_apply, sub_add_cancel]
    have hda_dist : dist (φ (s₂ a) x₂) (φ (s₁ a) x₁) ≤ B.ρBrInner / 2 :=
      dist_le_ρBrInner_half 𝒟 hda.1 hda.2
    have hL := Lsp_mul_ρBrInner_half_le B
    have hy_dist : dist y₂ y₁ ≤ B.Lsp * (B.ρBrInner / 2) := by
      rw [hy₁_eq]
      exact (B.flow_space_lip _ ht_Icc _ (h.mem_of_flow _ hx₂) _ (h.mem_of_flow _ hx₁)).trans
        (mul_le_mul_of_nonneg_left hda_dist B.Lsp_pos.le)
    have hc₁ : dist y₁ (𝒟.center (d (j + 1))) ≤ B.δProj / 4 :=
      (Metric.mem_closedBall.mp (𝒟.outerDisk_subset_closedBall (d (j + 1)) hdj1.1)).trans
        ((𝒟.rad_le_br (d (j + 1))).trans (min_le_right _ _))
    have hb₁ : y₁ ∈ Metric.ball (𝒟.center (d (j + 1)))
        (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
      rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk hdj1.1
    have hb₂ : y₂ ∈ Metric.ball (𝒟.center (d (j + 1)))
        (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
      rw [← B.δProj_eq, Metric.mem_ball]
      have htri := dist_triangle y₂ y₁ (𝒟.center (d (j + 1)))
      have h8 := hy_dist.trans (hL.1.trans (min_le_left _ _))
      linarith [B.δProj_pos]
    have hy₂_shift : y₂ = φ (-Δ) (φ (s₂ (j + 1)) x₂) := by
      dsimp only [y₂, Δ]
      rw [← h.1.add_apply, ← h.1.add_apply]
      congr 2; ring
    have hpr₂ := (projToDisk_flow_outerDisk 𝒟 hdj1.2 hΔ_rBox).2.1
    rw [← hy₂_shift, neg_neg] at hpr₂
    have hpr₁ := (projToDisk_flow_outerDisk 𝒟 hdj1.1 (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])).2.1
    rw [h.1.zero_apply, neg_zero] at hpr₁
    have htm := (projToDisk_lipschitz_on_ball P (𝒟.center_mem (d (j + 1)))
      (𝒟.chart_cover (d (j + 1))) hb₂ hb₁).2.1
    rw [hpr₂, hpr₁, sub_zero] at htm
    rw [hjm]
    calc |Δ| ≤ (2 * P.BCh / 𝒜.cDist) * dist y₂ y₁ := htm
      _ ≤ (2 * P.BCh / 𝒜.cDist) * (B.Lsp * (B.ρBrInner / 2)) :=
          mul_le_mul_of_nonneg_left hy_dist (by positivity [P.BCh_pos, 𝒜.cDist_pos])
      _ ≤ min (B.δT / 32) (1 / 32) := hL.2

/-- Windowed exponential separation for two points whose return orbits visit the same sequence of
outer disks over `[-N, N]` with step times in `[𝒟.τD, 3 * 𝒟.α / 8]`. -/
public theorem dist_le_of_same_disks_window (𝒟 : CrossSectionFamily B)
    {N : ℕ} {x₁ x₂ : M} {s₁ s₂ : ℤ → ℝ} {d : ℤ → Fin 𝒟.count}
    (hx₁ : x₁ ∈ Λ) (hx₂ : x₂ ∈ Λ) (hs₁0 : s₁ 0 = 0) (hs₂0 : s₂ 0 = 0)
    (hdisk : ∀ j : ℤ, |j| ≤ (N : ℤ) →
      φ (s₁ j) x₁ ∈ 𝒟.outerDisk (d j) ∧ φ (s₂ j) x₂ ∈ 𝒟.outerDisk (d j))
    (hstep : ∀ j : ℤ, -(N : ℤ) ≤ j → j < (N : ℤ) →
      s₁ (j + 1) - s₁ j ∈ Set.Icc 𝒟.τD (3 * 𝒟.α / 8) ∧
      s₂ (j + 1) - s₂ j ∈ Set.Icc 𝒟.τD (3 * 𝒟.α / 8)) :
    dist x₂ x₁ ≤ bowenSepConst P * (bowenSepRatio 𝒟) ^ N := by
  classical
  let M : ℕ := ⌊(N : ℝ) * 𝒟.τD⌋₊ - 1
  have hθ_pow : P.θ ^ M ≤ (bowenSepRatio 𝒟) ^ N / P.θ ^ 2 := by
    have hfloor : (N : ℝ) * 𝒟.τD < (⌊(N : ℝ) * 𝒟.τD⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hM_ge : (N : ℝ) * 𝒟.τD - 2 ≤ (M : ℝ) := by
      have hcast : (⌊(N : ℝ) * 𝒟.τD⌋₊ : ℝ) ≤ (M : ℝ) + 1 := by
        dsimp only [M]
        rcases eq_or_ne ⌊(N : ℝ) * 𝒟.τD⌋₊ 0 with h0 | hne
        · rw [h0]; norm_num
        · have hge1 : 1 ≤ ⌊(N : ℝ) * 𝒟.τD⌋₊ := Nat.one_le_iff_ne_zero.mpr hne
          rw [Nat.cast_sub hge1]; norm_num
      linarith
    calc P.θ ^ M = P.θ ^ (M : ℝ) := (Real.rpow_natCast P.θ M).symm
      _ ≤ P.θ ^ ((N : ℝ) * 𝒟.τD - 2) :=
          Real.rpow_le_rpow_of_exponent_ge P.θ_pos P.θ_lt_one.le hM_ge
      _ = P.θ ^ ((N : ℝ) * 𝒟.τD) / P.θ ^ (2 : ℝ) := Real.rpow_sub P.θ_pos _ _
      _ = (P.θ ^ 𝒟.τD) ^ N / P.θ ^ 2 := by
          rw [mul_comm, Real.rpow_mul P.θ_pos.le, Real.rpow_natCast, Real.rpow_two]
  have hd0 := hdisk 0 (by simp)
  rw [hs₁0, hs₂0, h.1.zero_apply, h.1.zero_apply] at hd0
  have hK_nn : 0 ≤ 4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE) := by
    have hCN : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
    positivity [P.BCh_pos, P.ρH_pos, 𝒜.cDist_pos, P.cE_pos]
  have hρ_le_δSep : B.ρBr ≤ B.δSep / 8 := by
    have h1 := B.ρBr_dist; nlinarith [B.Cbr_pos, B.ρBr_pos]
  have hwin_M : dist x₂ x₁ ≤
      (4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)) * P.θ ^ M := by
    by_cases hM0 : M = 0
    · rw [hM0]
      refine dist_on_transDisk_le_of_shadow_window P (𝒟.center_mem (d 0))
        (𝒟.chart_cover (d 0)) hx₁ hx₂ (𝒟.outerDisk_subset_rBox (d 0) hd0.1)
        (𝒟.outerDisk_subset_rBox (d 0) hd0.2) (σ₁ := fun _ ↦ 0)
        (σ₂ := fun _ ↦ 0) rfl rfl
        (fun k hk1 hk2 ↦ by omega) (fun k hk1 hk2 ↦ by omega) fun k hk ↦ ?_
      rw [h.1.zero_apply, h.1.zero_apply, ← B.δSep_eq]
      have h1 := dist_le_ρBrInner_half 𝒟 hd0.1 hd0.2
      linarith [B.ρBrInner_le, B.ρBrInner_pos, B.δSep_pos]
    · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
      have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ (N : ℝ) * 𝒟.τD := by
        have hge1 : 1 ≤ ⌊(N : ℝ) * 𝒟.τD⌋₊ := by dsimp only [M] at hM_pos; omega
        have heq : M + 1 = ⌊(N : ℝ) * 𝒟.τD⌋₊ := Nat.sub_add_cancel hge1
        rw [heq]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) 𝒟.τD_pos.le)
      have hs₁_pos : ∀ k : ℕ, k ≤ N → (k : ℝ) * 𝒟.τD ≤ s₁ (k : ℤ) := by
        intro k
        induction k with
        | zero => intro _; simp [hs₁0]
        | succ k ih =>
          intro hk
          have h1 := ih (Nat.le_of_succ_le hk)
          have h2 := (hstep (k : ℤ) (by omega) (by omega)).1.1
          push_cast; linarith
      have hs₁_neg : ∀ k : ℕ, k ≤ N → s₁ (-(k : ℤ)) ≤ -((k : ℝ) * 𝒟.τD) := by
        intro k
        induction k with
        | zero => intro _; simp [hs₁0]
        | succ k ih =>
          intro hk
          have h1 := ih (Nat.le_of_succ_le hk)
          have h2 := (hstep (-((k + 1 : ℕ) : ℤ)) (by omega) (by omega)).1.1
          have hadd : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
          rw [hadd] at h2
          push_cast at h2 ⊢; linarith
      have hs₁_top : ((M : ℝ) + 1) ≤ s₁ (N : ℤ) := by
        have := hM1_le.trans (hs₁_pos N le_rfl); push_cast at this; linarith
      have hs₁_bot : s₁ (-(N : ℤ)) ≤ -((M : ℝ) + 1) := by
        have := (hs₁_neg N le_rfl).trans (neg_le_neg hM1_le); push_cast at this; linarith
      have hs₁_mono : ∀ j₁ j₂ : ℤ,
          -(N : ℤ) ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ (N : ℤ) →
          s₁ j₁ ≤ s₁ j₂ := by
        intro j₁ j₂ hj₁ hle hj₂
        let r : ℕ := (j₂ - j₁).toNat
        have hj₂_eq : j₂ = j₁ + (r : ℤ) := by dsimp only [r]; omega
        rw [hj₂_eq]
        have haux : ∀ n : ℕ,
            j₁ + (n : ℤ) ≤ (N : ℤ) → s₁ j₁ ≤ s₁ (j₁ + (n : ℤ)) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            have h1 := ihn (by omega)
            have h2 := (hstep (j₁ + (n : ℤ)) (by omega) (by omega)).1.1
            have hcast : j₁ + ((n + 1 : ℕ) : ℤ) = j₁ + (n : ℤ) + 1 := by push_cast; ring
            rw [hcast]; linarith [𝒟.τD_pos]
        exact haux r (by omega)
      have hIm_ne : ∀ m : ℤ, |m| ≤ (M : ℤ) →
          ((Finset.Ico (-(N : ℤ)) (N : ℤ)).filter fun j ↦ s₁ j ≤ (m : ℝ)).Nonempty := by
        intro m hm
        refine ⟨-(N : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩, ?_⟩⟩
        · have hN_pos : 0 < N := by
            by_contra h0
            have hNeq : N = 0 := by omega
            subst hNeq; simp at hM1_le; linarith
          omega
        · have hm_ge : -((M : ℝ)) ≤ (m : ℝ) := by
            have := (abs_le.mp hm).1; exact_mod_cast this
          linarith
      let idx : ∀ m : ℤ, |m| ≤ (M : ℤ) → ℤ := fun m hm ↦
        ((Finset.Ico (-(N : ℤ)) (N : ℤ)).filter fun j ↦ s₁ j ≤ (m : ℝ)).max'
          (hIm_ne m hm)
      have hidx_props : ∀ (m : ℤ) (hm : |m| ≤ (M : ℤ)),
          -(N : ℤ) ≤ idx m hm ∧ idx m hm < (N : ℤ) ∧
          s₁ (idx m hm) ≤ (m : ℝ) ∧ (m : ℝ) < s₁ (idx m hm + 1) := by
        intro m hm
        have hmem := Finset.max'_mem _ (hIm_ne m hm)
        obtain ⟨hIco, hle⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hIco
        have hlo' : -(N : ℤ) ≤ idx m hm := hlo
        have hhi' : idx m hm < (N : ℤ) := hhi
        refine ⟨hlo', hhi', hle, ?_⟩
        by_contra hnot
        have hle1 : s₁ (idx m hm + 1) ≤ (m : ℝ) := le_of_not_gt hnot
        by_cases heq : idx m hm + 1 = (N : ℤ)
        · rw [heq] at hle1
          have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mp hm).2
          linarith
        · have hmem1 : idx m hm + 1 ∈
              (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter fun j ↦ s₁ j ≤ (m : ℝ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hle1⟩
          have hmax : idx m hm + 1 ≤ idx m hm := Finset.le_max' _ _ hmem1
          omega
      have h0_abs : |(0 : ℤ)| ≤ (M : ℤ) := by simp
      have hidx0 : idx 0 h0_abs = 0 := by
        have hp0 := hidx_props 0 h0_abs
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : idx 0 h0_abs + 1 ≤ 0 := by omega
          have hmono := hs₁_mono (idx 0 h0_abs + 1) 0 (by omega) h1 (by omega)
          rw [hs₁0] at hmono
          have : (0 : ℝ) < s₁ (idx 0 h0_abs + 1) := by simpa using hp0.2.2.2
          linarith
        · have h1 : (1 : ℤ) ≤ idx 0 h0_abs := by omega
          have hstep0 := (hstep 0 (by omega) (by omega)).1.1
          rw [zero_add, hs₁0, sub_zero] at hstep0
          have hmono := hs₁_mono 1 (idx 0 h0_abs) (by omega) h1 (by omega)
          have : s₁ (idx 0 h0_abs) ≤ 0 := by simpa using hp0.2.2.1
          linarith [𝒟.τD_pos]
      let σ₁ : ℤ → ℝ := fun m ↦ (m : ℝ)
      let σ₂ : ℤ → ℝ := fun m ↦
        if hm : |m| ≤ (M : ℤ) then s₂ (idx m hm) + ((m : ℝ) - s₁ (idx m hm))
        else (m : ℝ)
      have hσ₁0 : σ₁ 0 = 0 := by simp [σ₁]
      have hσ₂0 : σ₂ 0 = 0 := by
        dsimp only [σ₂]
        simp only [h0_abs, ↓reduceDIte, hidx0, hs₁0, hs₂0]; norm_num
      refine dist_on_transDisk_le_of_shadow_window P (𝒟.center_mem (d 0))
        (𝒟.chart_cover (d 0)) hx₁ hx₂ (𝒟.outerDisk_subset_rBox (d 0) hd0.1)
        (𝒟.outerDisk_subset_rBox (d 0) hd0.2) hσ₁0 hσ₂0 ?_ ?_ ?_
      · intro m _ _
        simp only [σ₁, Int.cast_add, Int.cast_one, add_sub_cancel_left, Set.mem_Icc, le_rfl,
          and_self]
      · intro m hm1 hm2
        have hm : |m| ≤ (M : ℤ) := abs_le.mpr ⟨hm1, by omega⟩
        have hm' : |m + 1| ≤ (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        have hpm := hidx_props m hm
        have hpm' := hidx_props (m + 1) hm'
        let j := idx m hm
        let j' := idx (m + 1) hm'
        have hstep_j := hstep j hpm.1 hpm.2.1
        have hα_lt : 3 * 𝒟.α / 8 < 1 := by
          have := 𝒟.α_le.trans (min_le_left _ _); linarith [𝒟.α_pos]
        have hj1_le : j + 1 ≤ j' := by
          by_contra hlt
          have hj'_le : j' ≤ j := by omega
          have hmono := hs₁_mono (j' + 1) (j + 1) (by omega) (by omega) (by omega)
          have hlt' : (m : ℝ) + 1 < s₁ (j' + 1) := by exact_mod_cast hpm'.2.2.2
          linarith [hpm.2.2.1, hstep_j.1.2]
        have hdiff_eq : (σ₂ (m + 1) - σ₂ m) - (σ₁ (m + 1) - σ₁ m) =
            ((s₂ j' - s₂ (j + 1)) - (s₁ j' - s₁ (j + 1))) +
            ((s₂ (j + 1) - s₂ j) - (s₁ (j + 1) - s₁ j)) := by
          dsimp only [σ₁, σ₂]
          simp only [hm', hm, ↓reduceDIte]
          push_cast; ring
        have htot_blk : s₁ j' - s₁ (j + 1) ≤ 1 := by
          have hm1_eq : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          linarith [hpm.2.2.2, hpm'.2.2.1, hm1_eq]
        let r : ℕ := (j' - (j + 1)).toNat
        have hj'_eq : j' = (j + 1) + (r : ℤ) := by dsimp only [r]; omega
        have hblk := abs_block_time_drift_le 𝒟 hx₁ hx₂ (a := j + 1) r
          (fun k hk1 hk2 ↦ hdisk k (abs_le.mpr ⟨by omega, by omega⟩))
          (fun k hk1 hk2 ↦ by
            have hs := hstep k (by omega) (by omega)
            exact ⟨⟨𝒟.τD_pos.le.trans hs.1.1, hs.1.2⟩,
              ⟨𝒟.τD_pos.le.trans hs.2.1, hs.2.2⟩⟩)
          (hj'_eq ▸ htot_blk)
        rw [← hj'_eq] at hblk
        have hdj := hdisk j (abs_le.mpr ⟨by omega, by omega⟩)
        have hdj1 := hdisk (j + 1) (abs_le.mpr ⟨by omega, by omega⟩)
        have hst1 := (abs_retTime_sub_le 𝒟
          ⟨hdj.1, h.mem_of_flow _ hx₁⟩ ⟨hdj.2, h.mem_of_flow _ hx₂⟩
          ⟨𝒟.τD_pos.le.trans hstep_j.1.1, hstep_j.1.2⟩
          ⟨𝒟.τD_pos.le.trans hstep_j.2.1, hstep_j.2.2⟩
          ⟨by rw [← h.1.add_apply, sub_add_cancel]; exact hdj1.1,
            h.mem_of_flow _ (h.mem_of_flow _ hx₁)⟩
          ⟨by rw [← h.1.add_apply, sub_add_cancel]; exact hdj1.2,
            h.mem_of_flow _ (h.mem_of_flow _ hx₂)⟩).2
        rw [hdiff_eq, ← B.δT_eq]
        have htri := abs_add_le ((s₂ j' - s₂ (j + 1)) - (s₁ j' - s₁ (j + 1)))
          ((s₂ (j + 1) - s₂ j) - (s₁ (j + 1) - s₁ j))
        linarith [hblk.trans (min_le_left _ _), hst1.trans (min_le_left _ _), B.δT_pos]
      · intro m hm
        have hpm := hidx_props m hm
        let j := idx m hm
        let u : ℝ := (m : ℝ) - s₁ j
        have hu_Icc : u ∈ Set.Icc (-1 : ℝ) 1 := by
          have hstep_j := hstep j hpm.1 hpm.2.1
          exact ⟨by dsimp only [u]; linarith [hpm.2.2.1],
            by dsimp only [u]; linarith [hpm.2.2.2, hstep_j.1.2,
              three_alpha_div_eight_le_one 𝒟]⟩
        have hσ₂_eq : σ₂ m = u + s₂ j := by
          dsimp only [σ₂, u]; simp only [hm, ↓reduceDIte]; ring
        have hσ₁_eq : σ₁ m = u + s₁ j := by
          dsimp only [σ₁, u]; ring
        rw [hσ₂_eq, hσ₁_eq, h.1.add_apply, h.1.add_apply, ← B.δSep_eq]
        have hdj := hdisk j (abs_le.mpr ⟨hpm.1, by omega⟩)
        have hlip := B.flow_space_lip u hu_Icc (φ (s₂ j) x₂) (h.mem_of_flow (s₂ j) hx₂)
          (φ (s₁ j) x₁) (h.mem_of_flow (s₁ j) hx₁)
        have hd_j := dist_le_ρBrInner_half 𝒟 hdj.1 hdj.2
        have hL := (Lsp_mul_ρBrInner_half_le B).1.trans (min_le_right _ _)
        calc dist (φ u (φ (s₂ j) x₂)) (φ u (φ (s₁ j) x₁))
            ≤ B.Lsp * dist (φ (s₂ j) x₂) (φ (s₁ j) x₁) := hlip
          _ ≤ B.Lsp * (B.ρBrInner / 2) := mul_le_mul_of_nonneg_left hd_j B.Lsp_pos.le
          _ ≤ B.ρBr / 8 := hL
          _ ≤ B.δSep := by linarith [B.δSep_pos]
  calc dist x₂ x₁
      ≤ (4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)) * P.θ ^ M := hwin_M
    _ ≤ (4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)) *
          ((bowenSepRatio 𝒟) ^ N / P.θ ^ 2) := mul_le_mul_of_nonneg_left hθ_pow hK_nn
    _ = bowenSepConst P * (bowenSepRatio 𝒟) ^ N := by rw [bowenSepConst_eq]; ring

end ReturnSeparation

/-! ### 2. Bi-Infinite Return Iteration and Cumulative Return Times -/

section ReturnIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Bi-infinite iterate of the first-return bijection on a `BowenMarkovPartition`. -/
@[expose] public noncomputable def BowenMarkovPartition.retIter
    (ℳ : BowenMarkovPartition 𝒟) : ℤ → M → M
  | Int.ofNat n, x => ℳ.retMap^[n] x
  | Int.negSucc m, x => ℳ.retMapBack^[m + 1] x

@[simp] public lemma BowenMarkovPartition.retIter_zero
    (ℳ : BowenMarkovPartition 𝒟) (x : M) : ℳ.retIter 0 x = x := rfl

@[simp] public lemma BowenMarkovPartition.retIter_ofNat
    (ℳ : BowenMarkovPartition 𝒟) (n : ℕ) (x : M) :
    ℳ.retIter (n : ℤ) x = ℳ.retMap^[n] x := rfl

@[simp] public lemma BowenMarkovPartition.retIter_negSucc
    (ℳ : BowenMarkovPartition 𝒟) (m : ℕ) (x : M) :
    ℳ.retIter (Int.negSucc m) x = ℳ.retMapBack^[m + 1] x := rfl

private lemma retMap_iter_mem_secSet (ℳ : BowenMarkovPartition 𝒟) {x : M}
    (hx : x ∈ ℳ.secSet) (n : ℕ) : ℳ.retMap^[n] x ∈ ℳ.secSet := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact (ℳ.retTime_spec ih).2.1

private lemma retMapBack_iter_mem_secSet (ℳ : BowenMarkovPartition 𝒟) {x : M}
    (hx : x ∈ ℳ.secSet) (n : ℕ) : ℳ.retMapBack^[n] x ∈ ℳ.secSet := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact (ℳ.retTimeBack_spec ih).2.1

public lemma BowenMarkovPartition.retIter_mem_secSet (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) (j : ℤ) : ℳ.retIter j x ∈ ℳ.secSet := by
  cases j with
  | ofNat n => exact retMap_iter_mem_secSet ℳ hx n
  | negSucc m => exact retMapBack_iter_mem_secSet ℳ hx (m + 1)

public lemma BowenMarkovPartition.retIter_succ (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) (j : ℤ) :
    ℳ.retIter (j + 1) x = ℳ.retMap (ℳ.retIter j x) := by
  cases j with
  | ofNat n =>
    change ℳ.retMap^[n + 1] x = ℳ.retMap (ℳ.retMap^[n] x)
    exact Function.iterate_succ_apply' ℳ.retMap n x
  | negSucc m =>
    cases m with
    | zero =>
      change x = ℳ.retMap (ℳ.retMapBack x)
      exact (ℳ.retMap_retMapBack hx).symm
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      change ℳ.retMapBack^[m + 1] x = ℳ.retMap (ℳ.retMapBack^[m + 2] x)
      rw [Function.iterate_succ_apply' ℳ.retMapBack (m + 1) x]
      exact (ℳ.retMap_retMapBack (retMapBack_iter_mem_secSet ℳ hx (m + 1))).symm

public lemma BowenMarkovPartition.retIter_pred (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) (j : ℤ) :
    ℳ.retIter (j - 1) x = ℳ.retMapBack (ℳ.retIter j x) := by
  have h1 := ℳ.retIter_succ hx (j - 1)
  rw [sub_add_cancel] at h1
  rw [h1, ℳ.retMapBack_retMap (ℳ.retIter_mem_secSet hx (j - 1))]

public lemma BowenMarkovPartition.retIter_add (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) (j k : ℤ) :
    ℳ.retIter (j + k) x = ℳ.retIter j (ℳ.retIter k x) := by
  refine Int.induction_on j ?_ ?_ ?_
  · simp
  · intro n ih
    rw [show (n : ℤ) + 1 + k = ((n : ℤ) + k) + 1 by ring,
      ℳ.retIter_succ hx, ih, ℳ.retIter_succ (ℳ.retIter_mem_secSet hx k)]
  · intro n ih
    rw [show (-(n : ℤ) - 1) + k = (-(n : ℤ) + k) - 1 by ring,
      ℳ.retIter_pred hx, ih, ℳ.retIter_pred (ℳ.retIter_mem_secSet hx k)]

/-- Bi-infinite cumulative return time along the return orbit of `x` in `ℳ.secSet`. -/
@[expose] public noncomputable def BowenMarkovPartition.retOrbTime
    (ℳ : BowenMarkovPartition 𝒟) (x : M) : ℤ → ℝ
  | Int.ofNat n => ∑ k ∈ Finset.range n, ℳ.retTime (ℳ.retIter (k : ℤ) x)
  | Int.negSucc m =>
      -(∑ k ∈ Finset.range (m + 1), ℳ.retTime (ℳ.retIter (-((k + 1 : ℕ) : ℤ)) x))

@[simp] public lemma BowenMarkovPartition.retOrbTime_zero
    (ℳ : BowenMarkovPartition 𝒟) (x : M) : ℳ.retOrbTime x 0 = 0 := by
  change ∑ k ∈ Finset.range 0, _ = 0; simp

public lemma BowenMarkovPartition.retOrbTime_succ
    (ℳ : BowenMarkovPartition 𝒟) (x : M) (j : ℤ) :
    ℳ.retOrbTime x (j + 1) = ℳ.retOrbTime x j + ℳ.retTime (ℳ.retIter j x) := by
  cases j with
  | ofNat n =>
    change ∑ k ∈ Finset.range (n + 1), _ =
      (∑ k ∈ Finset.range n, _) + ℳ.retTime (ℳ.retIter (n : ℤ) x)
    exact Finset.sum_range_succ _ n
  | negSucc m =>
    cases m with
    | zero =>
      change ℳ.retOrbTime x 0 =
        -(∑ k ∈ Finset.range 1, ℳ.retTime (ℳ.retIter (-((k + 1 : ℕ) : ℤ)) x)) +
          ℳ.retTime (ℳ.retIter (-1 : ℤ) x)
      simp
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      change -(∑ k ∈ Finset.range (m + 1), _) =
        -(∑ k ∈ Finset.range (m + 2), _) + ℳ.retTime (ℳ.retIter (Int.negSucc (m + 1)) x)
      rw [Finset.sum_range_succ _ (m + 1),
        show (-((m + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (m + 1) by omega]
      ring

public lemma BowenMarkovPartition.retOrbTime_pred
    (ℳ : BowenMarkovPartition 𝒟) (x : M) (j : ℤ) :
    ℳ.retOrbTime x (j - 1) = ℳ.retOrbTime x j - ℳ.retTime (ℳ.retIter (j - 1) x) := by
  have h1 := ℳ.retOrbTime_succ x (j - 1); rw [sub_add_cancel] at h1; linarith

public lemma BowenMarkovPartition.flow_retOrbTime (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) (j : ℤ) :
    φ (ℳ.retOrbTime x j) x = ℳ.retIter j x := by
  refine Int.induction_on j ?_ ?_ ?_
  · simp [h.1.zero_apply]
  · intro n ih
    rw [ℳ.retOrbTime_succ, add_comm, h.1.add_apply, ih, ℳ.retIter_succ hx,
      BowenMarkovPartition.retMap_eq, firstRetMap_eq, ← BowenMarkovPartition.retTime_eq]
  · intro n ih
    rw [ℳ.retOrbTime_pred]
    have hprev :
        φ (ℳ.retTime (ℳ.retIter (-(n : ℤ) - 1) x)) (ℳ.retIter (-(n : ℤ) - 1) x) =
          ℳ.retIter (-(n : ℤ)) x := by
      rw [BowenMarkovPartition.retTime_eq, ← firstRetMap_eq,
        ← BowenMarkovPartition.retMap_eq, ← ℳ.retIter_succ hx, sub_add_cancel]
    have h1 := congrArg
      (φ (-ℳ.retTime (ℳ.retIter (-(n : ℤ) - 1) x))) (ih.trans hprev.symm)
    rw [← h.1.add_apply, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at h1
    simpa only [sub_eq_add_neg, add_comm] using h1

public lemma BowenMarkovPartition.retOrbTime_add (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) (j k : ℤ) :
    ℳ.retOrbTime x (j + k) = ℳ.retOrbTime x k + ℳ.retOrbTime (ℳ.retIter k x) j := by
  refine Int.induction_on j ?_ ?_ ?_
  · simp
  · intro n ih
    rw [show (n : ℤ) + 1 + k = ((n : ℤ) + k) + 1 by ring,
      ℳ.retOrbTime_succ, ih, ℳ.retOrbTime_succ, ℳ.retIter_add hx]
    ring
  · intro n ih
    rw [show (-(n : ℤ) - 1) + k = (-(n : ℤ) + k) - 1 by ring,
      ℳ.retOrbTime_pred, ih, ℳ.retOrbTime_pred,
      show (-(n : ℤ) + k) - 1 = (-(n : ℤ) - 1) + k by ring, ℳ.retIter_add hx]
    ring

public lemma BowenMarkovPartition.retOrbTime_step_mem (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) (j : ℤ) :
    ℳ.retOrbTime x (j + 1) - ℳ.retOrbTime x j ∈ Set.Ioo 𝒟.τD (3 * 𝒟.α / 8) := by
  rw [ℳ.retOrbTime_succ, add_sub_cancel_left]
  exact (ℳ.retTime_spec (ℳ.retIter_mem_secSet hx j)).1

public lemma BowenMarkovPartition.retOrbTime_strictMono (ℳ : BowenMarkovPartition 𝒟)
    {x : M} (hx : x ∈ ℳ.secSet) : StrictMono (ℳ.retOrbTime x) := by
  refine strictMono_int_of_lt_succ fun j ↦ ?_
  have hs := (ℳ.retOrbTime_step_mem hx j).1
  linarith [𝒟.τD_pos]

end ReturnIteration

/-! ### 3. Symbolic Projection, Hölder Roof Function, and Suspension Semiconjugacy -/

section SymbolicMapAndRoof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Two-sided open symbolic cylinder of radius `N` around `w` in `ℳ.secSet`. -/
@[expose] public def BowenMarkovPartition.openCyl
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (N : ℕ) : Set M :=
  {x : M | x ∈ ℳ.secSet ∧
    ∀ j : ℤ, |j| ≤ (N : ℤ) → ℳ.retIter j x ∈ ℳ.openRect (w.1 j)}

@[simp] public lemma BowenMarkovPartition.mem_openCyl_iff
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (N : ℕ) (x : M) :
    x ∈ ℳ.openCyl w N ↔
      x ∈ ℳ.secSet ∧
        ∀ j : ℤ, |j| ≤ (N : ℤ) → ℳ.retIter j x ∈ ℳ.openRect (w.1 j) := Iff.rfl

public lemma BowenMarkovPartition.openCyl_anti (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) :
    ℳ.openCyl w N₂ ⊆ ℳ.openCyl w N₁ := fun _ hx ↦
  ⟨hx.1, fun j hj ↦ hx.2 j (hj.trans (Nat.cast_le.mpr hle))⟩

public lemma BowenMarkovPartition.openCyl_subset_closedRect (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (N : ℕ) :
    ℳ.openCyl w N ⊆ ℳ.closedRect (w.1 0) := fun x hx ↦ by
  rw [ℳ.closedRect_eq]
  exact subset_closure (by simpa only [BowenMarkovPartition.retIter_zero] using hx.2 0 (by simp))

public lemma BowenMarkovPartition.openCyl_nonempty (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (N : ℕ) : (ℳ.openCyl w N).Nonempty := by
  let c : Fin (2 * N + 1) → Fin ℳ.count := fun i ↦ w.1 (-(N : ℤ) + (i.1 : ℤ))
  have hc : ∀ i : Fin (2 * N), ℳ.trans (c i.castSucc) (c i.succ) := fun i ↦ by
    dsimp only [c]
    have hstep := twoSidedMarkovSpace_step w (-(N : ℤ) + (i.1 : ℤ))
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc] using hstep
  obtain ⟨W, _, ⟨y, hyW, hy0⟩, hcyl⟩ := ℳ.exists_open_finite_word_cylinder c hc
  have hyS : y ∈ ℳ.secSet := ℳ.openRect_subset_secSet _ hy0
  refine ⟨ℳ.retIter (N : ℤ) y, ℳ.retIter_mem_secSet hyS (N : ℤ), fun j hj ↦ ?_⟩
  have hab := abs_le.mp hj
  let k : ℕ := (j + (N : ℤ)).toNat
  have hk_lt : k < 2 * N + 1 := by dsimp only [k]; omega
  have hk_eq : (k : ℤ) = j + (N : ℤ) := by dsimp only [k]; omega
  have h1 := hcyl y ⟨hyW, hy0⟩ ⟨k, hk_lt⟩
  have hidx : -(N : ℤ) + (k : ℤ) = j := by linarith
  rw [← ℳ.retIter_add hyS j (N : ℤ), ← hk_eq, BowenMarkovPartition.retIter_ofNat]
  simpa only [c, hidx] using h1

public lemma BowenMarkovPartition.retIter_mem_openCyl (ℳ : BowenMarkovPartition 𝒟)
    {w : TwoSidedMarkovSpace ℳ.trans} {N : ℕ} {k : ℤ} {x : M}
    (hx : x ∈ ℳ.openCyl w (N + k.natAbs)) :
    ℳ.retIter k x ∈ ℳ.openCyl ((twoSidedMarkovShift ℳ.trans ^ k) w) N := by
  refine ⟨ℳ.retIter_mem_secSet hx.1 k, fun j hj ↦ ?_⟩
  rw [← ℳ.retIter_add hx.1 j k, twoSidedMarkovShift_zpow_coe_apply]
  have hab : |j + k| ≤ ((N + k.natAbs : ℕ) : ℤ) := by
    have h1 := abs_add_le j k
    have hk : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    push_cast; linarith
  exact hx.2 (j + k) hab

public lemma BowenMarkovPartition.dist_le_of_mem_openCyl (ℳ : BowenMarkovPartition 𝒟)
    {N : ℕ} {w₁ w₂ : TwoSidedMarkovSpace ℳ.trans} {x₁ x₂ : M}
    (hagree : TwoSidedAgreesUpTo N w₁ w₂)
    (hx₁ : x₁ ∈ ℳ.openCyl w₁ N) (hx₂ : x₂ ∈ ℳ.openCyl w₂ N) :
    dist x₂ x₁ ≤ bowenSepConst P * (bowenSepRatio 𝒟) ^ N := by
  have hx₁Λ : x₁ ∈ Λ := (ℳ.secSet_subset_outerUnion hx₁.1).2
  have hx₂Λ : x₂ ∈ Λ := (ℳ.secSet_subset_outerUnion hx₂.1).2
  refine dist_le_of_same_disks_window 𝒟 hx₁Λ hx₂Λ
    (ℳ.retOrbTime_zero x₁) (ℳ.retOrbTime_zero x₂)
    (d := fun j ↦ ℳ.diskOf (w₁.1 j)) ?_ ?_
  · intro j hj
    rw [ℳ.flow_retOrbTime hx₁.1 j, ℳ.flow_retOrbTime hx₂.1 j]
    refine ⟨(ℳ.openRect_subset_outerDisk _ (hx₁.2 j hj)).1, ?_⟩
    rw [hagree j hj]
    exact (ℳ.openRect_subset_outerDisk _ (hx₂.2 j hj)).1
  · intro j _ _
    have h1 := ℳ.retOrbTime_step_mem hx₁.1 j
    have h2 := ℳ.retOrbTime_step_mem hx₂.1 j
    exact ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩

public lemma BowenMarkovPartition.dist_le_of_mem_closure_openCyl (ℳ : BowenMarkovPartition 𝒟)
    {N : ℕ} {w₁ w₂ : TwoSidedMarkovSpace ℳ.trans} {x₁ x₂ : M}
    (hagree : TwoSidedAgreesUpTo N w₁ w₂)
    (hx₁ : x₁ ∈ closure (ℳ.openCyl w₁ N))
    (hx₂ : x₂ ∈ closure (ℳ.openCyl w₂ N)) :
    dist x₂ x₁ ≤ bowenSepConst P * (bowenSepRatio 𝒟) ^ N := by
  let S : Set (M × M) := ℳ.openCyl w₂ N ×ˢ ℳ.openCyl w₁ N
  have hmem : (x₂, x₁) ∈ closure S := by
    rw [closure_prod_eq]; exact ⟨hx₂, hx₁⟩
  have hcl : IsClosed {p : M × M | dist p.1 p.2 ≤ bowenSepConst P * (bowenSepRatio 𝒟) ^ N} :=
    isClosed_le continuous_dist continuous_const
  have hsub : S ⊆ {p : M × M | dist p.1 p.2 ≤ bowenSepConst P * (bowenSepRatio 𝒟) ^ N} := by
    rintro ⟨y₂, y₁⟩ ⟨hy₂, hy₁⟩
    exact ℳ.dist_le_of_mem_openCyl hagree hy₁ hy₂
  exact closure_minimal hsub hcl hmem

private lemma iInter_closure_openCyl_nonempty (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) :
    (⋂ N : ℕ, closure (ℳ.openCyl w N)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N ↦ closure (ℳ.openCyl w N))
    (fun N ↦ closure_mono (ℳ.openCyl_anti w (Nat.le_succ N)))
    (fun N ↦ (ℳ.openCyl_nonempty w N).mono subset_closure)
    ((ℳ.isCompact_closedRect (w.1 0)).of_isClosed_subset isClosed_closure
      (closure_minimal (ℳ.openCyl_subset_closedRect w 0)
        (ℳ.isCompact_closedRect (w.1 0)).isClosed))
    (fun _ ↦ isClosed_closure)

/-- Canonical symbolic base projection `π : TwoSidedMarkovSpace ℳ.trans → ℳ.secSet`. -/
public noncomputable def BowenMarkovPartition.symProj
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) : M :=
  Classical.choose (iInter_closure_openCyl_nonempty ℳ w)

public lemma BowenMarkovPartition.symProj_mem_closure_openCyl
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (N : ℕ) :
    ℳ.symProj w ∈ closure (ℳ.openCyl w N) :=
  Set.mem_iInter.mp (Classical.choose_spec (iInter_closure_openCyl_nonempty ℳ w)) N

public lemma BowenMarkovPartition.symProj_mem_closedRect
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) :
    ℳ.symProj w ∈ ℳ.closedRect (w.1 0) :=
  closure_minimal (ℳ.openCyl_subset_closedRect w 0)
    (ℳ.isCompact_closedRect (w.1 0)).isClosed (ℳ.symProj_mem_closure_openCyl w 0)

public lemma BowenMarkovPartition.symProj_mem_secSet
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) :
    ℳ.symProj w ∈ ℳ.secSet := by
  rw [ℳ.secSet_eq]
  exact Set.mem_iUnion.mpr ⟨w.1 0, ℳ.symProj_mem_closedRect w⟩

public lemma BowenMarkovPartition.symProj_mem_Lambda
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) :
    ℳ.symProj w ∈ Λ :=
  (ℳ.closedRect_subset_outerDisk _ (ℳ.symProj_mem_closedRect w)).2

public lemma BowenMarkovPartition.dist_symProj_le (ℳ : BowenMarkovPartition 𝒟)
    (n : ℕ) (w₁ w₂ : TwoSidedMarkovSpace ℳ.trans)
    (hagree : TwoSidedAgreesUpTo n w₁ w₂) :
    dist (ℳ.symProj w₁) (ℳ.symProj w₂) ≤ bowenSepConst P * (bowenSepRatio 𝒟) ^ n := by
  rw [dist_comm]
  exact ℳ.dist_le_of_mem_closure_openCyl hagree
    (ℳ.symProj_mem_closure_openCyl w₁ n) (ℳ.symProj_mem_closure_openCyl w₂ n)

public lemma BowenMarkovPartition.symProj_eq_of_mem_closure_openCyl_all
    (ℳ : BowenMarkovPartition 𝒟) {w : TwoSidedMarkovSpace ℳ.trans} {x : M}
    (hx : ∀ N : ℕ, x ∈ closure (ℳ.openCyl w N)) :
    x = ℳ.symProj w := by
  have hbd : ∀ N : ℕ,
      dist x (ℳ.symProj w) ≤ bowenSepConst P * (bowenSepRatio 𝒟) ^ N := fun N ↦
    ℳ.dist_le_of_mem_closure_openCyl (fun _ _ ↦ rfl)
      (ℳ.symProj_mem_closure_openCyl w N) (hx N)
  have htend : Tendsto (fun N : ℕ ↦ bowenSepConst P * (bowenSepRatio 𝒟) ^ N) atTop
      (𝓝 (bowenSepConst P * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (bowenSepRatio_pos 𝒟).le (bowenSepRatio_lt_one 𝒟))
  rw [mul_zero] at htend
  exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto' htend hbd) dist_nonneg)

private lemma tendsto_const_mul_sepRatio_pow (𝒟 : CrossSectionFamily B) (K : ℝ) :
    Tendsto (fun N : ℕ ↦ K * (bowenSepRatio 𝒟) ^ N) atTop (𝓝 0) := by
  simpa only [mul_zero] using tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (bowenSepRatio_pos 𝒟).le (bowenSepRatio_lt_one 𝒟))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private lemma continuous_of_twoSided_exp_bound
    {Y : Type*} [PseudoMetricSpace Y] {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {T : A → A → Prop} {f : TwoSidedMarkovSpace T → Y} {K ρ : ℝ}
    (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbd : ∀ n : ℕ, ∀ w₁ w₂ : TwoSidedMarkovSpace T, TwoSidedAgreesUpTo n w₁ w₂ →
      dist (f w₁) (f w₂) ≤ K * ρ ^ n) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ K * ρ ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  have hNε : K * ρ ^ N < ε := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK (pow_nonneg hρ0 N))] at this
  let U : Set (TwoSidedMarkovSpace T) :=
    ⋂ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (fun w : TwoSidedMarkovSpace T ↦ w.1 j) ⁻¹' {w₀.1 j}
  have hUo : IsOpen U := isOpen_biInter_finset fun j _ ↦
    (isOpen_discrete {w₀.1 j}).preimage ((continuous_apply j).comp continuous_subtype_val)
  have hw₀U : w₀ ∈ U := Set.mem_iInter₂.mpr fun _ _ ↦ rfl
  refine Filter.mem_of_superset (hUo.mem_nhds hw₀U) fun w hw ↦ ?_
  have hagree : TwoSidedAgreesUpTo N w w₀ := fun j hj ↦
    Set.mem_iInter₂.mp hw j (Finset.mem_Icc.mpr (abs_le.mp hj))
  exact (hbd N w w₀ hagree).trans_lt hNε

public lemma BowenMarkovPartition.tendsto_symProj_of_openCyl
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans)
    {x : ℕ → M} (hx : ∀ n : ℕ, x n ∈ ℳ.openCyl w n) :
    Tendsto x atTop (𝓝 (ℳ.symProj w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_const_mul_sepRatio_pow 𝒟 (bowenSepConst P))) ε hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hd := ℳ.dist_le_of_mem_closure_openCyl (N := n) (fun _ _ ↦ rfl)
    (ℳ.symProj_mem_closure_openCyl w n) (subset_closure (hx n))
  have hlt := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (bowenSepConst_pos P).le (pow_nonneg (bowenSepRatio_pos 𝒟).le n))] at hlt
  exact hd.trans_lt hlt

public lemma BowenMarkovPartition.continuous_symProj (ℳ : BowenMarkovPartition 𝒟) :
    Continuous ℳ.symProj :=
  continuous_of_twoSided_exp_bound
    (bowenSepConst_pos P).le (bowenSepRatio_pos 𝒟).le (bowenSepRatio_lt_one 𝒟)
    ℳ.dist_symProj_le

private noncomputable def cylRep (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (n : ℕ) : M :=
  Classical.choose (ℳ.openCyl_nonempty w n)

private lemma cylRep_mem (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (n : ℕ) :
    cylRep ℳ w n ∈ ℳ.openCyl w n :=
  Classical.choose_spec (ℳ.openCyl_nonempty w n)

private lemma abs_retTime_sub_openCyl (ℳ : BowenMarkovPartition 𝒟)
    {n : ℕ} {w₁ w₂ : TwoSidedMarkovSpace ℳ.trans} {x₁ x₂ : M}
    (hagree : TwoSidedAgreesUpTo (n + 1) w₁ w₂)
    (hx₁ : x₁ ∈ ℳ.openCyl w₁ (n + 1)) (hx₂ : x₂ ∈ ℳ.openCyl w₂ (n + 1)) :
    |ℳ.retTime x₂ - ℳ.retTime x₁| ≤
      (2 * P.BCh / 𝒜.cDist) * B.Lsp * (bowenSepConst P * (bowenSepRatio 𝒟) ^ (n + 1)) := by
  have h0le : |(0 : ℤ)| ≤ ((n + 1 : ℕ) : ℤ) := by simp; omega
  have h1le : |(1 : ℤ)| ≤ ((n + 1 : ℕ) : ℤ) := by rw [abs_one]; omega
  have hx₁0 := ℳ.openRect_subset_outerDisk _ (by simpa using hx₁.2 0 h0le)
  have hx₂0 := ℳ.openRect_subset_outerDisk _ (by simpa using hx₂.2 0 h0le)
  rw [← hagree 0 h0le] at hx₂0
  have hx₁1 := ℳ.openRect_subset_outerDisk _ (by
    have h1 := hx₁.2 1 h1le
    simpa [BowenMarkovPartition.retIter_ofNat] using h1)
  have hx₂1 := ℳ.openRect_subset_outerDisk _ (by
    have h1 := hx₂.2 1 h1le
    simpa [BowenMarkovPartition.retIter_ofNat] using h1)
  rw [← hagree 1 h1le] at hx₂1
  have hsp₁ := (ℳ.retTime_spec hx₁.1).1
  have hsp₂ := (ℳ.retTime_spec hx₂.1).1
  have hφ₁ : φ (ℳ.retTime x₁) x₁ ∈ 𝒟.outerDisk (ℳ.diskOf (w₁.1 1)) ∩ Λ := by
    rwa [BowenMarkovPartition.retTime_eq, ← firstRetMap_eq, ← BowenMarkovPartition.retMap_eq]
  have hφ₂ : φ (ℳ.retTime x₂) x₂ ∈ 𝒟.outerDisk (ℳ.diskOf (w₁.1 1)) ∩ Λ := by
    rwa [BowenMarkovPartition.retTime_eq, ← firstRetMap_eq, ← BowenMarkovPartition.retMap_eq]
  have hlip := (abs_retTime_sub_le 𝒟 hx₁0 hx₂0
    ⟨𝒟.τD_pos.le.trans hsp₁.1.le, hsp₁.2.le⟩
    ⟨𝒟.τD_pos.le.trans hsp₂.1.le, hsp₂.2.le⟩ hφ₁ hφ₂).1
  have hd := ℳ.dist_le_of_mem_openCyl hagree hx₁ hx₂
  exact hlip.trans
    (mul_le_mul_of_nonneg_left hd (by positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos]))

private lemma symRoof_exists (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) :
    ∃ t : ℝ, Tendsto (fun n ↦ ℳ.retTime (cylRep ℳ w (n + 1))) atTop (𝓝 t) := by
  refine CompleteSpace.complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  let K := (2 * P.BCh / 𝒜.cDist) * B.Lsp * bowenSepConst P
  have hK_pos : 0 < K := by
    dsimp only [K]; positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos, bowenSepConst_pos P]
  have htend : Tendsto (fun n : ℕ ↦ K * (bowenSepRatio 𝒟) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_const_mul_sepRatio_pow 𝒟 K).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  have hm_lt : K * (bowenSepRatio 𝒟) ^ (min m n + 1) < ε := by
    have := hN₀ (min m n) (le_min hm hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hK_pos.le (pow_nonneg (bowenSepRatio_pos 𝒟).le _))] at this
  have hxm : cylRep ℳ w (m + 1) ∈ ℳ.openCyl w (min m n + 1) :=
    ℳ.openCyl_anti w (Nat.add_le_add_right (min_le_left m n) 1) (cylRep_mem ℳ w (m + 1))
  have hxn : cylRep ℳ w (n + 1) ∈ ℳ.openCyl w (min m n + 1) :=
    ℳ.openCyl_anti w (Nat.add_le_add_right (min_le_right m n) 1) (cylRep_mem ℳ w (n + 1))
  have hbd := abs_retTime_sub_openCyl ℳ (fun _ _ ↦ rfl) hxn hxm
  rw [Real.dist_eq]
  calc |ℳ.retTime (cylRep ℳ w (m + 1)) - ℳ.retTime (cylRep ℳ w (n + 1))|
      ≤ K * (bowenSepRatio 𝒟) ^ (min m n + 1) := by dsimp only [K]; linarith
    _ < ε := hm_lt

/-- Symbolic roof function `roof : TwoSidedMarkovSpace ℳ.trans → ℝ`. -/
public noncomputable def BowenMarkovPartition.symRoof
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) : ℝ :=
  Classical.choose (symRoof_exists ℳ w)

public lemma BowenMarkovPartition.tendsto_symRoof_of_openCyl
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans)
    {x : ℕ → M} (hx : ∀ n : ℕ, x n ∈ ℳ.openCyl w (n + 1)) :
    Tendsto (fun n ↦ ℳ.retTime (x n)) atTop (𝓝 (ℳ.symRoof w)) := by
  have hrep : Tendsto (fun n ↦ ℳ.retTime (cylRep ℳ w (n + 1))) atTop (𝓝 (ℳ.symRoof w)) :=
    Classical.choose_spec (symRoof_exists ℳ w)
  let K := (2 * P.BCh / 𝒜.cDist) * B.Lsp * bowenSepConst P
  have hdiff : Tendsto (fun n ↦ ℳ.retTime (x n) - ℳ.retTime (cylRep ℳ w (n + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ K * (bowenSepRatio 𝒟) ^ (n + 1)) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      have hbd := abs_retTime_sub_openCyl ℳ (fun _ _ ↦ rfl) (cylRep_mem ℳ w (n + 1)) (hx n)
      dsimp only [K]; linarith
    · exact (tendsto_const_mul_sepRatio_pow 𝒟 K).comp (tendsto_add_atTop_nat 1)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hrep

public lemma BowenMarkovPartition.symRoof_bounds (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) :
    𝒟.τD ≤ ℳ.symRoof w ∧ ℳ.symRoof w ≤ 3 * 𝒟.α / 8 := by
  have ht : Tendsto (fun n ↦ ℳ.retTime (cylRep ℳ w (n + 1))) atTop (𝓝 (ℳ.symRoof w)) :=
    Classical.choose_spec (symRoof_exists ℳ w)
  exact ⟨ge_of_tendsto' ht fun n ↦ (ℳ.retTime_spec (cylRep_mem ℳ w (n + 1)).1).1.1.le,
    le_of_tendsto' ht fun n ↦ (ℳ.retTime_spec (cylRep_mem ℳ w (n + 1)).1).1.2.le⟩

public lemma BowenMarkovPartition.flow_symRoof_symProj (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) :
    φ (ℳ.symRoof w) (ℳ.symProj w) = ℳ.symProj (twoSidedMarkovShift ℳ.trans w) := by
  have hx : Tendsto (fun n ↦ cylRep ℳ w (n + 1)) atTop (𝓝 (ℳ.symProj w)) :=
    ℳ.tendsto_symProj_of_openCyl w fun n ↦
      ℳ.openCyl_anti w (Nat.le_succ n) (cylRep_mem ℳ w (n + 1))
  have ht : Tendsto (fun n ↦ ℳ.retTime (cylRep ℳ w (n + 1))) atTop (𝓝 (ℳ.symRoof w)) :=
    Classical.choose_spec (symRoof_exists ℳ w)
  have h1 : Tendsto (fun n ↦ φ (ℳ.retTime (cylRep ℳ w (n + 1))) (cylRep ℳ w (n + 1)))
      atTop (𝓝 (φ (ℳ.symRoof w) (ℳ.symProj w))) :=
    (h.1.contMDiff.continuous.tendsto _).comp (ht.prodMk_nhds hx)
  have h2 : Tendsto (fun n ↦ ℳ.retMap (cylRep ℳ w (n + 1))) atTop
      (𝓝 (ℳ.symProj (twoSidedMarkovShift ℳ.trans w))) :=
    ℳ.tendsto_symProj_of_openCyl (twoSidedMarkovShift ℳ.trans w) fun n ↦ by
      have hm := ℳ.retIter_mem_openCyl (k := 1) (N := n) (cylRep_mem ℳ w (n + 1))
      rw [zpow_one] at hm
      have h1it : ℳ.retIter 1 (cylRep ℳ w (n + 1)) = ℳ.retMap (cylRep ℳ w (n + 1)) := rfl
      rwa [h1it] at hm
  have heq : (fun n ↦ φ (ℳ.retTime (cylRep ℳ w (n + 1))) (cylRep ℳ w (n + 1))) =
      fun n ↦ ℳ.retMap (cylRep ℳ w (n + 1)) := by
    funext n
    rw [BowenMarkovPartition.retMap_eq, firstRetMap_eq, ← BowenMarkovPartition.retTime_eq]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma abs_symRoof_sub_le (ℳ : BowenMarkovPartition 𝒟) (n : ℕ)
    (w₁ w₂ : TwoSidedMarkovSpace ℳ.trans) (hagree : TwoSidedAgreesUpTo n w₁ w₂) :
    |ℳ.symRoof w₁ - ℳ.symRoof w₂| ≤
      max ((2 * P.BCh / 𝒜.cDist) * B.Lsp * bowenSepConst P) (3 * 𝒟.α / 8) *
        (bowenSepRatio 𝒟) ^ n := by
  let Lr : ℝ := (2 * P.BCh / 𝒜.cDist) * B.Lsp * bowenSepConst P
  let Cr : ℝ := max Lr (3 * 𝒟.α / 8)
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    have hb₁ := ℳ.symRoof_bounds w₁
    have hb₂ := ℳ.symRoof_bounds w₂
    have h1 : |ℳ.symRoof w₁ - ℳ.symRoof w₂| ≤ 3 * 𝒟.α / 8 :=
      abs_le.mpr ⟨by linarith [𝒟.τD_pos], by linarith [𝒟.τD_pos]⟩
    exact h1.trans (le_max_right _ _)
  | succ n =>
    have h0 : w₁.1 0 = w₂.1 0 := hagree 0 (by simp; omega)
    have h1 : w₁.1 1 = w₂.1 1 := hagree 1 (by rw [abs_one]; omega)
    have hp₁ := ℳ.closedRect_subset_outerDisk _ (ℳ.symProj_mem_closedRect w₁)
    have hp₂ := ℳ.closedRect_subset_outerDisk _ (ℳ.symProj_mem_closedRect w₂)
    rw [← h0] at hp₂
    have hq₁ := ℳ.closedRect_subset_outerDisk _
      (ℳ.symProj_mem_closedRect (twoSidedMarkovShift ℳ.trans w₁))
    have hq₂ := ℳ.closedRect_subset_outerDisk _
      (ℳ.symProj_mem_closedRect (twoSidedMarkovShift ℳ.trans w₂))
    simp only [twoSidedMarkovShift_coe_apply, zero_add] at hq₁ hq₂
    rw [← h1] at hq₂
    rw [← ℳ.flow_symRoof_symProj w₁] at hq₁
    rw [← ℳ.flow_symRoof_symProj w₂] at hq₂
    have hb₁ := ℳ.symRoof_bounds w₁
    have hb₂ := ℳ.symRoof_bounds w₂
    have hlip := (abs_retTime_sub_le 𝒟 hp₂ hp₁
      ⟨𝒟.τD_pos.le.trans hb₂.1, hb₂.2⟩
      ⟨𝒟.τD_pos.le.trans hb₁.1, hb₁.2⟩ hq₂ hq₁).1
    have hd := ℳ.dist_symProj_le (n + 1) w₁ w₂ hagree
    calc |ℳ.symRoof w₁ - ℳ.symRoof w₂|
        ≤ (2 * P.BCh / 𝒜.cDist) * B.Lsp * dist (ℳ.symProj w₁) (ℳ.symProj w₂) := hlip
      _ ≤ (2 * P.BCh / 𝒜.cDist) * B.Lsp * (bowenSepConst P * (bowenSepRatio 𝒟) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hd (by positivity [P.BCh_pos, 𝒜.cDist_pos, B.Lsp_pos])
      _ = Lr * (bowenSepRatio 𝒟) ^ (n + 1) := by dsimp only [Lr]; ring
      _ ≤ Cr * (bowenSepRatio 𝒟) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (bowenSepRatio_pos 𝒟).le _)

public lemma BowenMarkovPartition.isTwoSidedHolder_symRoof (ℳ : BowenMarkovPartition 𝒟) :
    IsTwoSidedHolder (bowenSepRatio 𝒟) ℳ.symRoof := by
  let Cr : ℝ := max ((2 * P.BCh / 𝒜.cDist) * B.Lsp * bowenSepConst P) (3 * 𝒟.α / 8)
  have hCr_nn : 0 ≤ Cr := le_trans (by positivity [𝒟.α_pos]) (le_max_right _ _)
  refine isTwoSidedHolder_of_bound (bowenSepRatio_pos 𝒟) (M := 3 * 𝒟.α / 8) (C := Cr)
    (fun w ↦ by
      have hb := ℳ.symRoof_bounds w
      rw [abs_of_nonneg (𝒟.τD_pos.le.trans hb.1)]; exact hb.2)
    hCr_nn fun n w₁ w₂ hagree ↦ abs_symRoof_sub_le ℳ n w₁ w₂ hagree

public lemma BowenMarkovPartition.continuous_symRoof (ℳ : BowenMarkovPartition 𝒟) :
    Continuous ℳ.symRoof :=
  continuous_of_twoSided_exp_bound
    (K := max ((2 * P.BCh / 𝒜.cDist) * B.Lsp * bowenSepConst P) (3 * 𝒟.α / 8))
    (le_trans (by positivity [𝒟.α_pos]) (le_max_right _ _))
    (bowenSepRatio_pos 𝒟).le (bowenSepRatio_lt_one 𝒟)
    fun n w₁ w₂ hagree ↦ by
      rw [Real.dist_eq]; exact abs_symRoof_sub_le ℳ n w₁ w₂ hagree

public lemma BowenMarkovPartition.symProj_and_symRoof_eq_of_openCyl_all
    (ℳ : BowenMarkovPartition 𝒟) {w : TwoSidedMarkovSpace ℳ.trans} {x : M}
    (hx : ∀ N : ℕ, x ∈ ℳ.openCyl w N) :
    x = ℳ.symProj w ∧ ℳ.retTime x = ℳ.symRoof w := by
  refine ⟨ℳ.symProj_eq_of_mem_closure_openCyl_all fun N ↦ subset_closure (hx N), ?_⟩
  exact tendsto_nhds_unique tendsto_const_nhds
    (ℳ.tendsto_symRoof_of_openCyl w (x := fun _ ↦ x) fun n ↦ hx (n + 1))

/-- Suspension coding projection `(w, s) ↦ φ s (ℳ.symProj w)`. -/
@[expose] public noncomputable def BowenMarkovPartition.symFlowProj
    (ℳ : BowenMarkovPartition 𝒟) (p : TwoSidedMarkovSpace ℳ.trans × ℝ) : M :=
  φ p.2 (ℳ.symProj p.1)

@[simp] public lemma BowenMarkovPartition.symFlowProj_apply
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (s : ℝ) :
    ℳ.symFlowProj (w, s) = φ s (ℳ.symProj w) := rfl

public lemma BowenMarkovPartition.continuous_symFlowProj (ℳ : BowenMarkovPartition 𝒟) :
    Continuous ℳ.symFlowProj :=
  h.1.contMDiff.continuous.comp (continuous_snd.prodMk (ℳ.continuous_symProj.comp continuous_fst))

public lemma BowenMarkovPartition.symFlowProj_mem_Lambda (ℳ : BowenMarkovPartition 𝒟)
    (p : TwoSidedMarkovSpace ℳ.trans × ℝ) : ℳ.symFlowProj p ∈ Λ :=
  h.mem_of_flow p.2 (ℳ.symProj_mem_Lambda p.1)

public lemma BowenMarkovPartition.flow_birkhoffSum_symProj (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (k : ℕ) :
    φ (birkhoffSum (twoSidedMarkovShift ℳ.trans) ℳ.symRoof k w) (ℳ.symProj w) =
      ℳ.symProj ((⇑(twoSidedMarkovShift ℳ.trans))^[k] w) := by
  induction k with
  | zero => simp [birkhoffSum_zero_apply, h.1.zero_apply]
  | succ k ih =>
    rw [birkhoffSum_succ_apply, add_comm, h.1.add_apply, ih,
      Function.iterate_succ_apply', ℳ.flow_symRoof_symProj]

public lemma BowenMarkovPartition.semiconj_specialSemiflow_symFlowProj
    (ℳ : BowenMarkovPartition 𝒟) {t : ℝ} {p : TwoSidedMarkovSpace ℳ.trans × ℝ} :
    ℳ.symFlowProj (specialSemiflow (twoSidedMarkovShift ℳ.trans) ℳ.symRoof t p) =
      φ t (ℳ.symFlowProj p) := by
  set k := lapCount (twoSidedMarkovShift ℳ.trans) ℳ.symRoof p.1 (p.2 + t)
  rw [specialSemiflow_def, BowenMarkovPartition.symFlowProj_apply,
    ← ℳ.flow_birkhoffSum_symProj p.1 k, ← h.1.add_apply, sub_add_cancel, add_comm p.2 t,
    h.1.add_apply, ← BowenMarkovPartition.symFlowProj_apply]

/-- Bi-infinite cumulative symbolic roof time along `w : TwoSidedMarkovSpace ℳ.trans`. -/
@[expose] public noncomputable def BowenMarkovPartition.symOrbTime
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) : ℤ → ℝ
  | Int.ofNat n =>
      ∑ k ∈ Finset.range n, ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (k : ℤ)) w)
  | Int.negSucc m =>
      -(∑ k ∈ Finset.range (m + 1),
        ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (-((k + 1 : ℕ) : ℤ))) w))

@[simp] public lemma BowenMarkovPartition.symOrbTime_zero
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) :
    ℳ.symOrbTime w 0 = 0 := by
  change ∑ k ∈ Finset.range 0, _ = 0; simp

public lemma BowenMarkovPartition.symOrbTime_succ
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (j : ℤ) :
    ℳ.symOrbTime w (j + 1) =
      ℳ.symOrbTime w j + ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ j) w) := by
  cases j with
  | ofNat n =>
    change ∑ k ∈ Finset.range (n + 1), _ =
      (∑ k ∈ Finset.range n, _) + ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (n : ℤ)) w)
    exact Finset.sum_range_succ _ n
  | negSucc m =>
    cases m with
    | zero =>
      change ℳ.symOrbTime w 0 =
        -(∑ k ∈ Finset.range 1,
            ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (-((k + 1 : ℕ) : ℤ))) w)) +
          ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (-1 : ℤ)) w)
      simp
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      change -(∑ k ∈ Finset.range (m + 1), _) =
        -(∑ k ∈ Finset.range (m + 2), _) +
          ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ Int.negSucc (m + 1)) w)
      rw [Finset.sum_range_succ _ (m + 1),
        show (-((m + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (m + 1) by omega]
      ring

public lemma BowenMarkovPartition.symOrbTime_pred
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (j : ℤ) :
    ℳ.symOrbTime w (j - 1) =
      ℳ.symOrbTime w j - ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (j - 1)) w) := by
  have h1 := ℳ.symOrbTime_succ w (j - 1); rw [sub_add_cancel] at h1; linarith

public lemma BowenMarkovPartition.symOrbTime_add
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (j k : ℤ) :
    ℳ.symOrbTime w (j + k) =
      ℳ.symOrbTime w k + ℳ.symOrbTime ((twoSidedMarkovShift ℳ.trans ^ k) w) j := by
  refine Int.induction_on j ?_ ?_ ?_
  · simp
  · intro n ih
    rw [show (n : ℤ) + 1 + k = ((n : ℤ) + k) + 1 by ring,
      ℳ.symOrbTime_succ, ih, ℳ.symOrbTime_succ, zpow_add, Homeomorph.mul_apply]
    ring
  · intro n ih
    rw [show (-(n : ℤ) - 1) + k = (-(n : ℤ) + k) - 1 by ring,
      ℳ.symOrbTime_pred, ih, ℳ.symOrbTime_pred,
      show (-(n : ℤ) + k) - 1 = (-(n : ℤ) - 1) + k by ring, zpow_add, Homeomorph.mul_apply]
    ring

public lemma BowenMarkovPartition.flow_symOrbTime (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (j : ℤ) :
    φ (ℳ.symOrbTime w j) (ℳ.symProj w) =
      ℳ.symProj ((twoSidedMarkovShift ℳ.trans ^ j) w) := by
  refine Int.induction_on j ?_ ?_ ?_
  · simp [h.1.zero_apply]
  · intro n ih
    rw [ℳ.symOrbTime_succ, add_comm, h.1.add_apply, ih, ℳ.flow_symRoof_symProj,
      add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply]
  · intro n ih
    rw [ℳ.symOrbTime_pred]
    have hprev : φ (ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (-(n : ℤ) - 1)) w))
        (ℳ.symProj ((twoSidedMarkovShift ℳ.trans ^ (-(n : ℤ) - 1)) w)) =
        ℳ.symProj ((twoSidedMarkovShift ℳ.trans ^ (-(n : ℤ))) w) := by
      rw [ℳ.flow_symRoof_symProj]
      congr 1
      have : twoSidedMarkovShift ℳ.trans ((twoSidedMarkovShift ℳ.trans ^ (-(n : ℤ) - 1)) w) =
          (twoSidedMarkovShift ℳ.trans ^ (1 + (-(n : ℤ) - 1))) w := by
        rw [zpow_add, zpow_one, Homeomorph.mul_apply]
      rw [this, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
    have h1 := congrArg
      (φ (-ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ (-(n : ℤ) - 1)) w)))
      (ih.trans hprev.symm)
    rw [← h.1.add_apply, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at h1
    simpa only [sub_eq_add_neg, add_comm] using h1

public lemma BowenMarkovPartition.symOrbTime_step_bounds (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) (j : ℤ) :
    𝒟.τD ≤ ℳ.symOrbTime w (j + 1) - ℳ.symOrbTime w j ∧
    ℳ.symOrbTime w (j + 1) - ℳ.symOrbTime w j ≤ 3 * 𝒟.α / 8 := by
  rw [ℳ.symOrbTime_succ, add_sub_cancel_left]
  exact ℳ.symRoof_bounds _

public lemma BowenMarkovPartition.symOrbTime_strictMono (ℳ : BowenMarkovPartition 𝒟)
    (w : TwoSidedMarkovSpace ℳ.trans) : StrictMono (ℳ.symOrbTime w) := by
  refine strictMono_int_of_lt_succ fun j ↦ ?_
  have hs := (ℳ.symOrbTime_step_bounds w j).1
  linarith [𝒟.τD_pos]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private lemma tendsto_range_sum {f : ℕ → ℕ → ℝ} {a : ℕ → ℝ} (m : ℕ)
    (hf : ∀ j < m, Tendsto (fun n ↦ f j n) atTop (𝓝 (a j))) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range m, f j n) atTop
      (𝓝 (∑ j ∈ Finset.range m, a j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf m (Nat.lt_succ_self m))

public lemma BowenMarkovPartition.tendsto_symOrbTime_of_openCyl
    (ℳ : BowenMarkovPartition 𝒟) (w : TwoSidedMarkovSpace ℳ.trans) (k : ℤ)
    {x : ℕ → M} (hx : ∀ n : ℕ, x n ∈ ℳ.openCyl w (n + k.natAbs + 1)) :
    Tendsto (fun n ↦ ℳ.retOrbTime (x n) k) atTop (𝓝 (ℳ.symOrbTime w k)) := by
  have hstep : ∀ j : ℤ, |j| ≤ (k.natAbs : ℤ) →
      Tendsto (fun n ↦ ℳ.retTime (ℳ.retIter j (x n))) atTop
        (𝓝 (ℳ.symRoof ((twoSidedMarkovShift ℳ.trans ^ j) w))) := fun j hj ↦ by
    refine ℳ.tendsto_symRoof_of_openCyl ((twoSidedMarkovShift ℳ.trans ^ j) w) fun n ↦ ?_
    have hle : (n + 1) + j.natAbs ≤ n + k.natAbs + 1 := by
      have : (j.natAbs : ℤ) = |j| := (Int.abs_eq_natAbs j).symm
      omega
    exact ℳ.retIter_mem_openCyl (ℳ.openCyl_anti w hle (hx n))
  cases k with
  | ofNat m =>
    exact tendsto_range_sum m fun j hj ↦ hstep (j : ℤ) (by simp; omega)
  | negSucc m =>
    refine (tendsto_range_sum (m + 1) fun j hj ↦
      hstep (-((j + 1 : ℕ) : ℤ)) ?_).neg
    have hnat : (Int.negSucc m).natAbs = m + 1 := rfl
    rw [hnat, abs_neg]; exact_mod_cast (show j + 1 ≤ m + 1 by omega)

end SymbolicMapAndRoof

end Dynamics
