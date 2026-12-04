module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.ReturnShadowing

/-!
# Projected Shadowing Rectangles, First-Return Maps, and Pullback-Pushforward

Given a cross-section family `𝒟 : CrossSectionFamily B` and an adapted small-step shadowing cover
`𝒮 : StepShadowCover 𝒟`, this module builds the projected Bowen rectangles `𝒮.projRect k j`
on each transverse disk `𝒟.outerDisk k ∩ Λ`, establishes their exact bracket closure and
splicing equivariance, builds the generic first-return bijection API (`firstRetTime`, `firstRetMap`,
`firstRetTimeBack`, `firstRetMapBack`), and proves the forward and backward pullback-pushforward
lemmas needed for Bowen's Markov subdivision.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology BigOperators

namespace Dynamics

section OrbitTimes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

public lemma StepShadowCover.tStep_pos (𝒮 : StepShadowCover 𝒟) : 0 < 𝒮.tStep := by
  rw [𝒮.tStep_eq]; exact div_pos 𝒟.τD_pos (by norm_num)

public lemma StepShadowCover.tStep_le_one (𝒮 : StepShadowCover 𝒟) : 𝒮.tStep ≤ 1 := by
  have hα : 𝒟.α ≤ 1 / 4 := 𝒟.α_le.trans (min_le_left _ _)
  rw [𝒮.tStep_eq]; linarith [𝒟.τD_le, 𝒟.α_pos]

public lemma StepShadowCover.two_le_nMax (𝒮 : StepShadowCover 𝒟) :
    (2 : ℝ) ≤ (𝒮.nMax : ℝ) := by
  have hpos : 0 < 𝒟.α / 𝒮.tStep := div_pos 𝒟.α_pos 𝒮.tStep_pos
  linarith [𝒮.nMax_ge]

public lemma StepShadowCover.epsProj_lt_tStep (𝒮 : StepShadowCover 𝒟) :
    𝒮.epsProj < 𝒮.tStep / 20 := by
  have hnn : 0 ≤ 2 * (𝒮.nMax : ℝ) * 𝒮.epsS := by
    positivity [𝒮.epsS_pos, 𝒮.two_le_nMax]
  linarith [𝒮.drift_small]

public lemma StepShadowCover.epsS_lt_tStep (𝒮 : StepShadowCover 𝒟) :
    𝒮.epsS < 𝒮.tStep / 40 := by
  have hn : (2 : ℝ) ≤ (𝒮.nMax : ℝ) := 𝒮.two_le_nMax
  nlinarith [𝒮.drift_small, 𝒮.epsProj_pos, 𝒮.epsS_pos]

public lemma StepShadowCover.drift_lt_tauD_div_80 (𝒮 : StepShadowCover 𝒟) :
    2 * 𝒮.epsProj + 2 * (𝒮.nMax : ℝ) * 𝒮.epsS < 𝒟.τD / 80 := by
  have h1 := 𝒮.drift_small
  rw [𝒮.tStep_eq] at h1
  linarith

public lemma StepShadowCover.epsProj_le_tauBr (𝒮 : StepShadowCover 𝒟) :
    𝒮.epsProj ≤ B.τBr := by
  have hα : 𝒟.α ≤ B.τBr / 2 := (𝒟.α_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h1 := 𝒮.epsProj_lt_tStep
  rw [𝒮.tStep_eq] at h1
  linarith [𝒟.τD_le, 𝒟.α_pos, B.τBr_pos]

public lemma StepShadowCover.rSh_le_ρBrInner (𝒮 : StepShadowCover 𝒟) :
    𝒮.rSh ≤ B.ρBrInner := by
  have h1 : 2 * B.Lsp * 𝒮.rSh ≤ B.ρBrInner / 4 := 𝒮.rSh_small_br.trans (min_le_left _ _)
  nlinarith [B.Lsp_ge_one, 𝒮.rSh_pos, B.ρBrInner_pos]

/-- Cumulative flow time along the symbolic orbit `w` from index `0` to index `n : ℤ`. -/
@[expose] public noncomputable def StepShadowCover.orbitTime
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) : ℤ → ℝ
  | Int.ofNat n =>
      ∑ k ∈ Finset.range n, 𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (k : ℤ)) w)
  | Int.negSucc m =>
      -(∑ k ∈ Finset.range (m + 1),
        𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (-((k + 1 : ℕ) : ℤ))) w))

@[simp] public lemma StepShadowCover.orbitTime_zero
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) :
    𝒮.orbitTime w 0 = 0 := by
  change ∑ k ∈ Finset.range 0, _ = 0; simp

public lemma StepShadowCover.orbitTime_succ
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) (n : ℤ) :
    𝒮.orbitTime w (n + 1) =
      𝒮.orbitTime w n + 𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ n) w) := by
  cases n with
  | ofNat m =>
    change ∑ k ∈ Finset.range (m + 1), _ =
      (∑ k ∈ Finset.range m, _) + 𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w)
    exact Finset.sum_range_succ _ m
  | negSucc m =>
    cases m with
    | zero =>
      change 𝒮.orbitTime w 0 =
        -(∑ k ∈ Finset.range 1,
            𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (-((k + 1 : ℕ) : ℤ))) w)) +
          𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (-1 : ℤ)) w)
      simp
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      change -(∑ k ∈ Finset.range (m + 1), _) =
        -(∑ k ∈ Finset.range (m + 2), _) +
          𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ Int.negSucc (m + 1)) w)
      rw [Finset.sum_range_succ _ (m + 1),
        show (-((m + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (m + 1) by omega]; ring

public lemma StepShadowCover.orbitTime_pred
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) (n : ℤ) :
    𝒮.orbitTime w (n - 1) =
      𝒮.orbitTime w n - 𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (n - 1)) w) := by
  have h1 := 𝒮.orbitTime_succ w (n - 1); rw [sub_add_cancel] at h1; linarith

public lemma StepShadowCover.shadow_zpow
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) (n : ℤ) :
    𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ n) w) =
      φ (𝒮.orbitTime w n) (𝒮.shadow w) := by
  induction n using Int.induction_on with
  | zero => simp [h.1.zero_apply]
  | succ n ih =>
    rw [𝒮.orbitTime_succ, add_comm (𝒮.orbitTime w (n : ℤ)), h.1.add_apply,
      ← ih, ← 𝒮.shadow_shift]
    congr 1
    change (twoSidedMarkovShift 𝒮.adj ^ ((n : ℤ) + 1)) w =
      (twoSidedMarkovShift 𝒮.adj ^ (1 : ℤ)) ((twoSidedMarkovShift 𝒮.adj ^ (n : ℤ)) w)
    rw [← Homeomorph.mul_apply, ← zpow_add, add_comm]
  | pred n ih =>
    let k : ℤ := -(n : ℤ) - 1
    have hshift := 𝒮.shadow_shift ((twoSidedMarkovShift 𝒮.adj ^ k) w)
    have hpow : twoSidedMarkovShift 𝒮.adj ((twoSidedMarkovShift 𝒮.adj ^ k) w) =
        (twoSidedMarkovShift 𝒮.adj ^ (-(n : ℤ))) w := by
      change (twoSidedMarkovShift 𝒮.adj ^ (1 : ℤ)) ((twoSidedMarkovShift 𝒮.adj ^ k) w) = _
      rw [← Homeomorph.mul_apply, ← zpow_add]; congr 2; omega
    rw [hpow, ih] at hshift
    have hinv := congrArg (φ (-𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ k) w))) hshift
    rw [← h.1.add_apply, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at hinv
    rw [𝒮.orbitTime_pred, show 𝒮.orbitTime w (-(n : ℤ)) -
        𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (-(n : ℤ) - 1)) w) =
      -𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ k) w) + 𝒮.orbitTime w (-(n : ℤ)) by
        dsimp only [k]; ring]
    exact hinv.symm

public lemma StepShadowCover.orbitTime_add
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) (m n : ℤ) :
    𝒮.orbitTime w (m + n) =
      𝒮.orbitTime w m + 𝒮.orbitTime ((twoSidedMarkovShift 𝒮.adj ^ m) w) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hpow : (twoSidedMarkovShift 𝒮.adj ^ (n : ℤ)) ((twoSidedMarkovShift 𝒮.adj ^ m) w) =
        (twoSidedMarkovShift 𝒮.adj ^ (m + (n : ℤ))) w := by
      rw [← Homeomorph.mul_apply, ← zpow_add, add_comm]
    rw [← add_assoc, 𝒮.orbitTime_succ, 𝒮.orbitTime_succ, hpow, ih]; ring
  | pred n ih =>
    have hpow :
        (twoSidedMarkovShift 𝒮.adj ^ (-(n : ℤ) - 1)) ((twoSidedMarkovShift 𝒮.adj ^ m) w) =
          (twoSidedMarkovShift 𝒮.adj ^ (m + -(n : ℤ) - 1)) w := by
      rw [← Homeomorph.mul_apply, ← zpow_add]; congr 2; omega
    rw [show m + (-(n : ℤ) - 1) = (m + -(n : ℤ)) - 1 by omega,
      𝒮.orbitTime_pred, 𝒮.orbitTime_pred, hpow, ih]; ring

public lemma StepShadowCover.orbitTime_neg
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) (m : ℤ) :
    𝒮.orbitTime ((twoSidedMarkovShift 𝒮.adj ^ m) w) (-m) = -𝒮.orbitTime w m := by
  have h1 := 𝒮.orbitTime_add w m (-m); rw [add_neg_cancel, 𝒮.orbitTime_zero] at h1; linarith

public lemma StepShadowCover.orbitTime_close
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) (n : ℤ) :
    |𝒮.orbitTime w n - (n : ℝ) * 𝒮.tStep| ≤ |(n : ℝ)| * 𝒮.epsS := by
  cases n with
  | ofNat m =>
    have heq : 𝒮.orbitTime w (m : ℤ) - (m : ℝ) * 𝒮.tStep =
        ∑ k ∈ Finset.range m,
          (𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (k : ℤ)) w) - 𝒮.tStep) := by
      change (∑ k ∈ Finset.range m, _) - (m : ℝ) * 𝒮.tStep = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, heq,
      show |(m : ℝ)| = (m : ℝ) from abs_of_nonneg (Nat.cast_nonneg m)]
    calc |∑ k ∈ Finset.range m,
            (𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (k : ℤ)) w) - 𝒮.tStep)|
        ≤ ∑ k ∈ Finset.range m,
            |𝒮.stepTime ((twoSidedMarkovShift 𝒮.adj ^ (k : ℤ)) w) - 𝒮.tStep| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, 𝒮.epsS :=
          Finset.sum_le_sum fun k _ ↦ 𝒮.stepTime_close _
      _ = (m : ℝ) * 𝒮.epsS := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | negSucc m =>
    have hcast : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by
      simp [Int.cast_negSucc]
    rw [hcast, abs_neg,
      show |((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    have heq : 𝒮.orbitTime w (Int.negSucc m) - (-((m + 1 : ℕ) : ℝ)) * 𝒮.tStep =
        -(∑ k ∈ Finset.range (m + 1), (𝒮.stepTime
          ((twoSidedMarkovShift 𝒮.adj ^ (-((k + 1 : ℕ) : ℤ))) w) - 𝒮.tStep)) := by
      change -(∑ k ∈ Finset.range (m + 1), _) - _ = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [heq, abs_neg]
    calc |∑ k ∈ Finset.range (m + 1), (𝒮.stepTime
            ((twoSidedMarkovShift 𝒮.adj ^ (-((k + 1 : ℕ) : ℤ))) w) - 𝒮.tStep)|
        ≤ ∑ k ∈ Finset.range (m + 1), |𝒮.stepTime
            ((twoSidedMarkovShift 𝒮.adj ^ (-((k + 1 : ℕ) : ℤ))) w) - 𝒮.tStep| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (m + 1), 𝒮.epsS :=
          Finset.sum_le_sum fun k _ ↦ 𝒮.stepTime_close _
      _ = ((m + 1 : ℕ) : ℝ) * 𝒮.epsS := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

public lemma StepShadowCover.stepTime_bounds
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) :
    𝒮.tStep / 2 ≤ 𝒮.stepTime w ∧ 𝒮.stepTime w ≤ 3 * 𝒮.tStep / 2 := by
  have hcl := abs_le.mp (𝒮.stepTime_close w); have he := 𝒮.epsS_lt_tStep
  exact ⟨by linarith, by linarith⟩

private lemma nMax_orbitTime_gt
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj) :
    𝒟.α < 𝒮.orbitTime w (𝒮.nMax : ℤ) ∧
      𝒟.α < -𝒮.orbitTime w (-(𝒮.nMax : ℤ)) := by
  have hm1 : 𝒟.α + 2 * 𝒮.tStep ≤ (𝒮.nMax : ℝ) * 𝒮.tStep := by
    have := mul_le_mul_of_nonneg_right 𝒮.nMax_ge 𝒮.tStep_pos.le
    rwa [add_mul, div_mul_cancel₀ _ 𝒮.tStep_pos.ne'] at this
  have hdrift : (𝒮.nMax : ℝ) * 𝒮.epsS < 𝒮.tStep / 20 := by
    linarith [𝒮.drift_small, 𝒮.epsProj_pos]
  have hp := (abs_le.mp (𝒮.orbitTime_close w (𝒮.nMax : ℤ))).1
  rw [Int.cast_natCast, show |(𝒮.nMax : ℝ)| = (𝒮.nMax : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg _)] at hp
  have hn := (abs_le.mp (𝒮.orbitTime_close w (-(𝒮.nMax : ℤ)))).2
  rw [Int.cast_neg, Int.cast_natCast, abs_neg, show |(𝒮.nMax : ℝ)| = (𝒮.nMax : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg _)] at hn
  exact ⟨by linarith [𝒟.α_pos, 𝒮.tStep_pos], by linarith [𝒟.α_pos, 𝒮.tStep_pos]⟩

public lemma StepShadowCover.exists_nat_orbitTime_close
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 𝒟.α) :
    ∃ m : ℕ, m ≤ 𝒮.nMax ∧ |t - 𝒮.orbitTime w (m : ℤ)| ≤ 𝒮.tStep := by
  classical
  have hN_ge : 𝒟.α < 𝒮.orbitTime w (𝒮.nMax : ℤ) := (nMax_orbitTime_gt 𝒮 w).1
  let F : Finset ℕ := (Finset.range (𝒮.nMax + 1)).filter
    fun k ↦ 𝒮.orbitTime w (k : ℤ) ≤ t
  have hFne : F.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [ht0]⟩⟩
  let m : ℕ := F.max' hFne
  have hm_mem : m ∈ F := Finset.max'_mem F hFne
  have hm_le : m ≤ 𝒮.nMax :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_lo : 𝒮.orbitTime w (m : ℤ) ≤ t := (Finset.mem_filter.mp hm_mem).2
  have hm_lt : m < 𝒮.nMax := by
    rcases lt_or_eq_of_le hm_le with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hm_lo; linarith
  have hm_hi : t < 𝒮.orbitTime w ((m + 1 : ℕ) : ℤ) := by
    by_contra hle
    have hmem1 : m + 1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), le_of_not_gt hle⟩
    have := Finset.le_max' F (m + 1) hmem1; omega
  have hstep_le : 𝒮.orbitTime w ((m + 1 : ℕ) : ℤ) - 𝒮.orbitTime w (m : ℤ) ≤
      3 * 𝒮.tStep / 2 := by
    rw [Nat.cast_add, Nat.cast_one, 𝒮.orbitTime_succ]
    linarith [(𝒮.stepTime_bounds ((twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w)).2]
  by_cases hmid : t - 𝒮.orbitTime w (m : ℤ) ≤ 𝒮.tStep
  · exact ⟨m, hm_le, abs_le.mpr ⟨by linarith, hmid⟩⟩
  · exact ⟨m + 1, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩

public lemma StepShadowCover.exists_neg_orbitTime_close
    (𝒮 : StepShadowCover 𝒟) (w : TwoSidedMarkovSpace 𝒮.adj)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 𝒟.α) :
    ∃ m : ℕ, m ≤ 𝒮.nMax ∧ |-t - 𝒮.orbitTime w (-(m : ℤ))| ≤ 𝒮.tStep := by
  classical
  have hN_ge : 𝒟.α < -𝒮.orbitTime w (-(𝒮.nMax : ℤ)) := (nMax_orbitTime_gt 𝒮 w).2
  let F : Finset ℕ := (Finset.range (𝒮.nMax + 1)).filter
    fun k ↦ -𝒮.orbitTime w (-(k : ℤ)) ≤ t
  have hFne : F.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [ht0]⟩⟩
  let m : ℕ := F.max' hFne
  have hm_mem : m ∈ F := Finset.max'_mem F hFne
  have hm_le : m ≤ 𝒮.nMax :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_lo : -𝒮.orbitTime w (-(m : ℤ)) ≤ t := (Finset.mem_filter.mp hm_mem).2
  have hm_lt : m < 𝒮.nMax := by
    rcases lt_or_eq_of_le hm_le with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hm_lo; linarith
  have hm_hi : t < -𝒮.orbitTime w (-((m + 1 : ℕ) : ℤ)) := by
    by_contra hle
    have hmem1 : m + 1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), le_of_not_gt hle⟩
    have := Finset.le_max' F (m + 1) hmem1; omega
  have hstep_le : -𝒮.orbitTime w (-((m + 1 : ℕ) : ℤ)) - (-𝒮.orbitTime w (-(m : ℤ))) ≤
      3 * 𝒮.tStep / 2 := by
    have hpred := 𝒮.orbitTime_pred w (-(m : ℤ))
    have hidx : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hidx] at hpred
    have hb :=
      (𝒮.stepTime_bounds ((twoSidedMarkovShift 𝒮.adj ^ (-((m + 1 : ℕ) : ℤ))) w)).2
    linarith
  by_cases hmid : t - (-𝒮.orbitTime w (-(m : ℤ))) ≤ 𝒮.tStep
  · exact ⟨m, hm_le, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨m + 1, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end OrbitTimes

/-! ### 2. Projected Shadowing Rectangles and Local Bracket Closure -/

section ProjectedRectangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

private lemma diskCoord_spec_of_mem_transDisk
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {ρ : ℝ} (hρ : ρ ≤ 𝒟.rad k) {z : M}
    (hz : z ∈ transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) ρ) :
    chartTimeForm h 𝒜 (𝒟.chartIdx k) (𝒟.center k)
      (diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) z) = 0 ∧
    ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) z‖ ≤ ρ ∧
    timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) z = 0 ∧
    projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) z = z := by
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  obtain ⟨v, hv0, hvn, rfl⟩ :=
    (mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mp hz
  have hpr := projToDisk_flow_flowBox P (𝒟.center_mem k) (𝒟.chart_cover k) hv0
    (hvn.trans (hρ.trans (𝒟.rad_le_rBox_quarter k))) (s := 0)
    (by rw [abs_zero]; positivity [P.rBox_pos])
  rw [h.1.zero_apply, neg_zero] at hpr
  exact ⟨hpr.1.symm ▸ hv0, hpr.1.symm ▸ hvn, hpr.2.1, hpr.2.2⟩

/-- Symbolic cylinder rectangle `stepRect j` centered at `𝒮.center j`. -/
@[expose] public noncomputable def StepShadowCover.stepRect
    (𝒮 : StepShadowCover 𝒟) (j : Fin 𝒮.q) : Set M :=
  𝒮.shadow '' {w : TwoSidedMarkovSpace 𝒮.adj | w.1 0 = j}

public lemma StepShadowCover.isCompact_stepRect
    (𝒮 : StepShadowCover 𝒟) (j : Fin 𝒮.q) :
    IsCompact (𝒮.stepRect j) := by
  have hcl : IsClosed {w : TwoSidedMarkovSpace 𝒮.adj | w.1 0 = j} := by
    change IsClosed (((fun f : ℤ → Fin 𝒮.q ↦ f 0) ∘ Subtype.val) ⁻¹' {j})
    exact (isClosed_discrete {j}).preimage ((continuous_apply 0).comp continuous_subtype_val)
  exact hcl.isCompact.image 𝒮.shadow_continuous

public lemma StepShadowCover.stepRect_subset_Lambda
    (𝒮 : StepShadowCover 𝒟) (j : Fin 𝒮.q) :
    𝒮.stepRect j ⊆ Λ := by
  rintro _ ⟨w, _, rfl⟩; exact 𝒮.shadow_mem w

public lemma StepShadowCover.stepRect_subset_closedBall
    (𝒮 : StepShadowCover 𝒟) (j : Fin 𝒮.q) :
    𝒮.stepRect j ⊆ Metric.closedBall (𝒮.center j) 𝒮.rSh := by
  rintro _ ⟨w, hw, rfl⟩
  rw [Metric.mem_closedBall, ← hw]; exact 𝒮.shadow_dist w

/-- Indices whose step rectangle flows into `𝒟.coreDisk k` within time `𝒮.epsS`. -/
@[expose] public def StepShadowCover.coreIdx
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) : Set (Fin 𝒮.q) :=
  {i | ∃ w : TwoSidedMarkovSpace 𝒮.adj, w.1 0 = i ∧
    ∃ s : ℝ, |s| ≤ 𝒮.epsS ∧ φ s (𝒮.shadow w) ∈ 𝒟.coreDisk k}

/-- Indices whose step rectangle flows into `𝒟.midDisk k` within time `𝒮.tStep`. -/
@[expose] public def StepShadowCover.midIdx
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) : Set (Fin 𝒮.q) :=
  {j | ∃ w : TwoSidedMarkovSpace 𝒮.adj, w.1 0 = j ∧
    ∃ s : ℝ, |s| ≤ 𝒮.tStep ∧ φ s (𝒮.shadow w) ∈ 𝒟.midDisk k}

public lemma StepShadowCover.coreIdx_subset_midIdx
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    𝒮.coreIdx k ⊆ 𝒮.midIdx k := by
  rintro i ⟨w, hw, s, hs, hmem⟩
  exact ⟨w, hw, s, hs.trans (by linarith [𝒮.epsS_lt_tStep, 𝒮.tStep_pos]),
    𝒟.coreDisk_subset_midDisk k hmem⟩

/-- Chosen reference flow time sending a witness of `𝒮.stepRect j` into `𝒟.midDisk k`. -/
@[expose] public noncomputable def StepShadowCover.projRefTime
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) (j : Fin 𝒮.q) : ℝ :=
  by
    classical
    exact if hj : j ∈ 𝒮.midIdx k then Classical.choose (Classical.choose_spec hj).2 else 0

/-- Transverse projection of `𝒮.stepRect j` onto disk `k` using reference shift `projRefTime`. -/
@[expose] public noncomputable def StepShadowCover.projMap
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) (j : Fin 𝒮.q) (y : M) : M :=
  projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (𝒮.projRefTime k j) y)

/-- Total flow time from `y ∈ 𝒮.stepRect j` to `𝒮.projMap k j y` on disk `k`. -/
@[expose] public noncomputable def StepShadowCover.projTime
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) (j : Fin 𝒮.q) (y : M) : ℝ :=
  𝒮.projRefTime k j +
    timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (𝒮.projRefTime k j) y)

/-- Projected Bowen rectangle on disk `k` induced by symbol `j`. -/
@[expose] public noncomputable def StepShadowCover.projRect
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) (j : Fin 𝒮.q) : Set M :=
  𝒮.projMap k j '' 𝒮.stepRect j

@[simp] public lemma StepShadowCover.projMap_eq
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) (j : Fin 𝒮.q) (y : M) :
    𝒮.projMap k j y = projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
      (φ (𝒮.projRefTime k j) y) := rfl

@[simp] public lemma StepShadowCover.projTime_eq
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) (j : Fin 𝒮.q) (y : M) :
    𝒮.projTime k j y = 𝒮.projRefTime k j + timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k)
      (𝒟.center k) (φ (𝒮.projRefTime k j) y) := rfl

public lemma StepShadowCover.projRefTime_spec
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k) :
    |𝒮.projRefTime k j| ≤ 𝒮.tStep ∧
      ∃ w₀ : TwoSidedMarkovSpace 𝒮.adj, w₀.1 0 = j ∧
        φ (𝒮.projRefTime k j) (𝒮.shadow w₀) ∈ 𝒟.midDisk k := by
  classical
  have heq : 𝒮.projRefTime k j = Classical.choose (Classical.choose_spec hj).2 := by
    unfold StepShadowCover.projRefTime; split_ifs; rfl
  rw [heq]
  have hsp := Classical.choose_spec (Classical.choose_spec hj).2
  exact ⟨hsp.1, Classical.choose hj, (Classical.choose_spec hj).1, hsp.2⟩

public lemma StepShadowCover.dist_flow_projRefTime_le
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {y : M} (hy : y ∈ 𝒮.stepRect j) :
    dist (φ (𝒮.projRefTime k j) y) (𝒟.center k) ≤
      min (B.ρBrInner / 2) (B.δProj / 2) := by
  obtain ⟨hs₀, w₀, hw₀, hmem₀⟩ := 𝒮.projRefTime_spec hj
  have hs₀_icc : 𝒮.projRefTime k j ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (hs₀.trans 𝒮.tStep_le_one)
  have hdw₀ : dist y (𝒮.shadow w₀) ≤ 2 * 𝒮.rSh := by
    have hyc : dist y (𝒮.center j) ≤ 𝒮.rSh :=
      Metric.mem_closedBall.mp (𝒮.stepRect_subset_closedBall j hy)
    have hw₀c : dist (𝒮.shadow w₀) (𝒮.center j) ≤ 𝒮.rSh := by
      rw [← hw₀]; exact 𝒮.shadow_dist w₀
    calc dist y (𝒮.shadow w₀)
        ≤ dist y (𝒮.center j) + dist (𝒮.center j) (𝒮.shadow w₀) := dist_triangle _ _ _
      _ ≤ 𝒮.rSh + 𝒮.rSh := by rw [dist_comm (𝒮.center j)]; linarith
      _ = 2 * 𝒮.rSh := by ring
  have hlip := B.flow_space_lip (𝒮.projRefTime k j) hs₀_icc y
    (𝒮.stepRect_subset_Lambda j hy) (𝒮.shadow w₀) (𝒮.shadow_mem w₀)
  have hd1 : dist (φ (𝒮.projRefTime k j) y) (φ (𝒮.projRefTime k j) (𝒮.shadow w₀)) ≤
      min (B.ρBrInner / 4) (B.δProj / 4) :=
    (hlip.trans (mul_le_mul_of_nonneg_left hdw₀ B.Lsp_pos.le)).trans
      (by simpa only [mul_assoc, mul_left_comm] using 𝒮.rSh_small_br)
  have hd2 : dist (φ (𝒮.projRefTime k j) (𝒮.shadow w₀)) (𝒟.center k) ≤
      min (B.ρBrInner / 4) (B.δProj / 4) :=
    (Metric.mem_closedBall.mp (𝒟.outerDisk_subset_closedBall k
      (𝒟.midDisk_subset_outerDisk k hmem₀))).trans (𝒟.rad_le_br k)
  calc dist (φ (𝒮.projRefTime k j) y) (𝒟.center k)
      ≤ dist (φ (𝒮.projRefTime k j) y) (φ (𝒮.projRefTime k j) (𝒮.shadow w₀)) +
          dist (φ (𝒮.projRefTime k j) (𝒮.shadow w₀)) (𝒟.center k) := dist_triangle _ _ _
    _ ≤ min (B.ρBrInner / 4) (B.δProj / 4) + min (B.ρBrInner / 4) (B.δProj / 4) :=
        add_le_add hd1 hd2
    _ = min (B.ρBrInner / 2) (B.δProj / 2) := by
        rcases le_total (B.ρBrInner / 4) (B.δProj / 4) with hle | hle
        · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
        · rw [min_eq_right hle, min_eq_right (by linarith)]; ring

public lemma StepShadowCover.flow_projRefTime_mem_ball
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {y : M} (hy : y ∈ 𝒮.stepRect j) :
    φ (𝒮.projRefTime k j) y ∈ Metric.ball (𝒟.center k) B.δProj := by
  rw [Metric.mem_ball]
  exact ((𝒮.dist_flow_projRefTime_le hj hy).trans (min_le_right _ _)).trans_lt
    (half_lt_self B.δProj_pos)

public lemma StepShadowCover.projMap_spread
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {y₁ y₂ : M} (hy₁ : y₁ ∈ 𝒮.stepRect j) (hy₂ : y₂ ∈ 𝒮.stepRect j) :
    ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (𝒮.projRefTime k j) y₁) -
      diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
        (φ (𝒮.projRefTime k j) y₂)‖ ≤ 𝒮.epsProj ∧
    |𝒮.projTime k j y₁ - 𝒮.projTime k j y₂| ≤ 𝒮.epsProj := by
  obtain ⟨hs₀, _⟩ := 𝒮.projRefTime_spec hj
  have hs₀_icc : 𝒮.projRefTime k j ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (hs₀.trans 𝒮.tStep_le_one)
  have h1 := 𝒮.flow_projRefTime_mem_ball hj hy₁
  have h2 := 𝒮.flow_projRefTime_mem_ball hj hy₂
  rw [B.δProj_eq] at h1 h2
  have hlip := projToDisk_lipschitz_on_ball P (𝒟.center_mem k) (𝒟.chart_cover k) h1 h2
  have hd12 : dist y₁ y₂ ≤ 2 * 𝒮.rSh := by
    have hd1 : dist y₁ (𝒮.center j) ≤ 𝒮.rSh :=
      Metric.mem_closedBall.mp (𝒮.stepRect_subset_closedBall j hy₁)
    have hd2 : dist y₂ (𝒮.center j) ≤ 𝒮.rSh :=
      Metric.mem_closedBall.mp (𝒮.stepRect_subset_closedBall j hy₂)
    calc dist y₁ y₂
        ≤ dist y₁ (𝒮.center j) + dist (𝒮.center j) y₂ := dist_triangle _ _ _
      _ ≤ 𝒮.rSh + 𝒮.rSh := by rw [dist_comm (𝒮.center j)]; linarith
      _ = 2 * 𝒮.rSh := by ring
  have hφd : dist (φ (𝒮.projRefTime k j) y₁) (φ (𝒮.projRefTime k j) y₂) ≤
      2 * B.Lsp * 𝒮.rSh := by
    have hfl := B.flow_space_lip (𝒮.projRefTime k j) hs₀_icc y₁
      (𝒮.stepRect_subset_Lambda j hy₁) y₂ (𝒮.stepRect_subset_Lambda j hy₂)
    calc dist (φ (𝒮.projRefTime k j) y₁) (φ (𝒮.projRefTime k j) y₂)
        ≤ B.Lsp * (2 * 𝒮.rSh) := hfl.trans (mul_le_mul_of_nonneg_left hd12 B.Lsp_pos.le)
      _ = 2 * B.Lsp * 𝒮.rSh := by ring
  have hbd : (2 * P.BCh / 𝒜.cDist) *
      dist (φ (𝒮.projRefTime k j) y₁) (φ (𝒮.projRefTime k j) y₂) ≤ 𝒮.epsProj := by
    calc (2 * P.BCh / 𝒜.cDist) *
            dist (φ (𝒮.projRefTime k j) y₁) (φ (𝒮.projRefTime k j) y₂)
        ≤ (2 * P.BCh / 𝒜.cDist) * (2 * B.Lsp * 𝒮.rSh) :=
          mul_le_mul_of_nonneg_left hφd (by positivity [P.BCh_pos, 𝒜.cDist_pos])
      _ = 𝒮.epsProj := by rw [𝒮.epsProj_eq]; ring
  refine ⟨hlip.1.trans hbd, ?_⟩
  rw [𝒮.projTime_eq, 𝒮.projTime_eq, add_sub_add_left_eq_sub]
  exact hlip.2.1.trans hbd

public lemma StepShadowCover.projMap_props
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {y : M} (hy : y ∈ 𝒮.stepRect j) :
    φ (𝒮.projTime k j y) y = 𝒮.projMap k j y ∧
    𝒮.projMap k j y ∈ 𝒟.outerDisk k ∩ Λ ∧
    |timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (𝒮.projRefTime k j) y)| ≤
      𝒮.epsProj ∧
    |𝒮.projTime k j y| ≤ 𝒮.tStep + 𝒮.epsProj ∧
    diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (𝒮.projMap k j y) =
      diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (𝒮.projRefTime k j) y) := by
  obtain ⟨hs₀, w₀, hw₀, hmem₀⟩ := 𝒮.projRefTime_spec hj
  have hy₀ : 𝒮.shadow w₀ ∈ 𝒮.stepRect j := ⟨w₀, hw₀, rfl⟩
  have hsp := 𝒮.projMap_spread hj hy hy₀
  have hball := 𝒮.flow_projRefTime_mem_ball hj hy
  rw [B.δProj_eq] at hball
  have hΩ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (𝒟.chart_cover k) hball
  have hfp := (flowBoxDomain_props P (𝒟.center_mem k) (𝒟.chart_cover k)).1 _ hΩ
  have hφeq : φ (𝒮.projTime k j y) y = 𝒮.projMap k j y := by
    rw [𝒮.projTime_eq, add_comm, h.1.add_apply, hfp.2.2.2, 𝒮.projMap_eq]
  have hmid_le : 𝒟.rad k / bracketFac B ≤ 𝒟.rad k :=
    div_le_self (𝒟.rad_pos k).le (le_trans (by norm_num) (four_le_bracketFac B))
  have hdc₀ := diskCoord_spec_of_mem_transDisk 𝒟 hmid_le hmem₀
  have htm_le :
      |timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (𝒮.projRefTime k j) y)| ≤
        𝒮.epsProj := by
    have h2 := hsp.2
    rw [𝒮.projTime_eq, 𝒮.projTime_eq, add_sub_add_left_eq_sub, hdc₀.2.2.1, sub_zero] at h2
    exact h2
  have hpt_le : |𝒮.projTime k j y| ≤ 𝒮.tStep + 𝒮.epsProj := by
    rw [𝒮.projTime_eq]
    exact (abs_add_le _ _).trans (add_le_add hs₀ htm_le)
  let dc : M → E := diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
  have hdc_norm : ‖dc (φ (𝒮.projRefTime k j) y)‖ ≤ 𝒟.rad k := by
    have htri := norm_add_le
      (dc (φ (𝒮.projRefTime k j) y) - dc (φ (𝒮.projRefTime k j) (𝒮.shadow w₀)))
      (dc (φ (𝒮.projRefTime k j) (𝒮.shadow w₀)))
    rw [sub_add_cancel] at htri
    have h1 : ‖dc (φ (𝒮.projRefTime k j) y)‖ ≤
        𝒟.rad k / (8 * bracketFac B) + 𝒟.rad k / bracketFac B :=
      htri.trans (add_le_add (hsp.1.trans (𝒮.rSh_small_rad k)) hdc₀.2.1)
    have hbf : 4 ≤ bracketFac B := four_le_bracketFac B
    have hbf_pos : 0 < bracketFac B := bracketFac_pos B
    have hr_pos : 0 < 𝒟.rad k := 𝒟.rad_pos k
    have h2 : 𝒟.rad k / (8 * bracketFac B) + 𝒟.rad k / bracketFac B ≤ 𝒟.rad k := by
      have : 𝒟.rad k / (8 * bracketFac B) + 𝒟.rad k / bracketFac B =
          (9 / (8 * bracketFac B)) * 𝒟.rad k := by ring
      rw [this]
      have h9 : 9 / (8 * bracketFac B) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    exact h1.trans h2
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  have hmem_D : 𝒮.projMap k j y ∈ 𝒟.outerDisk k := by
    rw [𝒟.outerDisk_eq, mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src]
    exact ⟨dc (φ (𝒮.projRefTime k j) y), hfp.1, hdc_norm, rfl⟩
  have hmem_Λ : 𝒮.projMap k j y ∈ Λ := by
    rw [← hφeq]; exact h.mem_of_flow _ (𝒮.stepRect_subset_Lambda j hy)
  have hdc_eq : dc (𝒮.projMap k j y) = dc (φ (𝒮.projRefTime k j) y) := by
    dsimp only [dc]; rw [𝒮.projMap_eq, projToDisk_eq]
    have hpr := (projToDisk_flow_flowBox P (𝒟.center_mem k) (𝒟.chart_cover k) hfp.1
      (hdc_norm.trans (𝒟.rad_le_rBox_quarter k)) (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])).1
    rwa [h.1.zero_apply] at hpr
  exact ⟨hφeq, ⟨hmem_D, hmem_Λ⟩, htm_le, hpt_le, hdc_eq⟩

public lemma StepShadowCover.projTime_unique
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {y : M} (hy : y ∈ 𝒮.stepRect j) {s : ℝ} (hs : |s| ≤ 𝒟.τD / 2)
    (hmem : φ s y ∈ 𝒟.outerDisk l) :
    k = l ∧ s = 𝒮.projTime k j y ∧ φ s y = 𝒮.projMap k j y := by
  have hp := 𝒮.projMap_props hj hy
  have hdiff_le : |s - 𝒮.projTime k j y| ≤ 𝒟.τD := by
    have hpt : |𝒮.projTime k j y| ≤ 𝒟.τD / 4 := by
      have h1 := hp.2.2.2.1; have h2 := 𝒮.epsProj_lt_tStep
      rw [𝒮.tStep_eq] at h1 h2; linarith [𝒟.τD_pos]
    exact (abs_sub s _).trans (by linarith [𝒟.τD_pos])
  have hφ : φ (s - 𝒮.projTime k j y) (𝒮.projMap k j y) ∈ 𝒟.outerDisk l := by
    rw [← hp.1, ← h.1.add_apply, sub_add_cancel]; exact hmem
  obtain ⟨hkl, h0⟩ := 𝒟.return_sep k l (𝒮.projMap k j y) hp.2.1.1 _ hdiff_le hφ
  have hseq : s = 𝒮.projTime k j y := sub_eq_zero.mp h0
  exact ⟨hkl, hseq, by rw [hseq, hp.1]⟩

public lemma StepShadowCover.isCompact_projRect
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k) :
    IsCompact (𝒮.projRect k j) := by
  have hsub : (fun y ↦ φ (𝒮.projRefTime k j) y) '' 𝒮.stepRect j ⊆
      flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh (𝒟.chartIdx k) (𝒟.center k) := by
    rintro _ ⟨y, hy, rfl⟩
    have hb := 𝒮.flow_projRefTime_mem_ball hj hy
    rw [B.δProj_eq] at hb
    exact ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (𝒟.chart_cover k) hb
  have hcont : ContinuousOn (𝒮.projMap k j) (𝒮.stepRect j) := by
    have h1 := (flowBoxDomain_props P (𝒟.center_mem k) (𝒟.chart_cover k)).2.2.2
    have h2 : Continuous (fun y : M ↦ φ (𝒮.projRefTime k j) y) :=
      (φ (𝒮.projRefTime k j)).continuous
    exact h1.comp h2.continuousOn fun y hy ↦ hsub ⟨y, hy, rfl⟩
  exact (𝒮.isCompact_stepRect j).image_of_continuousOn hcont

public lemma StepShadowCover.projRect_subset_outerDisk_inter_Lambda
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k) :
    𝒮.projRect k j ⊆ 𝒟.outerDisk k ∩ Λ := by
  rintro _ ⟨y, hy, rfl⟩; exact (𝒮.projMap_props hj hy).2.1

public lemma StepShadowCover.projMap_coreIdx_props
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {i : Fin 𝒮.q} (hi : i ∈ 𝒮.coreIdx k)
    {y : M} (hy : y ∈ 𝒮.stepRect i) :
    |𝒮.projTime k i y| ≤ 𝒮.epsS + 𝒮.epsProj ∧
    ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (𝒮.projMap k i y)‖ ≤
      (5 / 8) * (𝒟.rad k / bracketFac B) ∧
    𝒮.projMap k i y ∈ 𝒟.midDisk k := by
  have him : i ∈ 𝒮.midIdx k := 𝒮.coreIdx_subset_midIdx k hi
  obtain ⟨w₁, hw₁, s₁, hs₁, hmem₁⟩ := hi
  have hy₁ : 𝒮.shadow w₁ ∈ 𝒮.stepRect i := ⟨w₁, hw₁, rfl⟩
  have hs₁_le : |s₁| ≤ 𝒟.τD / 2 := by
    have h1 := 𝒮.epsS_lt_tStep; rw [𝒮.tStep_eq] at h1; linarith [𝒟.τD_pos]
  have huniq := 𝒮.projTime_unique him hy₁ hs₁_le
    (𝒟.midDisk_subset_outerDisk k (𝒟.coreDisk_subset_midDisk k hmem₁))
  have hsp := 𝒮.projMap_spread him hy hy₁
  have hp := 𝒮.projMap_props him hy
  have hp₁ := 𝒮.projMap_props him hy₁
  have hpt_bd : |𝒮.projTime k i y| ≤ 𝒮.epsS + 𝒮.epsProj := by
    calc |𝒮.projTime k i y| ≤ |𝒮.projTime k i y - 𝒮.projTime k i (𝒮.shadow w₁)| +
            |𝒮.projTime k i (𝒮.shadow w₁)| := by
          have := abs_add_le (𝒮.projTime k i y - 𝒮.projTime k i (𝒮.shadow w₁))
            (𝒮.projTime k i (𝒮.shadow w₁))
          rwa [sub_add_cancel] at this
      _ ≤ 𝒮.epsProj + 𝒮.epsS := add_le_add hsp.2 (huniq.2.1 ▸ hs₁)
      _ = 𝒮.epsS + 𝒮.epsProj := add_comm _ _
  have hcore_le : 𝒟.rad k / (2 * bracketFac B) ≤ 𝒟.rad k :=
    div_le_self (𝒟.rad_pos k).le (by linarith [four_le_bracketFac B])
  have hdc₁ := diskCoord_spec_of_mem_transDisk 𝒟 hcore_le hmem₁
  let dc : M → E := diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
  have hnorm_bd : ‖dc (𝒮.projMap k i y)‖ ≤ (5 / 8) * (𝒟.rad k / bracketFac B) := by
    rw [show dc (𝒮.projMap k i y) = dc (φ (𝒮.projRefTime k i) y) from hp.2.2.2.2]
    have heq₁ : dc (φ (𝒮.projRefTime k i) (𝒮.shadow w₁)) =
        dc (φ s₁ (𝒮.shadow w₁)) := by
      dsimp only [dc]; rw [← hp₁.2.2.2.2, ← huniq.2.2]
    have hcore₁ : ‖dc (φ (𝒮.projRefTime k i) (𝒮.shadow w₁))‖ ≤
        𝒟.rad k / (2 * bracketFac B) := by
      rw [heq₁]; exact hdc₁.2.1
    have htri := norm_add_le
      (dc (φ (𝒮.projRefTime k i) y) - dc (φ (𝒮.projRefTime k i) (𝒮.shadow w₁)))
      (dc (φ (𝒮.projRefTime k i) (𝒮.shadow w₁)))
    rw [sub_add_cancel] at htri
    have h1 := htri.trans (add_le_add (hsp.1.trans (𝒮.rSh_small_rad k)) hcore₁)
    calc _ ≤ 𝒟.rad k / (8 * bracketFac B) + 𝒟.rad k / (2 * bracketFac B) := h1
      _ = (5 / 8) * (𝒟.rad k / bracketFac B) := by ring
  have hmid : 𝒮.projMap k i y ∈ 𝒟.midDisk k := by
    have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
      𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
        (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
    have hdc_out := diskCoord_spec_of_mem_transDisk 𝒟 le_rfl hp.2.1.1
    rw [𝒟.midDisk_eq, mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src]
    refine ⟨dc (𝒮.projMap k i y), hdc_out.1, hnorm_bd.trans ?_, hdc_out.2.2.2⟩
    have : 0 < 𝒟.rad k / bracketFac B := div_pos (𝒟.rad_pos k) (bracketFac_pos B)
    linarith
  exact ⟨hpt_bd, hnorm_bd, hmid⟩

/-- Exact splicing-bracket equivariance of projected shadowing maps on disk `k`. -/
public theorem StepShadowCover.flowBracket_projMap
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {w η : TwoSidedMarkovSpace 𝒮.adj} (hw : w.1 0 = j) (hη : η.1 0 = j) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k)
        (𝒮.projMap k j (𝒮.shadow w)) (𝒮.projMap k j (𝒮.shadow η)) =
      𝒮.projMap k j (𝒮.shadow (spliceMarkov w η (hw.trans hη.symm))) := by
  obtain ⟨hs₀, _⟩ := 𝒮.projRefTime_spec hj
  have hs₀_icc : 𝒮.projRefTime k j ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (hs₀.trans 𝒮.tStep_le_one)
  have hwy : 𝒮.shadow w ∈ 𝒮.stepRect j := ⟨w, hw, rfl⟩
  have hηy : 𝒮.shadow η ∈ 𝒮.stepRect j := ⟨η, hη, rfl⟩
  have hpw := 𝒮.projMap_props hj hwy
  have hpη := 𝒮.projMap_props hj hηy
  have hdw : dist (𝒮.shadow w) (𝒮.center j) ≤ B.ρBrInner := by
    rw [← hw]; exact (𝒮.shadow_dist w).trans 𝒮.rSh_le_ρBrInner
  have hdη : dist (𝒮.shadow η) (𝒮.center j) ≤ B.ρBrInner := by
    rw [← hη]; exact (𝒮.shadow_dist η).trans 𝒮.rSh_le_ρBrInner
  let xw : M := φ (𝒮.projRefTime k j) (𝒮.shadow w)
  let xη : M := φ (𝒮.projRefTime k j) (𝒮.shadow η)
  have hdw_k : dist xw (𝒟.center k) ≤ B.ρBrInner / 2 :=
    (𝒮.dist_flow_projRefTime_le hj hwy).trans (min_le_left _ _)
  have hdη_k : dist xη (𝒟.center k) ≤ B.ρBrInner / 2 :=
    (𝒮.dist_flow_projRefTime_le hj hηy).trans (min_le_left _ _)
  have hhol := (B.projToDisk_flow_flowBracket (𝒮.center_mem j) (𝒮.chart_cover j)
    (𝒟.center_mem k) (𝒟.chart_cover k) (𝒮.shadow_mem w) (𝒮.shadow_mem η)
    hs₀_icc hdw hdη (hdw_k.trans (half_le_self B.ρBrInner_pos.le))).2.2
  have hspl : 𝒮.shadow (spliceMarkov w η (hw.trans hη.symm)) =
      flowBracket P (𝒮.chartIdx j) (𝒮.center j) (𝒮.shadow w) (𝒮.shadow η) := by
    simpa only [hw] using 𝒮.shadow_splice w η (hw.trans hη.symm)
  have hstep1 : 𝒮.projMap k j (𝒮.shadow (spliceMarkov w η (hw.trans hη.symm))) =
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) xw xη := by
    rw [𝒮.projMap_eq, hspl]; exact hhol
  let τ₁ := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) xw
  let τ₂ := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) xη
  have hφ₁ : φ τ₁ xw = 𝒮.projMap k j (𝒮.shadow w) := by
    dsimp only [τ₁, xw]; rw [← h.1.add_apply, add_comm]; exact hpw.1
  have hφ₂ : φ τ₂ xη = 𝒮.projMap k j (𝒮.shadow η) := by
    dsimp only [τ₂, xη]; rw [← h.1.add_apply, add_comm]; exact hpη.1
  have hfl := B.flowBracket_flow (𝒟.center_mem k) (𝒟.chart_cover k)
    (h.mem_of_flow _ (𝒮.shadow_mem w)) (h.mem_of_flow _ (𝒮.shadow_mem η))
    (hdw_k.trans (div_le_div_of_nonneg_right B.ρBrInner_le (by norm_num)))
    (hdη_k.trans (div_le_div_of_nonneg_right B.ρBrInner_le (by norm_num)))
    (hpw.2.2.1.trans 𝒮.epsProj_le_tauBr) (hpη.2.2.1.trans 𝒮.epsProj_le_tauBr)
  rw [show φ τ₁ (φ (𝒮.projRefTime k j) (𝒮.shadow w)) =
        𝒮.projMap k j (𝒮.shadow w) from hφ₁,
      show φ τ₂ (φ (𝒮.projRefTime k j) (𝒮.shadow η)) =
        𝒮.projMap k j (𝒮.shadow η) from hφ₂] at hfl
  rw [hstep1, hfl]

/-- Every projected rectangle `𝒮.projRect k j` (`j ∈ 𝒮.midIdx k`) is closed under the local
flow bracket on disk `k`. -/
public lemma StepShadowCover.projRect_bracket_closed
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {x y : M} (hx : x ∈ 𝒮.projRect k j) (hy : y ∈ 𝒮.projRect k j) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ 𝒮.projRect k j := by
  rcases hx with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rcases hy with ⟨_, ⟨η, hη, rfl⟩, rfl⟩
  rw [𝒮.flowBracket_projMap hj hw hη]
  exact ⟨𝒮.shadow (spliceMarkov w η (hw.trans hη.symm)),
    ⟨spliceMarkov w η (hw.trans hη.symm),
      (spliceMarkov_apply_nonneg w η (hw.trans hη.symm) le_rfl).trans hw, rfl⟩, rfl⟩

/-- Union of core projected rectangles on transverse disk `k`. -/
@[expose] public noncomputable def StepShadowCover.secDisk
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) : Set M :=
  ⋃ i ∈ 𝒮.coreIdx k, 𝒮.projRect k i

/-- Total projected cross-section union across all disks. -/
@[expose] public noncomputable def StepShadowCover.secUnion
    (𝒮 : StepShadowCover 𝒟) : Set M :=
  ⋃ k : Fin 𝒟.count, 𝒮.secDisk k

public lemma StepShadowCover.isCompact_secDisk
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    IsCompact (𝒮.secDisk k) :=
  (Set.toFinite _).isCompact_biUnion fun _ hi ↦
    𝒮.isCompact_projRect (𝒮.coreIdx_subset_midIdx k hi)

public lemma StepShadowCover.isCompact_secUnion (𝒮 : StepShadowCover 𝒟) :
    IsCompact 𝒮.secUnion :=
  isCompact_iUnion 𝒮.isCompact_secDisk

public lemma StepShadowCover.coreDisk_inter_Lambda_subset_secDisk
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    𝒟.coreDisk k ∩ Λ ⊆ 𝒮.secDisk k := by
  rintro x ⟨hxC, hxΛ⟩
  obtain ⟨w, s, hs, hφs⟩ := 𝒮.cover_Lambda x hxΛ
  have hi : w.1 0 ∈ 𝒮.coreIdx k := ⟨w, rfl, s, hs, hφs.symm ▸ hxC⟩
  have hs_le : |s| ≤ 𝒟.τD / 2 := by
    have h1 := 𝒮.epsS_lt_tStep; rw [𝒮.tStep_eq] at h1; linarith [𝒟.τD_pos]
  have huniq := 𝒮.projTime_unique (𝒮.coreIdx_subset_midIdx k hi) ⟨w, rfl, rfl⟩ hs_le
    (hφs.symm ▸ 𝒟.midDisk_subset_outerDisk k (𝒟.coreDisk_subset_midDisk k hxC))
  refine Set.mem_iUnion₂.mpr ⟨w.1 0, hi, 𝒮.shadow w, ⟨w, rfl, rfl⟩, ?_⟩
  rw [← huniq.2.2, hφs]

public lemma StepShadowCover.secDisk_subset_midDisk
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    𝒮.secDisk k ⊆ 𝒟.midDisk k ∩ Λ := by
  intro x hx
  obtain ⟨i, hi, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨(𝒮.projMap_coreIdx_props hi hy).2.2,
    (𝒮.projMap_props (𝒮.coreIdx_subset_midIdx k hi) hy).2.1.2⟩

public lemma StepShadowCover.coreUnion_inter_Lambda_subset_secUnion
    (𝒮 : StepShadowCover 𝒟) :
    𝒟.coreUnion ∩ Λ ⊆ 𝒮.secUnion := by
  rintro x ⟨hxU, hxΛ⟩
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
  exact Set.mem_iUnion.mpr ⟨k, 𝒮.coreDisk_inter_Lambda_subset_secDisk k ⟨hxk, hxΛ⟩⟩

public lemma StepShadowCover.secUnion_subset_midUnion (𝒮 : StepShadowCover 𝒟) :
    𝒮.secUnion ⊆ 𝒟.midUnion ∩ Λ := by
  intro x hx
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
  have h1 := 𝒮.secDisk_subset_midDisk k hxk
  exact ⟨Set.mem_iUnion.mpr ⟨k, h1.1⟩, h1.2⟩

public lemma StepShadowCover.mem_midDisk_of_mem_projRect_inter_secDisk
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k)
    {x z : M} (hxS : x ∈ 𝒮.secDisk k) (hxj : x ∈ 𝒮.projRect k j)
    (hzj : z ∈ 𝒮.projRect k j) :
    z ∈ 𝒟.midDisk k := by
  obtain ⟨i, hi, y₀, hy₀, rfl⟩ := Set.mem_iUnion₂.mp hxS
  obtain ⟨y₁, hy₁, heq₁⟩ := hxj
  obtain ⟨y₂, hy₂, rfl⟩ := hzj
  have hcore := (𝒮.projMap_coreIdx_props hi hy₀).2.1
  have hsp := (𝒮.projMap_spread hj hy₂ hy₁).1
  have hp₁ := 𝒮.projMap_props hj hy₁
  have hp₂ := 𝒮.projMap_props hj hy₂
  let dc : M → E := diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
  have hnorm : ‖dc (𝒮.projMap k j y₂)‖ ≤ 𝒟.rad k / bracketFac B := by
    rw [show dc (𝒮.projMap k j y₂) = dc (φ (𝒮.projRefTime k j) y₂) from hp₂.2.2.2.2]
    have htri := norm_add_le
      (dc (φ (𝒮.projRefTime k j) y₂) - dc (φ (𝒮.projRefTime k j) y₁))
      (dc (φ (𝒮.projRefTime k j) y₁))
    rw [sub_add_cancel] at htri
    have hcore₁ : ‖dc (φ (𝒮.projRefTime k j) y₁)‖ ≤
        (5 / 8) * (𝒟.rad k / bracketFac B) := by
      dsimp only [dc]; rw [← hp₁.2.2.2.2, heq₁]; exact hcore
    have h1 := htri.trans (add_le_add (hsp.trans (𝒮.rSh_small_rad k)) hcore₁)
    have hpos : 0 < 𝒟.rad k / bracketFac B := div_pos (𝒟.rad_pos k) (bracketFac_pos B)
    calc _ ≤ 𝒟.rad k / (8 * bracketFac B) + (5 / 8) * (𝒟.rad k / bracketFac B) := h1
      _ = (3 / 4) * (𝒟.rad k / bracketFac B) := by ring
      _ ≤ 𝒟.rad k / bracketFac B := by linarith
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  have hdc := diskCoord_spec_of_mem_transDisk 𝒟 le_rfl hp₂.2.1.1
  rw [𝒟.midDisk_eq, mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src]
  exact ⟨_, hdc.1, hnorm, hdc.2.2.2⟩

end ProjectedRectangles

/-! ### 3. Generic First-Return Bijection API -/

section FirstReturn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}

/-- First positive return time of `x` to a compact cross-section `S`. -/
@[expose] public noncomputable def firstRetTime
    (_𝒟 : CrossSectionFamily B) (S : Set M) (x : M) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ φ t x ∈ S}

/-- Forward first-return map on a compact cross-section `S`. -/
@[expose] public noncomputable def firstRetMap
    (𝒟 : CrossSectionFamily B) (S : Set M) (x : M) : M :=
  φ (firstRetTime 𝒟 S x) x

/-- First positive backward return time of `x` to a compact cross-section `S`. -/
@[expose] public noncomputable def firstRetTimeBack
    (_𝒟 : CrossSectionFamily B) (S : Set M) (x : M) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ φ (-t) x ∈ S}

/-- Backward first-return map on a compact cross-section `S`. -/
@[expose] public noncomputable def firstRetMapBack
    (𝒟 : CrossSectionFamily B) (S : Set M) (x : M) : M :=
  φ (-firstRetTimeBack 𝒟 S x) x

@[simp] public lemma firstRetMap_eq
    (𝒟 : CrossSectionFamily B) (S : Set M) (x : M) :
    firstRetMap 𝒟 S x = φ (firstRetTime 𝒟 S x) x := rfl

@[simp] public lemma firstRetMapBack_eq
    (𝒟 : CrossSectionFamily B) (S : Set M) (x : M) :
    firstRetMapBack 𝒟 S x = φ (-firstRetTimeBack 𝒟 S x) x := rfl

public lemma firstRetTime_spec
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) :
    firstRetTime 𝒟 S x ∈ Set.Ioo 𝒟.τD (3 * 𝒟.α / 8) ∧
    firstRetMap 𝒟 S x ∈ S ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) (firstRetTime 𝒟 S x), φ s x ∉ S := by
  let E : Set ℝ := {t : ℝ | 0 < t ∧ φ t x ∈ S}
  have hxO : x ∈ 𝒟.outerUnion := (houter hx).1
  have hxΛ : x ∈ Λ := (houter hx).2
  obtain ⟨t₀, ht₀, hφt₀⟩ := 𝒟.exists_forward_hit_coreOpen hxΛ
  have ht₀_pos : 0 < t₀ := lt_trans (div_pos 𝒟.α_pos (by norm_num)) ht₀.1
  have ht₀E : t₀ ∈ E := ⟨ht₀_pos, hcore hφt₀⟩
  have hE_gt : ∀ t ∈ E, 𝒟.τD < t := fun t ht ↦ by
    have := 𝒟.tauD_lt_of_flow_mem_outerUnion hxO (houter ht.2).1 ht.1.ne'
    rwa [abs_of_pos ht.1] at this
  have hE_bdd : BddBelow E := ⟨𝒟.τD, fun t ht ↦ (hE_gt t ht).le⟩
  have hE_ne : E.Nonempty := ⟨t₀, ht₀E⟩
  have hinf_ge : 𝒟.τD ≤ sInf E := le_csInf hE_ne fun t ht ↦ (hE_gt t ht).le
  have hinf_le : sInf E ≤ t₀ := csInf_le hE_bdd ht₀E
  have hE_cl : IsClosed E := by
    have heq : E = Set.Ici 𝒟.τD ∩ (fun t : ℝ ↦ φ t x) ⁻¹' S := by
      ext t; constructor
      · intro ht; exact ⟨(hE_gt t ht).le, ht.2⟩
      · rintro ⟨htτ, htS⟩; exact ⟨lt_of_lt_of_le 𝒟.τD_pos htτ, htS⟩
    rw [heq]
    have hcont : Continuous fun t : ℝ ↦ φ t x :=
      h.1.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    exact isClosed_Ici.inter (hSc.isClosed.preimage hcont)
  have hinf_mem : sInf E ∈ E := hE_cl.csInf_mem hE_ne hE_bdd
  have hinf_gt : 𝒟.τD < sInf E := hE_gt (sInf E) hinf_mem
  have hinf_lt : sInf E < 3 * 𝒟.α / 8 := hinf_le.trans_lt ht₀.2
  refine ⟨⟨hinf_gt, hinf_lt⟩, hinf_mem.2, fun s hs hsS ↦ ?_⟩
  have hle : sInf E ≤ s := csInf_le hE_bdd ⟨hs.1, hsS⟩
  exact not_lt_of_ge hle hs.2

public lemma eq_firstRetTime_of_hit
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) {t : ℝ} (ht0 : 0 < t) (htS : φ t x ∈ S)
    (hmin : ∀ s ∈ Set.Ioo (0 : ℝ) t, φ s x ∉ S) :
    firstRetTime 𝒟 S x = t := by
  have hsp := firstRetTime_spec 𝒟 hSc hcore houter hx
  have hle : firstRetTime 𝒟 S x ≤ t :=
    csInf_le ⟨0, fun u hu ↦ hu.1.le⟩ ⟨ht0, htS⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd hsp.2.1 (hmin _ ⟨lt_trans 𝒟.τD_pos hsp.1.1, hlt⟩)
  · exact heq

public lemma firstRetTimeBack_spec
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) :
    firstRetTimeBack 𝒟 S x ∈ Set.Ioo 𝒟.τD (3 * 𝒟.α / 8) ∧
    firstRetMapBack 𝒟 S x ∈ S ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) (firstRetTimeBack 𝒟 S x), φ (-s) x ∉ S := by
  let E : Set ℝ := {t : ℝ | 0 < t ∧ φ (-t) x ∈ S}
  have hxO : x ∈ 𝒟.outerUnion := (houter hx).1
  have hxΛ : x ∈ Λ := (houter hx).2
  obtain ⟨t₀, ht₀, hφt₀⟩ := 𝒟.exists_backward_hit_coreOpen hxΛ
  have ht₀_pos : 0 < t₀ := lt_trans (div_pos 𝒟.α_pos (by norm_num)) ht₀.1
  have ht₀E : t₀ ∈ E := ⟨ht₀_pos, hcore hφt₀⟩
  have hE_gt : ∀ t ∈ E, 𝒟.τD < t := fun t ht ↦ by
    have := 𝒟.tauD_lt_of_flow_mem_outerUnion hxO (houter ht.2).1 (neg_ne_zero.mpr ht.1.ne')
    rwa [abs_neg, abs_of_pos ht.1] at this
  have hE_bdd : BddBelow E := ⟨𝒟.τD, fun t ht ↦ (hE_gt t ht).le⟩
  have hE_ne : E.Nonempty := ⟨t₀, ht₀E⟩
  have hinf_le : sInf E ≤ t₀ := csInf_le hE_bdd ht₀E
  have hE_cl : IsClosed E := by
    have heq : E = Set.Ici 𝒟.τD ∩ (fun t : ℝ ↦ φ (-t) x) ⁻¹' S := by
      ext t; constructor
      · intro ht; exact ⟨(hE_gt t ht).le, ht.2⟩
      · rintro ⟨htτ, htS⟩; exact ⟨lt_of_lt_of_le 𝒟.τD_pos htτ, htS⟩
    rw [heq]
    have hcont : Continuous fun t : ℝ ↦ φ (-t) x :=
      h.1.contMDiff.continuous.comp (continuous_neg.prodMk continuous_const)
    exact isClosed_Ici.inter (hSc.isClosed.preimage hcont)
  have hinf_mem : sInf E ∈ E := hE_cl.csInf_mem hE_ne hE_bdd
  have hinf_gt : 𝒟.τD < sInf E := hE_gt (sInf E) hinf_mem
  have hinf_lt : sInf E < 3 * 𝒟.α / 8 := hinf_le.trans_lt ht₀.2
  refine ⟨⟨hinf_gt, hinf_lt⟩, hinf_mem.2, fun s hs hsS ↦ ?_⟩
  have hle : sInf E ≤ s := csInf_le hE_bdd ⟨hs.1, hsS⟩
  exact not_lt_of_ge hle hs.2

public lemma eq_firstRetTimeBack_of_hit
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) {t : ℝ} (ht0 : 0 < t) (htS : φ (-t) x ∈ S)
    (hmin : ∀ s ∈ Set.Ioo (0 : ℝ) t, φ (-s) x ∉ S) :
    firstRetTimeBack 𝒟 S x = t := by
  have hsp := firstRetTimeBack_spec 𝒟 hSc hcore houter hx
  have hle : firstRetTimeBack 𝒟 S x ≤ t :=
    csInf_le ⟨0, fun u hu ↦ hu.1.le⟩ ⟨ht0, htS⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd hsp.2.1 (hmin _ ⟨lt_trans 𝒟.τD_pos hsp.1.1, hlt⟩)
  · exact heq

public lemma firstRetTimeBack_firstRetMap
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) :
    firstRetTimeBack 𝒟 S (firstRetMap 𝒟 S x) = firstRetTime 𝒟 S x := by
  have hsp := firstRetTime_spec 𝒟 hSc hcore houter hx
  refine eq_firstRetTimeBack_of_hit 𝒟 hSc hcore houter hsp.2.1
    (lt_trans 𝒟.τD_pos hsp.1.1) ?_ ?_
  · rw [firstRetMap_eq, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply]; exact hx
  · intro s hs hmem
    rw [firstRetMap_eq, ← h.1.add_apply, show -s + firstRetTime 𝒟 S x =
      firstRetTime 𝒟 S x - s by ring] at hmem
    exact hsp.2.2 (firstRetTime 𝒟 S x - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hmem

public lemma firstRetMapBack_firstRetMap
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) :
    firstRetMapBack 𝒟 S (firstRetMap 𝒟 S x) = x := by
  rw [firstRetMapBack_eq, firstRetTimeBack_firstRetMap 𝒟 hSc hcore houter hx,
    firstRetMap_eq, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply]

public lemma firstRetTime_firstRetMapBack
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) :
    firstRetTime 𝒟 S (firstRetMapBack 𝒟 S x) = firstRetTimeBack 𝒟 S x := by
  have hsp := firstRetTimeBack_spec 𝒟 hSc hcore houter hx
  refine eq_firstRetTime_of_hit 𝒟 hSc hcore houter hsp.2.1
    (lt_trans 𝒟.τD_pos hsp.1.1) ?_ ?_
  · rw [firstRetMapBack_eq, ← h.1.add_apply, add_neg_cancel, h.1.zero_apply]; exact hx
  · intro s hs hmem
    rw [firstRetMapBack_eq, ← h.1.add_apply, show s + -firstRetTimeBack 𝒟 S x =
      -(firstRetTimeBack 𝒟 S x - s) by ring] at hmem
    exact hsp.2.2 (firstRetTimeBack 𝒟 S x - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hmem

public lemma firstRetMap_firstRetMapBack
    (𝒟 : CrossSectionFamily B) {S : Set M} (hSc : IsCompact S)
    (hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ S) (houter : S ⊆ 𝒟.outerUnion ∩ Λ)
    {x : M} (hx : x ∈ S) :
    firstRetMap 𝒟 S (firstRetMapBack 𝒟 S x) = x := by
  rw [firstRetMap_eq, firstRetTime_firstRetMapBack 𝒟 hSc hcore houter hx,
    firstRetMapBack_eq, ← h.1.add_apply, add_neg_cancel, h.1.zero_apply]

end FirstReturn

/-! ### 4. Forward and Backward Pullback-Pushforward of Projected Rectangles -/

section PullbackPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

private lemma orbitTime_diff_le_two_nMax
    (𝒮 : StepShadowCover 𝒟) (w₁ w₂ : TwoSidedMarkovSpace 𝒮.adj) {m : ℕ}
    (hm : m ≤ 𝒮.nMax) :
    |𝒮.orbitTime w₁ (m : ℤ) - 𝒮.orbitTime w₂ (m : ℤ)| ≤
      2 * (𝒮.nMax : ℝ) * 𝒮.epsS ∧
    |𝒮.orbitTime w₁ (-(m : ℤ)) - 𝒮.orbitTime w₂ (-(m : ℤ))| ≤
      2 * (𝒮.nMax : ℝ) * 𝒮.epsS := by
  have hmR : (m : ℝ) ≤ (𝒮.nMax : ℝ) := by exact_mod_cast hm
  have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
  have h1 : |𝒮.orbitTime w₁ (m : ℤ) - 𝒮.orbitTime w₂ (m : ℤ)| ≤
      2 * (𝒮.nMax : ℝ) * 𝒮.epsS := by
    have hc1 := 𝒮.orbitTime_close w₁ (m : ℤ)
    have hc2 := 𝒮.orbitTime_close w₂ (m : ℤ)
    rw [Int.cast_natCast, hm_abs] at hc1 hc2
    have htri := abs_sub (𝒮.orbitTime w₁ (m : ℤ) - (m : ℝ) * 𝒮.tStep)
      (𝒮.orbitTime w₂ (m : ℤ) - (m : ℝ) * 𝒮.tStep)
    rw [sub_sub_sub_cancel_right] at htri
    nlinarith [𝒮.epsS_pos]
  have h2 : |𝒮.orbitTime w₁ (-(m : ℤ)) - 𝒮.orbitTime w₂ (-(m : ℤ))| ≤
      2 * (𝒮.nMax : ℝ) * 𝒮.epsS := by
    have hc1 := 𝒮.orbitTime_close w₁ (-(m : ℤ))
    have hc2 := 𝒮.orbitTime_close w₂ (-(m : ℤ))
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, hm_abs] at hc1 hc2
    have htri := abs_sub (𝒮.orbitTime w₁ (-(m : ℤ)) - -(m : ℝ) * 𝒮.tStep)
      (𝒮.orbitTime w₂ (-(m : ℤ)) - -(m : ℝ) * 𝒮.tStep)
    rw [sub_sub_sub_cancel_right] at htri
    nlinarith [𝒮.epsS_pos]
  exact ⟨h1, h2⟩

private lemma flow_projTime_orbit
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {i j : Fin 𝒮.q}
    (hi : i ∈ 𝒮.midIdx k) (hj : j ∈ 𝒮.midIdx l)
    (w : TwoSidedMarkovSpace 𝒮.adj) (n : ℤ)
    (hw0 : w.1 0 = i) (hwn : ((twoSidedMarkovShift 𝒮.adj ^ n) w).1 0 = j) :
    φ (𝒮.projTime l j (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ n) w)) +
        𝒮.orbitTime w n - 𝒮.projTime k i (𝒮.shadow w)) (𝒮.projMap k i (𝒮.shadow w)) =
      𝒮.projMap l j (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ n) w)) := by
  have h1 := (𝒮.projMap_props hi ⟨w, hw0, rfl⟩).1
  have h2 := (𝒮.projMap_props hj ⟨(twoSidedMarkovShift 𝒮.adj ^ n) w, hwn, rfl⟩).1
  have h3 := 𝒮.shadow_zpow w n
  rw [← h1, ← h.1.add_apply, sub_add_cancel, h.1.add_apply, ← h3, h2]

private lemma projTime_orbit_drift_lt
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {i j : Fin 𝒮.q}
    (hi : i ∈ 𝒮.midIdx k) (hj : j ∈ 𝒮.midIdx l) {m : ℕ} (hm : m ≤ 𝒮.nMax)
    {w₁ w₂ : TwoSidedMarkovSpace 𝒮.adj} {n : ℤ} (hn : n = (m : ℤ) ∨ n = -(m : ℤ))
    (hw₁0 : w₁.1 0 = i) (hw₂0 : w₂.1 0 = i)
    (hw₁n : ((twoSidedMarkovShift 𝒮.adj ^ n) w₁).1 0 = j)
    (hw₂n : ((twoSidedMarkovShift 𝒮.adj ^ n) w₂).1 0 = j) :
    |(𝒮.projTime l j (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ n) w₁)) +
        𝒮.orbitTime w₁ n - 𝒮.projTime k i (𝒮.shadow w₁)) -
      (𝒮.projTime l j (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ n) w₂)) +
        𝒮.orbitTime w₂ n - 𝒮.projTime k i (𝒮.shadow w₂))| < 𝒟.τD / 80 := by
  let a₁ := 𝒮.projTime l j (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ n) w₁))
  let a₂ := 𝒮.projTime l j (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ n) w₂))
  let b₁ := 𝒮.orbitTime w₁ n
  let b₂ := 𝒮.orbitTime w₂ n
  let c₁ := 𝒮.projTime k i (𝒮.shadow w₁)
  let c₂ := 𝒮.projTime k i (𝒮.shadow w₂)
  have hsp1 : |c₁ - c₂| ≤ 𝒮.epsProj :=
    (𝒮.projMap_spread hi ⟨w₁, hw₁0, rfl⟩ ⟨w₂, hw₂0, rfl⟩).2
  have hsp2 : |a₁ - a₂| ≤ 𝒮.epsProj :=
    (𝒮.projMap_spread hj ⟨_, hw₁n, rfl⟩ ⟨_, hw₂n, rfl⟩).2
  have horb : |b₁ - b₂| ≤ 2 * (𝒮.nMax : ℝ) * 𝒮.epsS := by
    rcases hn with rfl | rfl
    · exact (orbitTime_diff_le_two_nMax 𝒮 w₁ w₂ hm).1
    · exact (orbitTime_diff_le_two_nMax 𝒮 w₁ w₂ hm).2
  change |(a₁ + b₁ - c₁) - (a₂ + b₂ - c₂)| < 𝒟.τD / 80
  rw [show (a₁ + b₁ - c₁) - (a₂ + b₂ - c₂) =
      ((a₁ - a₂) + (b₁ - b₂)) - (c₁ - c₂) by ring]
  have h1 := abs_sub ((a₁ - a₂) + (b₁ - b₂)) (c₁ - c₂)
  have h2 := abs_add_le (a₁ - a₂) (b₁ - b₂)
  linarith [𝒮.drift_lt_tauD_div_80]

/-- On `𝒟.outerDisk k ∩ Λ`, `[x, y]_k = x` is equivalent to `[y, x]_k = y`. -/
public lemma CrossSectionFamily.flowBracket_eq_left_iff
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x y : M}
    (hx : x ∈ 𝒟.outerDisk k ∩ Λ) (hy : y ∈ 𝒟.outerDisk k ∩ Λ) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y = x ↔
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) y x = y := by
  have hxR := 𝒟.dist_center_le_ρBrInner hx.1
  have hyR := 𝒟.dist_center_le_ρBrInner hy.1
  have hxx := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hx.2
    (𝒟.outerDisk_subset_rBox k hx.1) (𝒟.dist_center_le_ρBr hx.1)
  have hyy := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hy.2
    (𝒟.outerDisk_subset_rBox k hy.1) (𝒟.dist_center_le_ρBr hy.1)
  constructor <;> intro hxy
  · calc flowBracket P (𝒟.chartIdx k) (𝒟.center k) y x
        = flowBracket P (𝒟.chartIdx k) (𝒟.center k) y
            (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) := by rw [hxy]
      _ = flowBracket P (𝒟.chartIdx k) (𝒟.center k) y y :=
          B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hy.2 hx.2 hy.2 hyR hxR hyR
      _ = y := hyy
  · calc flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y
        = flowBracket P (𝒟.chartIdx k) (𝒟.center k) x
            (flowBracket P (𝒟.chartIdx k) (𝒟.center k) y x) := by rw [hxy]
      _ = flowBracket P (𝒟.chartIdx k) (𝒟.center k) x x :=
          B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hx.2 hy.2 hx.2 hxR hyR hxR
      _ = x := hxx

/-- On `𝒟.outerDisk k ∩ Λ`, `[x, y]_k = y` is equivalent to `[y, x]_k = x`. -/
public lemma CrossSectionFamily.flowBracket_eq_right_iff
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x y : M}
    (hx : x ∈ 𝒟.outerDisk k ∩ Λ) (hy : y ∈ 𝒟.outerDisk k ∩ Λ) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y = y ↔
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) y x = x := by
  have hxR := 𝒟.dist_center_le_ρBrInner hx.1
  have hyR := 𝒟.dist_center_le_ρBrInner hy.1
  have hxx := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hx.2
    (𝒟.outerDisk_subset_rBox k hx.1) (𝒟.dist_center_le_ρBr hx.1)
  have hyy := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hy.2
    (𝒟.outerDisk_subset_rBox k hy.1) (𝒟.dist_center_le_ρBr hy.1)
  constructor <;> intro hxy
  · calc flowBracket P (𝒟.chartIdx k) (𝒟.center k) y x
        = flowBracket P (𝒟.chartIdx k) (𝒟.center k)
            (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) x := by rw [hxy]
      _ = flowBracket P (𝒟.chartIdx k) (𝒟.center k) x x :=
          B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hx.2 hy.2 hx.2 hxR hyR hxR
      _ = x := hxx
  · calc flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y
        = flowBracket P (𝒟.chartIdx k) (𝒟.center k)
            (flowBracket P (𝒟.chartIdx k) (𝒟.center k) y x) y := by rw [hxy]
      _ = flowBracket P (𝒟.chartIdx k) (𝒟.center k) y y :=
          B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hy.2 hx.2 hy.2 hyR hxR hyR
      _ = y := hyy

/-- Pull back a forward hit `y = φ t x ∈ 𝒮.projRect l j'` (`x ∈ 𝒟.midDisk k ∩ Λ`,
`t ∈ (𝒟.τD / 2, 𝒟.α / 2)`) to a projected rectangle `𝒮.projRect k i` containing `x`
whose `m`-step forward shift lands on `j'`. -/
public theorem StepShadowCover.exists_forward_pullback
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {j' : Fin 𝒮.q}
    (hj' : j' ∈ 𝒮.midIdx l) {x : M} (hx : x ∈ 𝒟.midDisk k ∩ Λ)
    {t : ℝ} (ht : t ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2))
    (hy : φ t x ∈ 𝒮.projRect l j') :
    ∃ (m : ℕ) (i : Fin 𝒮.q) (w : TwoSidedMarkovSpace 𝒮.adj),
      m ≤ 𝒮.nMax ∧ i ∈ 𝒮.midIdx k ∧ w.1 0 = i ∧ w.1 (m : ℤ) = j' ∧
      x = 𝒮.projMap k i (𝒮.shadow w) ∧
      φ t x = 𝒮.projMap l j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w)) ∧
      t = 𝒮.projTime l j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w)) +
        𝒮.orbitTime w (m : ℤ) - 𝒮.projTime k i (𝒮.shadow w) := by
  rcases hy with ⟨_, ⟨wy, hwy0, rfl⟩, hyeq⟩
  have hpy := 𝒮.projMap_props hj' ⟨wy, hwy0, rfl⟩
  let s_y : ℝ := 𝒮.projTime l j' (𝒮.shadow wy)
  have hs_y_le : |s_y| ≤ 𝒮.tStep + 𝒮.epsProj := hpy.2.2.2.1
  let T : ℝ := t - s_y
  have hT_lo : 0 ≤ T := by
    have h1 := 𝒮.epsProj_lt_tStep; rw [𝒮.tStep_eq] at h1 hs_y_le
    have := (abs_le.mp hs_y_le).2; dsimp only [T]; linarith [ht.1, 𝒟.τD_pos]
  have hT_hi : T ≤ 𝒟.α := by
    have h1 := 𝒮.epsProj_lt_tStep; rw [𝒮.tStep_eq] at h1 hs_y_le
    have := (abs_le.mp hs_y_le).1; dsimp only [T]; linarith [ht.2, 𝒟.τD_le, 𝒟.τD_pos]
  obtain ⟨m, hm, hTm⟩ := 𝒮.exists_neg_orbitTime_close wy hT_lo hT_hi
  let w : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) wy
  let i : Fin 𝒮.q := w.1 0
  have hshift_back : (twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w = wy := by
    dsimp only [w]
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  have hwm : w.1 (m : ℤ) = j' := by
    have h0 := twoSidedMarkovShift_zpow_coe_apply 𝒮.adj (m : ℤ) w 0
    rw [zero_add, hshift_back] at h0
    exact h0.symm.trans hwy0
  let s_x : ℝ := -T - 𝒮.orbitTime wy (-(m : ℤ))
  have hsx_eq : φ s_x (𝒮.shadow w) = x := by
    have hsum : s_x + 𝒮.orbitTime wy (-(m : ℤ)) = -t + s_y := by dsimp only [s_x, T]; ring
    rw [show 𝒮.shadow w = φ (𝒮.orbitTime wy (-(m : ℤ))) (𝒮.shadow wy) from
        𝒮.shadow_zpow wy (-(m : ℤ)),
      ← h.1.add_apply, hsum, h.1.add_apply,
      show φ s_y (𝒮.shadow wy) = φ t x from hpy.1.trans hyeq,
      ← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  have hi : i ∈ 𝒮.midIdx k := ⟨w, rfl, s_x, hTm, hsx_eq.symm ▸ hx.1⟩
  have hsx_tau : |s_x| ≤ 𝒟.τD / 2 := by
    have h1 : |s_x| ≤ 𝒮.tStep := hTm
    rw [𝒮.tStep_eq] at h1; linarith [𝒟.τD_pos]
  have huniq := 𝒮.projTime_unique hi ⟨w, rfl, rfl⟩ hsx_tau
    (hsx_eq.symm ▸ 𝒟.midDisk_subset_outerDisk k hx.1)
  have horb_neg : 𝒮.orbitTime wy (-(m : ℤ)) = -𝒮.orbitTime w (m : ℤ) := by
    rw [← hshift_back]; exact 𝒮.orbitTime_neg w (m : ℤ)
  refine ⟨m, i, w, hm, hi, rfl, hwm, ?_, ?_, ?_⟩
  · rw [← hsx_eq, huniq.2.2]
  · rw [hshift_back]; exact hyeq.symm
  · have hpx : 𝒮.projTime k i (𝒮.shadow w) = -T - (-𝒮.orbitTime w (m : ℤ)) := by
      rw [← huniq.2.1, ← horb_neg]
    rw [hshift_back]; dsimp only [T, s_y] at hpx; linarith

/-- Forward pushforward of a stable fiber point `z ∈ 𝒮.projRect k i` (`[x, z]_k = z`) along an
`m`-step witness `w` lands in `𝒮.projRect l j'` with time drift `< 𝒟.τD / 80` and remains in
the local stable fiber `[φ t x, φ t_z z]_l = φ t_z z`. -/
public theorem StepShadowCover.forward_push_stable_of_witness
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {i j' : Fin 𝒮.q}
    (hi : i ∈ 𝒮.midIdx k) (hj' : j' ∈ 𝒮.midIdx l) {m : ℕ} (hm : m ≤ 𝒮.nMax)
    {w : TwoSidedMarkovSpace 𝒮.adj} (hw0 : w.1 0 = i) (hwm : w.1 (m : ℤ) = j')
    {x z : M} {t : ℝ}
    (hx : x = 𝒮.projMap k i (𝒮.shadow w))
    (ht : t = 𝒮.projTime l j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w)) +
      𝒮.orbitTime w (m : ℤ) - 𝒮.projTime k i (𝒮.shadow w))
    (hz : z ∈ 𝒮.projRect k i)
    (hbr : flowBracket P (𝒟.chartIdx k) (𝒟.center k) x z = z) :
    ∃ t_z : ℝ, |t_z - t| < 𝒟.τD / 80 ∧
      φ t_z z ∈ 𝒮.projRect l j' ∧
      flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t x) (φ t_z z) = φ t_z z := by
  rcases hz with ⟨_, ⟨η, hη0, rfl⟩, hzeq⟩
  let ξ : TwoSidedMarkovSpace 𝒮.adj := spliceMarkov w η (hw0.trans hη0.symm)
  have hξ0 : ξ.1 0 = i := (spliceMarkov_apply_nonneg w η (hw0.trans hη0.symm) le_rfl).trans hw0
  have hξz : 𝒮.projMap k i (𝒮.shadow ξ) = z := by
    rw [← 𝒮.flowBracket_projMap hi hw0 hη0, ← hx, hzeq, hbr]
  let w' : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w
  let ξ' : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) ξ
  have hw'0 : w'.1 0 = j' := by
    dsimp only [w']; rw [twoSidedMarkovShift_zpow_coe_apply, zero_add]; exact hwm
  have hξ'0 : ξ'.1 0 = j' := by
    dsimp only [ξ']; rw [twoSidedMarkovShift_zpow_coe_apply, zero_add]
    exact (spliceMarkov_apply_nonneg w η (hw0.trans hη0.symm) (Nat.cast_nonneg m)).trans hwm
  have hspl' : spliceMarkov w' ξ' (hw'0.trans hξ'0.symm) = ξ' := by
    apply Subtype.ext; funext n
    by_cases hn : 0 ≤ n
    · rw [spliceMarkov_apply_nonneg w' ξ' _ hn]
      dsimp only [w', ξ']
      rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply,
        spliceMarkov_apply_nonneg w η _ (by omega)]
    · exact spliceMarkov_apply_nonpos w' ξ' _ (by omega)
  let t_z : ℝ := 𝒮.projTime l j' (𝒮.shadow ξ') + 𝒮.orbitTime ξ (m : ℤ) -
    𝒮.projTime k i (𝒮.shadow ξ)
  have hφx : φ t x = 𝒮.projMap l j' (𝒮.shadow w') := by
    rw [hx, ht]; exact flow_projTime_orbit 𝒮 hi hj' w (m : ℤ) hw0 hw'0
  have hφz : φ t_z z = 𝒮.projMap l j' (𝒮.shadow ξ') := by
    rw [← hξz]; exact flow_projTime_orbit 𝒮 hi hj' ξ (m : ℤ) hξ0 hξ'0
  refine ⟨t_z, ?_, ?_, ?_⟩
  · rw [ht]
    exact projTime_orbit_drift_lt 𝒮 hi hj' hm (Or.inl rfl) hξ0 hw0 hξ'0 hw'0
  · rw [hφz]; exact ⟨𝒮.shadow ξ', ⟨ξ', hξ'0, rfl⟩, rfl⟩
  · rw [hφx, hφz, 𝒮.flowBracket_projMap hj' hw'0 hξ'0, hspl']

/-- Pullback of an unstable fiber point `v ∈ 𝒮.projRect l j'` (`[v, φ t x]_l = v`) along a
forward `m`-step witness `w` yields `u ∈ 𝒮.projRect k i` with `φ t_v u = v`,
`|t_v - t| < 𝒟.τD / 80`, `[x, u]_k = x`, and `[u, x]_k = u`. -/
public theorem StepShadowCover.forward_pullback_unstable_of_witness
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {i j' : Fin 𝒮.q}
    (hi : i ∈ 𝒮.midIdx k) (hj' : j' ∈ 𝒮.midIdx l) {m : ℕ} (hm : m ≤ 𝒮.nMax)
    {w : TwoSidedMarkovSpace 𝒮.adj} (hw0 : w.1 0 = i) (hwm : w.1 (m : ℤ) = j')
    {x v : M} {t : ℝ}
    (hx : x = 𝒮.projMap k i (𝒮.shadow w))
    (ht : t = 𝒮.projTime l j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w)) +
      𝒮.orbitTime w (m : ℤ) - 𝒮.projTime k i (𝒮.shadow w))
    (hv : v ∈ 𝒮.projRect l j')
    (hbr : flowBracket P (𝒟.chartIdx l) (𝒟.center l) v (φ t x) = v) :
    ∃ u ∈ 𝒮.projRect k i, ∃ t_v : ℝ, |t_v - t| < 𝒟.τD / 80 ∧
      φ t_v u = v ∧
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) x u = x ∧
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) u x = u := by
  rcases hv with ⟨_, ⟨η', hη'0, rfl⟩, hveq⟩
  let w' : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) w
  have hw'0 : w'.1 0 = j' := by
    dsimp only [w']; rw [twoSidedMarkovShift_zpow_coe_apply, zero_add]; exact hwm
  have hφx : φ t x = 𝒮.projMap l j' (𝒮.shadow w') := by
    rw [hx, ht]; exact flow_projTime_orbit 𝒮 hi hj' w (m : ℤ) hw0 hw'0
  let ζ' : TwoSidedMarkovSpace 𝒮.adj := spliceMarkov η' w' (hη'0.trans hw'0.symm)
  have hζ'0 : ζ'.1 0 = j' :=
    (spliceMarkov_apply_nonneg η' w' (hη'0.trans hw'0.symm) le_rfl).trans hη'0
  have hζ'v : 𝒮.projMap l j' (𝒮.shadow ζ') = v := by
    rw [← 𝒮.flowBracket_projMap hj' hη'0 hw'0, hveq, ← hφx, hbr]
  let ζ : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) ζ'
  have hshift_ζ : (twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) ζ = ζ' := by
    dsimp only [ζ]
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  have hζ_neg : ∀ n : ℤ, n ≤ 0 → ζ.1 n = w.1 n := fun n hn ↦ by
    dsimp only [ζ]
    rw [twoSidedMarkovShift_zpow_coe_apply,
      spliceMarkov_apply_nonpos η' w' _ (by omega)]
    dsimp only [w']
    rw [twoSidedMarkovShift_zpow_coe_apply]
    exact congrArg w.1 (by omega)
  have hζ0 : ζ.1 0 = i := (hζ_neg 0 le_rfl).trans hw0
  have hspl_wζ : spliceMarkov w ζ (hw0.trans hζ0.symm) = w := by
    apply Subtype.ext; funext n
    by_cases hn : 0 ≤ n
    · exact spliceMarkov_apply_nonneg w ζ _ hn
    · exact (spliceMarkov_apply_nonpos w ζ _ (by omega)).trans (hζ_neg n (by omega))
  have hspl_ζw : spliceMarkov ζ w (hζ0.trans hw0.symm) = ζ := by
    apply Subtype.ext; funext n
    by_cases hn : 0 ≤ n
    · exact spliceMarkov_apply_nonneg ζ w _ hn
    · exact (spliceMarkov_apply_nonpos ζ w _ (by omega)).trans (hζ_neg n (by omega)).symm
  let u : M := 𝒮.projMap k i (𝒮.shadow ζ)
  let t_v : ℝ := 𝒮.projTime l j' (𝒮.shadow ζ') + 𝒮.orbitTime ζ (m : ℤ) -
    𝒮.projTime k i (𝒮.shadow ζ)
  have hζ_m0 : ((twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) ζ).1 0 = j' := by
    rw [hshift_ζ]; exact hζ'0
  refine ⟨u, ⟨𝒮.shadow ζ, ⟨ζ, hζ0, rfl⟩, rfl⟩, t_v, ?_, ?_, ?_, ?_⟩
  · rw [ht]
    simpa only [hshift_ζ] using
      projTime_orbit_drift_lt 𝒮 hi hj' hm (Or.inl rfl) hζ0 hw0 hζ_m0 hw'0
  · dsimp only [u, t_v]; rw [← hζ'v]
    simpa only [hshift_ζ] using flow_projTime_orbit 𝒮 hi hj' ζ (m : ℤ) hζ0 hζ_m0
  · rw [hx]; dsimp only [u]; rw [𝒮.flowBracket_projMap hi hw0 hζ0, hspl_wζ]
  · rw [hx]; dsimp only [u]; rw [𝒮.flowBracket_projMap hi hζ0 hw0, hspl_ζw]

/-- Pull back a backward hit `φ (-t) x ∈ 𝒮.projRect k j'` (`x ∈ 𝒟.midDisk l ∩ Λ`,
`t ∈ (𝒟.τD / 2, 𝒟.α / 2)`) to a projected rectangle `𝒮.projRect l i` containing `x`
whose `m`-step backward shift lands on `j'`. -/
public theorem StepShadowCover.exists_backward_pullback
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {j' : Fin 𝒮.q}
    (hj' : j' ∈ 𝒮.midIdx k) {x : M} (hx : x ∈ 𝒟.midDisk l ∩ Λ)
    {t : ℝ} (ht : t ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2))
    (hy : φ (-t) x ∈ 𝒮.projRect k j') :
    ∃ (m : ℕ) (i : Fin 𝒮.q) (w : TwoSidedMarkovSpace 𝒮.adj),
      m ≤ 𝒮.nMax ∧ i ∈ 𝒮.midIdx l ∧ w.1 0 = i ∧ w.1 (-(m : ℤ)) = j' ∧
      x = 𝒮.projMap l i (𝒮.shadow w) ∧
      φ (-t) x =
        𝒮.projMap k j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) w)) ∧
      -t = 𝒮.projTime k j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) w)) +
        𝒮.orbitTime w (-(m : ℤ)) - 𝒮.projTime l i (𝒮.shadow w) := by
  rcases hy with ⟨_, ⟨wy, hwy0, rfl⟩, hyeq⟩
  have hpy := 𝒮.projMap_props hj' ⟨wy, hwy0, rfl⟩
  let s_y : ℝ := 𝒮.projTime k j' (𝒮.shadow wy)
  have hs_y_le : |s_y| ≤ 𝒮.tStep + 𝒮.epsProj := hpy.2.2.2.1
  let T : ℝ := t + s_y
  have hT_lo : 0 ≤ T := by
    have h1 := 𝒮.epsProj_lt_tStep; rw [𝒮.tStep_eq] at h1 hs_y_le
    have := (abs_le.mp hs_y_le).1; dsimp only [T]; linarith [ht.1, 𝒟.τD_pos]
  have hT_hi : T ≤ 𝒟.α := by
    have h1 := 𝒮.epsProj_lt_tStep; rw [𝒮.tStep_eq] at h1 hs_y_le
    have := (abs_le.mp hs_y_le).2; dsimp only [T]; linarith [ht.2, 𝒟.τD_le, 𝒟.τD_pos]
  obtain ⟨m, hm, hTm⟩ := 𝒮.exists_nat_orbitTime_close wy hT_lo hT_hi
  let w : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) wy
  let i : Fin 𝒮.q := w.1 0
  have hshift_back : (twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) w = wy := by
    dsimp only [w]
    rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  have hwm : w.1 (-(m : ℤ)) = j' := by
    have h0 := twoSidedMarkovShift_zpow_coe_apply 𝒮.adj (-(m : ℤ)) w 0
    rw [zero_add, hshift_back] at h0
    exact h0.symm.trans hwy0
  let s_x : ℝ := T - 𝒮.orbitTime wy (m : ℤ)
  have hsx_eq : φ s_x (𝒮.shadow w) = x := by
    have hsum : s_x + 𝒮.orbitTime wy (m : ℤ) = t + s_y := by dsimp only [s_x, T]; ring
    rw [show 𝒮.shadow w = φ (𝒮.orbitTime wy (m : ℤ)) (𝒮.shadow wy) from
        𝒮.shadow_zpow wy (m : ℤ),
      ← h.1.add_apply, hsum, h.1.add_apply,
      show φ s_y (𝒮.shadow wy) = φ (-t) x from hpy.1.trans hyeq,
      ← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
  have hi : i ∈ 𝒮.midIdx l := ⟨w, rfl, s_x, hTm, hsx_eq.symm ▸ hx.1⟩
  have hsx_tau : |s_x| ≤ 𝒟.τD / 2 := by
    have h1 : |s_x| ≤ 𝒮.tStep := hTm
    rw [𝒮.tStep_eq] at h1; linarith [𝒟.τD_pos]
  have huniq := 𝒮.projTime_unique hi ⟨w, rfl, rfl⟩ hsx_tau
    (hsx_eq.symm ▸ 𝒟.midDisk_subset_outerDisk l hx.1)
  have horb_neg : 𝒮.orbitTime w (-(m : ℤ)) = -𝒮.orbitTime wy (m : ℤ) :=
    𝒮.orbitTime_neg wy (m : ℤ)
  refine ⟨m, i, w, hm, hi, rfl, hwm, ?_, ?_, ?_⟩
  · rw [← hsx_eq, huniq.2.2]
  · rw [hshift_back]; exact hyeq.symm
  · have hpx : 𝒮.projTime l i (𝒮.shadow w) = T + 𝒮.orbitTime w (-(m : ℤ)) := by
      rw [← huniq.2.1, horb_neg]; dsimp only [s_x]; ring
    rw [hshift_back]; dsimp only [T, s_y] at hpx; linarith

/-- Backward pushforward of an unstable fiber point `z ∈ 𝒮.projRect l i` (`[z, x]_l = z`) along
a backward `m`-step witness `w` lands in `𝒮.projRect k j'` with time drift `< 𝒟.τD / 80` and
remains in the local unstable fiber `[φ (-t_z) z, φ (-t) x]_k = φ (-t_z) z`. -/
public theorem StepShadowCover.backward_push_unstable_of_witness
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {i j' : Fin 𝒮.q}
    (hi : i ∈ 𝒮.midIdx l) (hj' : j' ∈ 𝒮.midIdx k) {m : ℕ} (hm : m ≤ 𝒮.nMax)
    {w : TwoSidedMarkovSpace 𝒮.adj} (hw0 : w.1 0 = i) (hwm : w.1 (-(m : ℤ)) = j')
    {x z : M} {t : ℝ}
    (hx : x = 𝒮.projMap l i (𝒮.shadow w))
    (ht : -t = 𝒮.projTime k j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) w)) +
      𝒮.orbitTime w (-(m : ℤ)) - 𝒮.projTime l i (𝒮.shadow w))
    (hz : z ∈ 𝒮.projRect l i)
    (hbr : flowBracket P (𝒟.chartIdx l) (𝒟.center l) z x = z) :
    ∃ t_z : ℝ, |t_z - t| < 𝒟.τD / 80 ∧
      φ (-t_z) z ∈ 𝒮.projRect k j' ∧
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) (φ (-t) x) = φ (-t_z) z := by
  rcases hz with ⟨_, ⟨η, hη0, rfl⟩, hzeq⟩
  let ξ : TwoSidedMarkovSpace 𝒮.adj := spliceMarkov η w (hη0.trans hw0.symm)
  have hξ0 : ξ.1 0 = i := (spliceMarkov_apply_nonneg η w (hη0.trans hw0.symm) le_rfl).trans hη0
  have hξz : 𝒮.projMap l i (𝒮.shadow ξ) = z := by
    rw [← 𝒮.flowBracket_projMap hi hη0 hw0, hzeq, ← hx, hbr]
  let w' : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) w
  let ξ' : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) ξ
  have hw'0 : w'.1 0 = j' := by
    dsimp only [w']; rw [twoSidedMarkovShift_zpow_coe_apply, zero_add]; exact hwm
  have hξ'0 : ξ'.1 0 = j' := by
    dsimp only [ξ']; rw [twoSidedMarkovShift_zpow_coe_apply, zero_add]
    exact (spliceMarkov_apply_nonpos η w (hη0.trans hw0.symm) (by omega)).trans hwm
  have hspl' : spliceMarkov ξ' w' (hξ'0.trans hw'0.symm) = ξ' := by
    apply Subtype.ext; funext n
    by_cases hn : 0 ≤ n
    · exact spliceMarkov_apply_nonneg ξ' w' _ hn
    · rw [spliceMarkov_apply_nonpos ξ' w' _ (by omega)]
      dsimp only [w', ξ']
      rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply,
        spliceMarkov_apply_nonpos η w _ (by omega)]
  let u_z : ℝ := 𝒮.projTime k j' (𝒮.shadow ξ') + 𝒮.orbitTime ξ (-(m : ℤ)) -
    𝒮.projTime l i (𝒮.shadow ξ)
  let t_z : ℝ := -u_z
  have hφx : φ (-t) x = 𝒮.projMap k j' (𝒮.shadow w') := by
    rw [hx, ht]; exact flow_projTime_orbit 𝒮 hi hj' w (-(m : ℤ)) hw0 hw'0
  have hφz : φ (-t_z) z = 𝒮.projMap k j' (𝒮.shadow ξ') := by
    rw [show -t_z = u_z from neg_neg u_z, ← hξz]
    exact flow_projTime_orbit 𝒮 hi hj' ξ (-(m : ℤ)) hξ0 hξ'0
  refine ⟨t_z, ?_, ?_, ?_⟩
  · have habs : |t_z - t| = |u_z - (-t)| := by
      rw [show t_z - t = -(u_z - -t) by dsimp only [t_z]; ring, abs_neg]
    rw [habs, ht]
    exact projTime_orbit_drift_lt 𝒮 hi hj' hm (Or.inr rfl) hξ0 hw0 hξ'0 hw'0
  · rw [hφz]; exact ⟨𝒮.shadow ξ', ⟨ξ', hξ'0, rfl⟩, rfl⟩
  · rw [hφx, hφz, 𝒮.flowBracket_projMap hj' hξ'0 hw'0, hspl']

/-- Pullback of a stable fiber point `v ∈ 𝒮.projRect k j'` (`[φ (-t) x, v]_k = v`) along a
backward `m`-step witness `w` yields `u ∈ 𝒮.projRect l i` with `φ (-t_v) u = v`,
`|t_v - t| < 𝒟.τD / 80`, `[x, u]_l = u`, and `[u, x]_l = x`. -/
public theorem StepShadowCover.backward_pullback_stable_of_witness
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {i j' : Fin 𝒮.q}
    (hi : i ∈ 𝒮.midIdx l) (hj' : j' ∈ 𝒮.midIdx k) {m : ℕ} (hm : m ≤ 𝒮.nMax)
    {w : TwoSidedMarkovSpace 𝒮.adj} (hw0 : w.1 0 = i) (hwm : w.1 (-(m : ℤ)) = j')
    {x v : M} {t : ℝ}
    (hx : x = 𝒮.projMap l i (𝒮.shadow w))
    (ht : -t = 𝒮.projTime k j' (𝒮.shadow ((twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) w)) +
      𝒮.orbitTime w (-(m : ℤ)) - 𝒮.projTime l i (𝒮.shadow w))
    (hv : v ∈ 𝒮.projRect k j')
    (hbr : flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t) x) v = v) :
    ∃ u ∈ 𝒮.projRect l i, ∃ t_v : ℝ, |t_v - t| < 𝒟.τD / 80 ∧
      φ (-t_v) u = v ∧
      flowBracket P (𝒟.chartIdx l) (𝒟.center l) x u = u ∧
      flowBracket P (𝒟.chartIdx l) (𝒟.center l) u x = x := by
  rcases hv with ⟨_, ⟨η', hη'0, rfl⟩, hveq⟩
  let w' : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) w
  have hw'0 : w'.1 0 = j' := by
    dsimp only [w']; rw [twoSidedMarkovShift_zpow_coe_apply, zero_add]; exact hwm
  have hφx : φ (-t) x = 𝒮.projMap k j' (𝒮.shadow w') := by
    rw [hx, ht]; exact flow_projTime_orbit 𝒮 hi hj' w (-(m : ℤ)) hw0 hw'0
  let ζ' : TwoSidedMarkovSpace 𝒮.adj := spliceMarkov w' η' (hw'0.trans hη'0.symm)
  have hζ'0 : ζ'.1 0 = j' :=
    (spliceMarkov_apply_nonneg w' η' (hw'0.trans hη'0.symm) le_rfl).trans hw'0
  have hζ'v : 𝒮.projMap k j' (𝒮.shadow ζ') = v := by
    rw [← 𝒮.flowBracket_projMap hj' hw'0 hη'0, ← hφx, hveq, hbr]
  let ζ : TwoSidedMarkovSpace 𝒮.adj := (twoSidedMarkovShift 𝒮.adj ^ (m : ℤ)) ζ'
  have hshift_ζ : (twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) ζ = ζ' := by
    dsimp only [ζ]
    rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  have hζ_pos : ∀ n : ℤ, 0 ≤ n → ζ.1 n = w.1 n := fun n hn ↦ by
    dsimp only [ζ, w']
    rw [twoSidedMarkovShift_zpow_coe_apply, spliceMarkov_apply_nonneg w' η' _ (by omega),
      twoSidedMarkovShift_zpow_coe_apply]
    exact congrArg w.1 (by omega)
  have hζ0 : ζ.1 0 = i := (hζ_pos 0 le_rfl).trans hw0
  have hspl_wζ : spliceMarkov w ζ (hw0.trans hζ0.symm) = ζ := by
    apply Subtype.ext; funext n; by_cases hn : 0 ≤ n
    · exact (spliceMarkov_apply_nonneg w ζ _ hn).trans (hζ_pos n hn).symm
    · exact spliceMarkov_apply_nonpos w ζ _ (by omega)
  have hspl_ζw : spliceMarkov ζ w (hζ0.trans hw0.symm) = w := by
    apply Subtype.ext; funext n; by_cases hn : 0 ≤ n
    · exact (spliceMarkov_apply_nonneg ζ w _ hn).trans (hζ_pos n hn)
    · exact spliceMarkov_apply_nonpos ζ w _ (by omega)
  let u : M := 𝒮.projMap l i (𝒮.shadow ζ)
  let u_v : ℝ := 𝒮.projTime k j' (𝒮.shadow ζ') + 𝒮.orbitTime ζ (-(m : ℤ)) -
    𝒮.projTime l i (𝒮.shadow ζ)
  let t_v : ℝ := -u_v
  have hζ_m0 : ((twoSidedMarkovShift 𝒮.adj ^ (-(m : ℤ))) ζ).1 0 = j' := by
    rw [hshift_ζ]; exact hζ'0
  refine ⟨u, ⟨𝒮.shadow ζ, ⟨ζ, hζ0, rfl⟩, rfl⟩, t_v, ?_, ?_, ?_, ?_⟩
  · rw [show |t_v - t| = |u_v - (-t)| by
        rw [show t_v - t = -(u_v - -t) by dsimp only [t_v]; ring, abs_neg], ht]
    simpa only [hshift_ζ] using
      projTime_orbit_drift_lt 𝒮 hi hj' hm (Or.inr rfl) hζ0 hw0 hζ_m0 hw'0
  · rw [show -t_v = u_v from neg_neg u_v]; dsimp only [u, u_v]; rw [← hζ'v]
    simpa only [hshift_ζ] using flow_projTime_orbit 𝒮 hi hj' ζ (-(m : ℤ)) hζ0 hζ_m0
  · rw [hx]; dsimp only [u]; rw [𝒮.flowBracket_projMap hi hw0 hζ0, hspl_wζ]
  · rw [hx]; dsimp only [u]; rw [𝒮.flowBracket_projMap hi hζ0 hw0, hspl_ζw]

end PullbackPushforward

end Dynamics
