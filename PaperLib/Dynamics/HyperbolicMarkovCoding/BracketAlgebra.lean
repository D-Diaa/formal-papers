module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.LocalBracket

/-!
# Algebraic, Holonomy, and Continuity Properties of the Local Flow Bracket

Using `FlowBracketParams` and windowed exponential separation (`FlowProjection`), this module
establishes the canonical axioms of Bowen's local product structure
`[x, y] = flowBracket P a p x y`:

- `FlowBracketParams.eq_flowBracket_of_asymp`: uniqueness from forward/backward asymptoticity.
- `FlowBracketParams.flowBracket_self` and `FlowBracketParams.flowBracket_self_of_mem_transDisk`:
  `[x, x] = projToDisk a p x`, and `[x, x] = x` on `transDisk a p (P.rBox / 4)`.
- `FlowBracketParams.flowBracket_flow`: exact flow invariance `[φ τ₁ x, φ τ₂ y] = [x, y]`.
- `FlowBracketParams.flowBracket_left` and `FlowBracketParams.flowBracket_right`:
  exact bracket identities `[[x, y], z] = [x, z]` and `[x, [y, z]] = [x, z]`.
- `FlowBracketParams.projToDisk_flow_flowBracket`: exact holonomy equivariance
  `projToDisk b q (φ t [x, y]_{a,p}) = [φ t x, φ t y]_{b,q}` for `t ∈ [-1, 1]`.
- `FlowBracketParams.uniformContinuousOn_flowBracket` and
  `FlowBracketParams.continuousOn_flowBracket`: uniform continuity on
  `(Λ ∩ closedBall p ρBr)²`.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section BracketAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

private lemma bracket_exp_le
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ B.ρBr) (t : ℝ) :
    B.Cbexp * P.θ ^ ⌊t⌋₊ * d ≤ B.δSep / 8 := by
  have hθ1 : P.θ ^ ⌊t⌋₊ ≤ 1 := pow_le_one₀ P.θ_pos.le P.θ_lt_one.le
  have h2 : B.Cbexp * P.θ ^ ⌊t⌋₊ ≤ B.Lsp * B.Cbexp := by
    nlinarith [B.Cbexp_pos, B.Lsp_ge_one]
  exact (mul_le_mul h2 hd hd0 (mul_nonneg B.Lsp_pos.le B.Cbexp_pos.le)).trans B.ρBr_exp

private lemma bracket_exp_inner_le
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ B.ρBrInner) (t : ℝ) :
    B.Cbexp * P.θ ^ ⌊t⌋₊ * d ≤ B.δSep / 8 := by
  have hθ1 : P.θ ^ ⌊t⌋₊ ≤ 1 := pow_le_one₀ P.θ_pos.le P.θ_lt_one.le
  have h2 : B.Cbexp * P.θ ^ ⌊t⌋₊ ≤ B.Lsp * B.Cbexp := by
    nlinarith [B.Cbexp_pos, B.Lsp_ge_one]
  exact (mul_le_mul h2 hd hd0 (mul_nonneg B.Lsp_pos.le B.Cbexp_pos.le)).trans B.ρBrInner_holDist

/-- Uniqueness of the local flow bracket from forward/backward bounded asymptoticity on
`transDisk a p (P.rBox / 4)`. -/
public theorem FlowBracketParams.eq_flowBracket_of_asymp
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p x y w' : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxp : dist x p ≤ B.ρBr) (hyp : dist y p ≤ B.ρBr)
    (hw'Λ : w' ∈ Λ) (hw'D : w' ∈ transDisk h 𝒜 a p (P.rBox / 4))
    (hw'p : dist w' p ≤ B.δSep / 4)
    {s1 s2 : ℝ} (hs1 : |s1| ≤ B.δT / 2) (hs2 : |s2| ≤ B.δT / 2)
    (hfwd : ∀ t : ℝ, 0 ≤ t → dist (φ (t + s1) w') (φ t x) ≤ B.δSep / 4)
    (hbwd : ∀ t : ℝ, 0 ≤ t → dist (φ (-t + s2) w') (φ (-t) y) ≤ B.δSep / 4) :
    w' = flowBracket P a p x y := by
  let w := flowBracket P a p x y
  have hmem := B.bracket_mem hp ha hx hy hxp hyp
  obtain ⟨sPos, sNeg, hsPos, hsNeg, hPos, hNeg⟩ := B.bracket_asymp hp ha hx hy hxp hyp
  have hd_le : max (dist x p) (dist y p) ≤ B.ρBr := max_le hxp hyp
  have hsPos_le : |sPos| ≤ min (B.δT / 8) (1 / 8) :=
    hsPos.trans ((mul_le_mul_of_nonneg_left hd_le B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsNeg_le : |sNeg| ≤ min (B.δT / 8) (1 / 8) :=
    hsNeg.trans ((mul_le_mul_of_nonneg_left hd_le B.Cbshift_pos.le).trans B.ρBr_shift)
  have hwp : dist w p ≤ B.δSep / 8 := by
    have h1 : B.Cbr * max (dist x p) (dist y p) ≤ (1 + B.Cbr) * B.ρBr := by
      have : 0 ≤ B.ρBr := B.ρBr_pos.le
      nlinarith [B.Cbr_pos]
    exact hmem.2.2.2.trans (h1.trans B.ρBr_dist)
  have hPos_le : ∀ t : ℝ, 0 ≤ t →
      dist (φ (t + sPos) w) (φ t x) ≤ B.δSep / 8 := fun t ht ↦
    (hPos t ht).trans (bracket_exp_le B (le_trans dist_nonneg (le_max_left _ _)) hd_le t)
  have hNeg_le : ∀ t : ℝ, 0 ≤ t →
      dist (φ (-t + sNeg) w) (φ (-t) y) ≤ B.δSep / 8 := fun t ht ↦
    (hNeg t ht).trans (bracket_exp_le B (le_trans dist_nonneg (le_max_left _ _)) hd_le t)
  let σ₁ : ℤ → ℝ := fun k ↦ (k : ℝ)
  let σ₂ : ℤ → ℝ := fun k ↦
    if 0 < k then (k : ℝ) + (s1 - sPos) else if k = 0 then 0 else (k : ℝ) + (s2 - sNeg)
  have hdt : ∀ k : ℤ,
      |(σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)| ≤ P.rBox / (8 * max P.BCh 1) := by
    intro k
    rw [← B.δT_eq]
    by_cases hpos : 0 < k
    · have hpos1 : 0 < k + 1 := by omega
      simp only [σ₁, σ₂, hpos, hpos1, ↓reduceIte, Int.cast_add, Int.cast_one]
      ring_nf; rw [abs_zero]; exact B.δT_pos.le
    · by_cases h0 : k = 0
      · subst h0
        simp only [σ₁, σ₂, zero_add, zero_lt_one, lt_self_iff_false, ↓reduceIte,
          Int.cast_one, Int.cast_zero, sub_zero]
        have heq : 1 + (s1 - sPos) - 1 = s1 - sPos := by ring
        rw [heq]
        exact (abs_sub s1 sPos).trans (by linarith [hsPos_le.trans (min_le_left _ _), B.δT_pos])
      · by_cases hm1 : k = -1
        · subst hm1
          simp only [σ₁, σ₂, neg_add_cancel, lt_self_iff_false, ↓reduceIte,
            show ¬ ((0 : ℤ) < -1) by omega, show (-1 : ℤ) ≠ 0 by omega,
            Int.cast_zero, Int.cast_neg, Int.cast_one]
          have heq : 0 - (-1 + (s2 - sNeg)) - (0 - -1) = -(s2 - sNeg) := by ring
          rw [heq, abs_neg]
          exact (abs_sub s2 sNeg).trans (by linarith [hsNeg_le.trans (min_le_left _ _), B.δT_pos])
        · have hneg1 : ¬ (0 < k + 1) := by omega
          have hne1 : k + 1 ≠ 0 := by omega
          simp only [σ₁, σ₂, hpos, h0, hneg1, hne1, ↓reduceIte, Int.cast_add, Int.cast_one]
          ring_nf; rw [abs_zero]; exact B.δT_pos.le
  have hclose : ∀ k : ℤ, dist (φ (σ₂ k) w') (φ (σ₁ k) w) ≤
      min (min (𝒜.δAt / 4) (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)))
        (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1)) := by
    intro k
    rw [← B.δSep_eq]
    by_cases hpos : 0 < k
    · simp only [σ₁, σ₂, hpos, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      let t : ℝ := (k : ℝ) - sPos
      have ht : 0 ≤ t := by
        have hs : sPos ≤ 1 / 8 := (le_abs_self sPos).trans (hsPos_le.trans (min_le_right _ _))
        dsimp only [t]; linarith
      have ht1 : (k : ℝ) + (s1 - sPos) = t + s1 := by dsimp only [t]; ring
      have ht2 : (k : ℝ) = t + sPos := by dsimp only [t]; ring
      rw [ht1, ht2]
      calc dist (φ (t + s1) w') (φ (t + sPos) w)
          ≤ dist (φ (t + s1) w') (φ t x) + dist (φ t x) (φ (t + sPos) w) :=
            dist_triangle _ _ _
        _ ≤ B.δSep / 4 + B.δSep / 8 := by
            rw [dist_comm (φ t x)]; linarith [hfwd t ht, hPos_le t ht]
        _ ≤ B.δSep := by linarith [B.δSep_pos]
    · by_cases h0 : k = 0
      · subst h0
        simp only [σ₁, σ₂, lt_self_iff_false, ↓reduceIte, Int.cast_zero, h.1.zero_apply]
        calc dist w' w ≤ dist w' p + dist p w := dist_triangle _ _ _
          _ ≤ B.δSep / 4 + B.δSep / 8 := by rw [dist_comm p w]; linarith
          _ ≤ B.δSep := by linarith [B.δSep_pos]
      · simp only [σ₁, σ₂, hpos, h0, ↓reduceIte]
        have hkm1 : k ≤ -1 := by omega
        have hk1 : (1 : ℝ) ≤ -(k : ℝ) := by
          have : (k : ℝ) ≤ -1 := by exact_mod_cast hkm1
          linarith
        let t : ℝ := -(k : ℝ) + sNeg
        have ht : 0 ≤ t := by
          have hs : -sNeg ≤ 1 / 8 := (neg_le_abs sNeg).trans (hsNeg_le.trans (min_le_right _ _))
          dsimp only [t]; linarith
        have ht1 : (k : ℝ) + (s2 - sNeg) = -t + s2 := by dsimp only [t]; ring
        have ht2 : (k : ℝ) = -t + sNeg := by dsimp only [t]; ring
        rw [ht1, ht2]
        calc dist (φ (-t + s2) w') (φ (-t + sNeg) w)
            ≤ dist (φ (-t + s2) w') (φ (-t) y) + dist (φ (-t) y) (φ (-t + sNeg) w) :=
              dist_triangle _ _ _
          _ ≤ B.δSep / 4 + B.δSep / 8 := by
              rw [dist_comm (φ (-t) y)]; linarith [hbwd t ht, hNeg_le t ht]
          _ ≤ B.δSep := by linarith [B.δSep_pos]
  exact (eq_on_disk_of_shadow_all_time P hp ha hmem.1 hw'Λ hmem.2.1 hw'D
    (by simp [σ₁]) (by simp [σ₂]) (fun k ↦ by simp [σ₁]) hdt hclose).symm

/-- Self-bracket equals transverse projection: `[x, x]_{a,p} = projToDisk a p x`. -/
public theorem FlowBracketParams.flowBracket_self
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p x : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hxp : dist x p ≤ B.ρBr) :
    flowBracket P a p x x = projToDisk h 𝒜 P.rBox a p x := by
  have hp_in : p ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp_mid : p ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hp_in
  have hp_src : p ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hp_mid
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hself0 : diskCoord h 𝒜 P.rBox a p p = 0 ∧ timeToDisk h 𝒜 P.rBox a p p = 0 := by
    have hpr := projToDisk_flow_flowBox P hp ha (v := 0) (map_zero _)
      (by rw [norm_zero]; positivity [P.rBox_pos]) (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [flowBox_zero h 𝒜 hp_src, h.1.zero_apply, neg_zero] at hpr
    exact ⟨hpr.1, hpr.2.1⟩
  have hx_ball :
      x ∈ Metric.ball p (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq, Metric.mem_ball]
    exact hxp.trans_lt (B.ρBr_δProj.trans_lt (by linarith [B.δProj_pos]))
  have hp_ball :
      p ∈ Metric.ball p (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq]; exact Metric.mem_ball_self B.δProj_pos
  have hΩ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le ha hx_ball
  have hfp := (flowBoxDomain_props P hp ha).1 x hΩ
  have hlip := projToDisk_lipschitz_on_ball P hp ha hx_ball hp_ball
  rw [hself0.1, hself0.2, sub_zero, sub_zero] at hlip
  let s : ℝ := timeToDisk h 𝒜 P.rBox a p x
  let w' : M := projToDisk h 𝒜 P.rBox a p x
  have hs_le : |s| ≤ min (B.δT / 8) (P.rBox / 8) :=
    hlip.2.1.trans
      ((mul_le_mul_of_nonneg_left hxp (by positivity [P.BCh_pos, 𝒜.cDist_pos])).trans
        B.ρBr_projTime)
  have hu_le : ‖diskCoord h 𝒜 P.rBox a p x‖ ≤ P.rBox / 8 :=
    (hlip.1.trans
      ((mul_le_mul_of_nonneg_left hxp (by positivity [P.BCh_pos, 𝒜.cDist_pos])).trans
        B.ρBr_projTime)).trans (min_le_right _ _)
  have hw'Λ : w' ∈ Λ := by
    rw [show w' = φ s x from hfp.2.2.2.symm]
    exact h.mem_of_flow s hx
  have hw'D : w' ∈ transDisk h 𝒜 a p (P.rBox / 4) :=
    (mem_transDisk_iff_flowBox h 𝒜 hp hp_src).mpr
      ⟨diskCoord h 𝒜 P.rBox a p x, hfp.1, hu_le.trans (by linarith [P.rBox_pos]), rfl⟩
  have hw'p : dist w' p ≤ B.δSep / 4 := by
    have hch : 𝒜.chart a w' = 𝒜.chart a p + diskCoord h 𝒜 P.rBox a p x := by
      dsimp only [w']
      rw [projToDisk_eq, flowBox_of_timeForm_zero h 𝒜 hp hp_src hfp.1]
      exact (𝒜.chart a).right_inv (𝒜.closedBall_two_sub_target a
        (𝒜.add_mem_mid_of_inner hp_in (hfp.2.1.le.trans P.rBox_le_rCh)))
    have hd : dist w' p ≤ 𝒜.CNorm * ‖diskCoord h 𝒜 P.rBox a p x‖ := by
      have hb := (𝒜.dist_bounds_pts hfp.2.2.1 hp_mid).2
      rwa [hch, add_sub_cancel_left] at hb
    calc dist w' p ≤ 𝒜.CNorm * ((2 * P.BCh / 𝒜.cDist) * dist x p) :=
          hd.trans (mul_le_mul_of_nonneg_left hlip.1 hCNorm_pos.le)
      _ = (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist x p := by ring
      _ ≤ (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * B.ρBr :=
          mul_le_mul_of_nonneg_left hxp (by positivity [hCNorm_pos, P.BCh_pos, 𝒜.cDist_pos])
      _ ≤ B.δSep / 8 := B.ρBr_projDist
      _ ≤ B.δSep / 4 := by linarith [B.δSep_pos]
  have h1 : w' = flowBracket P a p x x := B.eq_flowBracket_of_asymp hp ha hx hx hxp hxp
    hw'Λ hw'D hw'p (s1 := -s) (s2 := -s)
    (by rw [abs_neg]; exact (hs_le.trans (min_le_left _ _)).trans (by linarith [B.δT_pos]))
    (by rw [abs_neg]; exact (hs_le.trans (min_le_left _ _)).trans (by linarith [B.δT_pos]))
    (fun t _ ↦ by
      rw [show w' = φ s x from hfp.2.2.2.symm, ← h.1.add_apply,
        show t + -s + s = t by ring, dist_self]
      positivity [B.δSep_pos])
    (fun t _ ↦ by
      rw [show w' = φ s x from hfp.2.2.2.symm, ← h.1.add_apply,
        show -t + -s + s = -t by ring, dist_self]
      positivity [B.δSep_pos])
  exact h1.symm

/-- On the transverse disk `transDisk a p (P.rBox / 4)`, `[x, x]_{a,p} = x`. -/
public theorem FlowBracketParams.flowBracket_self_of_mem_transDisk
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p x : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hxD : x ∈ transDisk h 𝒜 a p (P.rBox / 4)) (hxp : dist x p ≤ B.ρBr) :
    flowBracket P a p x x = x := by
  have hp_src : p ∈ (𝒜.chart a).source :=
    𝒜.midSet_sub_source a (𝒜.innerSet_sub_midSet a (ha (Metric.mem_ball_self 𝒜.δAt_pos)))
  obtain ⟨v, hv0, hvn, rfl⟩ := (mem_transDisk_iff_flowBox h 𝒜 hp hp_src).mp hxD
  rw [B.flowBracket_self hp ha hx hxp]
  have hpr := (projToDisk_flow_flowBox P hp ha hv0 hvn (s := 0)
    (by rw [abs_zero]; positivity [P.rBox_pos])).2.2
  rwa [h.1.zero_apply] at hpr

/-- Exact local flow invariance of the bracket: `[φ τ₁ x, φ τ₂ y]_{a,p} = [x, y]_{a,p}`. -/
public theorem FlowBracketParams.flowBracket_flow
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p x y : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hxp : dist x p ≤ B.ρBr / 2) (hyp : dist y p ≤ B.ρBr / 2)
    {τ₁ τ₂ : ℝ} (hτ₁ : |τ₁| ≤ B.τBr) (hτ₂ : |τ₂| ≤ B.τBr) :
    flowBracket P a p (φ τ₁ x) (φ τ₂ y) = flowBracket P a p x y := by
  have hxp' : dist (φ τ₁ x) p ≤ B.ρBr := by
    calc dist (φ τ₁ x) p ≤ dist (φ τ₁ x) x + dist x p := dist_triangle _ _ _
      _ ≤ B.Ltm * |τ₁| + B.ρBr / 2 := by
          have h1 := B.flow_time_lip x hx τ₁ 0
          rw [h.1.zero_apply, sub_zero] at h1; linarith
      _ ≤ B.Ltm * B.τBr + B.ρBr / 2 := by nlinarith [B.Ltm_pos]
      _ ≤ B.ρBr := by linarith [B.τBr_move]
  have hyp' : dist (φ τ₂ y) p ≤ B.ρBr := by
    calc dist (φ τ₂ y) p ≤ dist (φ τ₂ y) y + dist y p := dist_triangle _ _ _
      _ ≤ B.Ltm * |τ₂| + B.ρBr / 2 := by
          have h1 := B.flow_time_lip y hy τ₂ 0
          rw [h.1.zero_apply, sub_zero] at h1; linarith
      _ ≤ B.Ltm * B.τBr + B.ρBr / 2 := by nlinarith [B.Ltm_pos]
      _ ≤ B.ρBr := by linarith [B.τBr_move]
  have hxp0 : dist x p ≤ B.ρBr := hxp.trans (half_le_self B.ρBr_pos.le)
  have hyp0 : dist y p ≤ B.ρBr := hyp.trans (half_le_self B.ρBr_pos.le)
  have hmem := B.bracket_mem hp ha hx hy hxp0 hyp0
  obtain ⟨sPos, sNeg, hsPos, hsNeg, hPos, hNeg⟩ := B.bracket_asymp hp ha hx hy hxp0 hyp0
  have hd_le : max (dist x p) (dist y p) ≤ B.ρBr := max_le hxp0 hyp0
  have hsPos_le : |sPos| ≤ min (B.δT / 8) (1 / 8) :=
    hsPos.trans ((mul_le_mul_of_nonneg_left hd_le B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsNeg_le : |sNeg| ≤ min (B.δT / 8) (1 / 8) :=
    hsNeg.trans ((mul_le_mul_of_nonneg_left hd_le B.Cbshift_pos.le).trans B.ρBr_shift)
  have hwp : dist (flowBracket P a p x y) p ≤ B.δSep / 4 := by
    have h1 : B.Cbr * max (dist x p) (dist y p) ≤ (1 + B.Cbr) * B.ρBr := by
      have : 0 ≤ B.ρBr := B.ρBr_pos.le
      nlinarith [B.Cbr_pos]
    exact hmem.2.2.2.trans (h1.trans (B.ρBr_dist.trans (by linarith [B.δSep_pos])))
  have hτ₁_le : |τ₁| ≤ min (B.δT / 8) (1 / 8) := hτ₁.trans B.τBr_shift
  have hτ₂_le : |τ₂| ≤ min (B.δT / 8) (1 / 8) := hτ₂.trans B.τBr_shift
  have heq : flowBracket P a p x y = flowBracket P a p (φ τ₁ x) (φ τ₂ y) :=
    B.eq_flowBracket_of_asymp hp ha (h.mem_of_flow τ₁ hx) (h.mem_of_flow τ₂ hy) hxp' hyp'
      hmem.1 hmem.2.1 hwp (s1 := sPos + τ₁) (s2 := sNeg + τ₂)
      ((abs_add_le sPos τ₁).trans (by
        linarith [hsPos_le.trans (min_le_left _ _), hτ₁_le.trans (min_le_left _ _), B.δT_pos]))
      ((abs_add_le sNeg τ₂).trans (by
        linarith [hsNeg_le.trans (min_le_left _ _), hτ₂_le.trans (min_le_left _ _), B.δT_pos]))
      (fun t ht ↦ by
        rw [← h.1.add_apply, show t + (sPos + τ₁) = (t + τ₁) + sPos by ring]
        by_cases hnn : 0 ≤ t + τ₁
        · exact (hPos (t + τ₁) hnn).trans
            ((bracket_exp_le B (le_trans dist_nonneg (le_max_left _ _)) hd_le (t + τ₁)).trans
              (by linarith [B.δSep_pos]))
        · have hicc : t + τ₁ ∈ Set.Icc (-1 : ℝ) 1 := by
            have hτ1' : -(1 / 8 : ℝ) ≤ τ₁ := by
              have := (abs_le.mp (hτ₁_le.trans (min_le_right _ _))).1; linarith
            exact ⟨by linarith, by linarith⟩
          rw [h.1.add_apply,
            show φ (t + τ₁) x = φ (t + τ₁) (φ 0 x) by rw [h.1.zero_apply]]
          have hlip := B.flow_space_lip (t + τ₁) hicc _ (h.mem_of_flow sPos hmem.1) _
            (h.mem_of_flow 0 hx)
          have h0 := hPos 0 le_rfl
          simp only [zero_add, Nat.floor_zero, pow_zero, mul_one] at h0
          calc dist (φ (t + τ₁) (φ sPos (flowBracket P a p x y))) (φ (t + τ₁) (φ 0 x))
              ≤ B.Lsp * (B.Cbexp * max (dist x p) (dist y p)) :=
                hlip.trans (mul_le_mul_of_nonneg_left h0 B.Lsp_pos.le)
            _ ≤ B.Lsp * B.Cbexp * B.ρBr := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hd_le B.Cbexp_pos.le) B.Lsp_pos.le
            _ ≤ B.δSep / 4 := B.ρBr_exp.trans (by linarith [B.δSep_pos]))
      (fun t ht ↦ by
        rw [← h.1.add_apply, show -t + (sNeg + τ₂) = -(t - τ₂) + sNeg by ring,
          show -t + τ₂ = -(t - τ₂) by ring]
        by_cases hnn : 0 ≤ t - τ₂
        · exact (hNeg (t - τ₂) hnn).trans
            ((bracket_exp_le B (le_trans dist_nonneg (le_max_left _ _)) hd_le (t - τ₂)).trans
              (by linarith [B.δSep_pos]))
        · have hicc : -(t - τ₂) ∈ Set.Icc (-1 : ℝ) 1 := by
            have hτ2' : τ₂ ≤ (1 / 8 : ℝ) :=
              (abs_le.mp (hτ₂_le.trans (min_le_right _ _))).2
            exact ⟨by linarith, by linarith⟩
          rw [h.1.add_apply,
            show φ (-(t - τ₂)) y = φ (-(t - τ₂)) (φ (-0) y) by
              rw [neg_zero, h.1.zero_apply]]
          have hlip := B.flow_space_lip (-(t - τ₂)) hicc _ (h.mem_of_flow sNeg hmem.1) _
            (h.mem_of_flow (-0) hy)
          have h0 := hNeg 0 le_rfl
          simp only [neg_zero, zero_add, Nat.floor_zero, pow_zero, mul_one] at h0
          rw [neg_zero] at hlip ⊢
          calc dist (φ (-(t - τ₂)) (φ sNeg (flowBracket P a p x y)))
                (φ (-(t - τ₂)) (φ 0 y))
              ≤ B.Lsp * (B.Cbexp * max (dist x p) (dist y p)) :=
                hlip.trans (mul_le_mul_of_nonneg_left h0 B.Lsp_pos.le)
            _ ≤ B.Lsp * B.Cbexp * B.ρBr := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hd_le B.Cbexp_pos.le) B.Lsp_pos.le
            _ ≤ B.δSep / 4 := B.ρBr_exp.trans (by linarith [B.δSep_pos]))
  exact heq.symm

/-- Left bracket identity: `[[x, y], z] = [x, z]` on `closedBall p ρBrInner ∩ Λ`. -/
public theorem FlowBracketParams.flowBracket_left
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p x y z : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hz : z ∈ Λ)
    (hxp : dist x p ≤ B.ρBrInner) (hyp : dist y p ≤ B.ρBrInner)
    (hzp : dist z p ≤ B.ρBrInner) :
    flowBracket P a p (flowBracket P a p x y) z = flowBracket P a p x z := by
  have hxp0 : dist x p ≤ B.ρBr := hxp.trans B.ρBrInner_le
  have hyp0 : dist y p ≤ B.ρBr := hyp.trans B.ρBrInner_le
  have hzp0 : dist z p ≤ B.ρBr := hzp.trans B.ρBrInner_le
  let u := flowBracket P a p x y
  let w := flowBracket P a p x z
  have hu_mem := B.bracket_mem hp ha hx hy hxp0 hyp0
  have hw_mem := B.bracket_mem hp ha hx hz hxp0 hzp0
  have hup : dist u p ≤ B.ρBr :=
    hu_mem.2.2.2.trans ((mul_le_mul_of_nonneg_left (max_le hxp hyp) B.Cbr_pos.le).trans
      B.ρBrInner_br)
  have hwp : dist w p ≤ B.δSep / 4 := by
    have h1 : B.Cbr * max (dist x p) (dist z p) ≤ (1 + B.Cbr) * B.ρBr := by
      have : 0 ≤ B.ρBr := B.ρBr_pos.le
      nlinarith [B.Cbr_pos, max_le hxp0 hzp0]
    exact hw_mem.2.2.2.trans (h1.trans (B.ρBr_dist.trans (by linarith [B.δSep_pos])))
  obtain ⟨sPosU, _, hsPosU, _, hPosU, _⟩ := B.bracket_asymp hp ha hx hy hxp0 hyp0
  obtain ⟨sPosW, sNegW, hsPosW, hsNegW, hPosW, hNegW⟩ := B.bracket_asymp hp ha hx hz hxp0 hzp0
  have hsPosU_le : |sPosU| ≤ min (B.δT / 8) (1 / 8) :=
    hsPosU.trans
      ((mul_le_mul_of_nonneg_left (max_le hxp0 hyp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsPosW_le : |sPosW| ≤ min (B.δT / 8) (1 / 8) :=
    hsPosW.trans
      ((mul_le_mul_of_nonneg_left (max_le hxp0 hzp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsNegW_le : |sNegW| ≤ min (B.δT / 8) (1 / 8) :=
    hsNegW.trans
      ((mul_le_mul_of_nonneg_left (max_le hxp0 hzp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have heq : w = flowBracket P a p u z :=
    B.eq_flowBracket_of_asymp hp ha hu_mem.1 hz hup hzp0 hw_mem.1 hw_mem.2.1 hwp
      (s1 := sPosW - sPosU) (s2 := sNegW)
      ((abs_sub sPosW sPosU).trans (by
        linarith [hsPosW_le.trans (min_le_left _ _), hsPosU_le.trans (min_le_left _ _), B.δT_pos]))
      ((hsNegW_le.trans (min_le_left _ _)).trans (by linarith [B.δT_pos]))
      (fun t ht ↦ by
        by_cases hnn : 0 ≤ t - sPosU
        · have h1 : dist (φ ((t - sPosU) + sPosW) w) (φ (t - sPosU) x) ≤ B.δSep / 8 :=
            (hPosW (t - sPosU) hnn).trans (bracket_exp_inner_le B
              (le_trans dist_nonneg (le_max_left _ _)) (max_le hxp hzp) (t - sPosU))
          have h2 : dist (φ ((t - sPosU) + sPosU) u) (φ (t - sPosU) x) ≤ B.δSep / 8 :=
            (hPosU (t - sPosU) hnn).trans (bracket_exp_inner_le B
              (le_trans dist_nonneg (le_max_left _ _)) (max_le hxp hyp) (t - sPosU))
          have ht1 : φ (t + (sPosW - sPosU)) w = φ ((t - sPosU) + sPosW) w := by
            rw [show t + (sPosW - sPosU) = (t - sPosU) + sPosW by ring]
          have ht2 : φ t u = φ ((t - sPosU) + sPosU) u :=
            congrArg (fun τ ↦ φ τ u) (by ring)
          rw [ht1, ht2]
          calc dist (φ ((t - sPosU) + sPosW) w) (φ ((t - sPosU) + sPosU) u)
              ≤ dist (φ ((t - sPosU) + sPosW) w) (φ (t - sPosU) x) +
                dist (φ (t - sPosU) x) (φ ((t - sPosU) + sPosU) u) := dist_triangle _ _ _
            _ ≤ B.δSep / 8 + B.δSep / 8 := by rw [dist_comm (φ (t - sPosU) x)]; linarith
            _ = B.δSep / 4 := by ring
        · have hicc : t - sPosU ∈ Set.Icc (-1 : ℝ) 1 := by
            have hs : sPosU ≤ 1 / 8 :=
              (le_abs_self sPosU).trans (hsPosU_le.trans (min_le_right _ _))
            exact ⟨by linarith, by linarith⟩
          rw [show t + (sPosW - sPosU) = (t - sPosU) + sPosW by ring, h.1.add_apply,
            show φ t u = φ (t - sPosU) (φ sPosU u) by rw [← h.1.add_apply, sub_add_cancel]]
          have hlip := B.flow_space_lip (t - sPosU) hicc _ (h.mem_of_flow sPosW hw_mem.1) _
            (h.mem_of_flow sPosU hu_mem.1)
          have h0W := hPosW 0 le_rfl
          have h0U := hPosU 0 le_rfl
          simp only [zero_add, h.1.zero_apply, Nat.floor_zero, pow_zero, mul_one] at h0W h0U
          have h0 : dist (φ sPosW w) (φ sPosU u) ≤ 2 * (B.Cbexp * B.ρBrInner) := by
            calc dist (φ sPosW w) (φ sPosU u)
                ≤ dist (φ sPosW w) x + dist x (φ sPosU u) := dist_triangle _ _ _
              _ ≤ B.Cbexp * max (dist x p) (dist z p) + B.Cbexp * max (dist x p) (dist y p) := by
                  rw [dist_comm x]; linarith
              _ ≤ B.Cbexp * B.ρBrInner + B.Cbexp * B.ρBrInner := by
                  have := max_le hxp hzp; have := max_le hxp hyp; nlinarith [B.Cbexp_pos]
              _ = 2 * (B.Cbexp * B.ρBrInner) := by ring
          calc dist (φ (t - sPosU) (φ sPosW w)) (φ (t - sPosU) (φ sPosU u))
              ≤ B.Lsp * (2 * (B.Cbexp * B.ρBrInner)) :=
                hlip.trans (mul_le_mul_of_nonneg_left h0 B.Lsp_pos.le)
            _ = 2 * (B.Lsp * B.Cbexp * B.ρBrInner) := by ring
            _ ≤ B.δSep / 4 := by linarith [B.ρBrInner_holDist])
      (fun t ht ↦
        (hNegW t ht).trans ((bracket_exp_inner_le B
          (le_trans dist_nonneg (le_max_left _ _)) (max_le hxp hzp) t).trans
          (by linarith [B.δSep_pos])))
  exact heq.symm

/-- Right bracket identity: `[x, [y, z]] = [x, z]` on `closedBall p ρBrInner ∩ Λ`. -/
public theorem FlowBracketParams.flowBracket_right
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p x y z : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hz : z ∈ Λ)
    (hxp : dist x p ≤ B.ρBrInner) (hyp : dist y p ≤ B.ρBrInner)
    (hzp : dist z p ≤ B.ρBrInner) :
    flowBracket P a p x (flowBracket P a p y z) = flowBracket P a p x z := by
  have hxp0 : dist x p ≤ B.ρBr := hxp.trans B.ρBrInner_le
  have hyp0 : dist y p ≤ B.ρBr := hyp.trans B.ρBrInner_le
  have hzp0 : dist z p ≤ B.ρBr := hzp.trans B.ρBrInner_le
  let u := flowBracket P a p y z
  let w := flowBracket P a p x z
  have hu_mem := B.bracket_mem hp ha hy hz hyp0 hzp0
  have hw_mem := B.bracket_mem hp ha hx hz hxp0 hzp0
  have hup : dist u p ≤ B.ρBr :=
    hu_mem.2.2.2.trans ((mul_le_mul_of_nonneg_left (max_le hyp hzp) B.Cbr_pos.le).trans
      B.ρBrInner_br)
  have hwp : dist w p ≤ B.δSep / 4 := by
    have h1 : B.Cbr * max (dist x p) (dist z p) ≤ (1 + B.Cbr) * B.ρBr := by
      have : 0 ≤ B.ρBr := B.ρBr_pos.le
      nlinarith [B.Cbr_pos, max_le hxp0 hzp0]
    exact hw_mem.2.2.2.trans (h1.trans (B.ρBr_dist.trans (by linarith [B.δSep_pos])))
  obtain ⟨_, sNegU, _, hsNegU, _, hNegU⟩ := B.bracket_asymp hp ha hy hz hyp0 hzp0
  obtain ⟨sPosW, sNegW, hsPosW, hsNegW, hPosW, hNegW⟩ := B.bracket_asymp hp ha hx hz hxp0 hzp0
  have hsNegU_le : |sNegU| ≤ min (B.δT / 8) (1 / 8) :=
    hsNegU.trans
      ((mul_le_mul_of_nonneg_left (max_le hyp0 hzp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsPosW_le : |sPosW| ≤ min (B.δT / 8) (1 / 8) :=
    hsPosW.trans
      ((mul_le_mul_of_nonneg_left (max_le hxp0 hzp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsNegW_le : |sNegW| ≤ min (B.δT / 8) (1 / 8) :=
    hsNegW.trans
      ((mul_le_mul_of_nonneg_left (max_le hxp0 hzp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have heq : w = flowBracket P a p x u :=
    B.eq_flowBracket_of_asymp hp ha hx hu_mem.1 hxp0 hup hw_mem.1 hw_mem.2.1 hwp
      (s1 := sPosW) (s2 := sNegW - sNegU)
      ((hsPosW_le.trans (min_le_left _ _)).trans (by linarith [B.δT_pos]))
      ((abs_sub sNegW sNegU).trans (by
        linarith [hsNegW_le.trans (min_le_left _ _), hsNegU_le.trans (min_le_left _ _), B.δT_pos]))
      (fun t ht ↦
        (hPosW t ht).trans ((bracket_exp_inner_le B
          (le_trans dist_nonneg (le_max_left _ _)) (max_le hxp hzp) t).trans
          (by linarith [B.δSep_pos])))
      (fun t ht ↦ by
        by_cases hnn : 0 ≤ t + sNegU
        · have h1 : dist (φ (-(t + sNegU) + sNegW) w) (φ (-(t + sNegU)) z) ≤ B.δSep / 8 :=
            (hNegW (t + sNegU) hnn).trans (bracket_exp_inner_le B
              (le_trans dist_nonneg (le_max_left _ _)) (max_le hxp hzp) (t + sNegU))
          have h2 : dist (φ (-(t + sNegU) + sNegU) u) (φ (-(t + sNegU)) z) ≤ B.δSep / 8 :=
            (hNegU (t + sNegU) hnn).trans (bracket_exp_inner_le B
              (le_trans dist_nonneg (le_max_left _ _)) (max_le hyp hzp) (t + sNegU))
          have ht1 : φ (-t + (sNegW - sNegU)) w = φ (-(t + sNegU) + sNegW) w := by
            rw [show -t + (sNegW - sNegU) = -(t + sNegU) + sNegW by ring]
          have ht2 : φ (-t) u = φ (-(t + sNegU) + sNegU) u :=
            congrArg (fun τ ↦ φ τ u) (by ring)
          rw [ht1, ht2]
          calc dist (φ (-(t + sNegU) + sNegW) w) (φ (-(t + sNegU) + sNegU) u)
              ≤ dist (φ (-(t + sNegU) + sNegW) w) (φ (-(t + sNegU)) z) +
                dist (φ (-(t + sNegU)) z) (φ (-(t + sNegU) + sNegU) u) := dist_triangle _ _ _
            _ ≤ B.δSep / 8 + B.δSep / 8 := by rw [dist_comm (φ (-(t + sNegU)) z)]; linarith
            _ = B.δSep / 4 := by ring
        · have hicc : -(t + sNegU) ∈ Set.Icc (-1 : ℝ) 1 := by
            have hs : -sNegU ≤ 1 / 8 :=
              (neg_le_abs sNegU).trans (hsNegU_le.trans (min_le_right _ _))
            exact ⟨by linarith, by linarith⟩
          rw [show -t + (sNegW - sNegU) = -(t + sNegU) + sNegW by ring, h.1.add_apply,
            show φ (-t) u = φ (-(t + sNegU)) (φ sNegU u) by
              rw [← h.1.add_apply, show -(t + sNegU) + sNegU = -t by ring]]
          have hlip := B.flow_space_lip (-(t + sNegU)) hicc _ (h.mem_of_flow sNegW hw_mem.1) _
            (h.mem_of_flow sNegU hu_mem.1)
          have h0W := hNegW 0 le_rfl
          have h0U := hNegU 0 le_rfl
          simp only [neg_zero, zero_add, h.1.zero_apply, Nat.floor_zero, pow_zero,
            mul_one] at h0W h0U
          have h0 : dist (φ sNegW w) (φ sNegU u) ≤ 2 * (B.Cbexp * B.ρBrInner) := by
            calc dist (φ sNegW w) (φ sNegU u)
                ≤ dist (φ sNegW w) z + dist z (φ sNegU u) := dist_triangle _ _ _
              _ ≤ B.Cbexp * max (dist x p) (dist z p) + B.Cbexp * max (dist y p) (dist z p) := by
                  rw [dist_comm z]; linarith
              _ ≤ B.Cbexp * B.ρBrInner + B.Cbexp * B.ρBrInner := by
                  have := max_le hxp hzp; have := max_le hyp hzp; nlinarith [B.Cbexp_pos]
              _ = 2 * (B.Cbexp * B.ρBrInner) := by ring
          calc dist (φ (-(t + sNegU)) (φ sNegW w)) (φ (-(t + sNegU)) (φ sNegU u))
              ≤ B.Lsp * (2 * (B.Cbexp * B.ρBrInner)) :=
                hlip.trans (mul_le_mul_of_nonneg_left h0 B.Lsp_pos.le)
            _ = 2 * (B.Lsp * B.Cbexp * B.ρBrInner) := by ring
            _ ≤ B.δSep / 4 := by linarith [B.ρBrInner_holDist])
  exact heq.symm

/-- Holonomy equivariance of the local flow bracket over times `t ∈ [-1, 1]`. -/
public theorem FlowBracketParams.projToDisk_flow_flowBracket
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a b : Fin 𝒜.L} {p q x y : M} {t : ℝ}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hq : q ∈ Λ) (hb : Metric.ball q 𝒜.δAt ⊆ 𝒜.innerSet b)
    (hx : x ∈ Λ) (hy : y ∈ Λ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hxp : dist x p ≤ B.ρBrInner) (hyp : dist y p ≤ B.ρBrInner)
    (hφxq : dist (φ t x) q ≤ B.ρBrInner) :
    φ t (flowBracket P a p x y) ∈ Metric.ball q B.δProj ∧
    dist (φ t (flowBracket P a p x y)) q ≤ B.ρBr / 2 ∧
    projToDisk h 𝒜 P.rBox b q (φ t (flowBracket P a p x y)) =
      flowBracket P b q (φ t x) (φ t y) := by
  have hq_in : q ∈ 𝒜.innerSet b := hb (Metric.mem_ball_self 𝒜.δAt_pos)
  have hq_mid : q ∈ 𝒜.midSet b := 𝒜.innerSet_sub_midSet b hq_in
  have hq_src : q ∈ (𝒜.chart b).source := 𝒜.midSet_sub_source b hq_mid
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hxp0 : dist x p ≤ B.ρBr := hxp.trans B.ρBrInner_le
  have hyp0 : dist y p ≤ B.ρBr := hyp.trans B.ρBrInner_le
  let w := flowBracket P a p x y
  have hmem := B.bracket_mem hp ha hx hy hxp0 hyp0
  obtain ⟨sPos, sNeg, hsPos, hsNeg, hPos, hNeg⟩ := B.bracket_asymp hp ha hx hy hxp0 hyp0
  have hd_le : max (dist x p) (dist y p) ≤ B.ρBrInner := max_le hxp hyp
  have hsPos_le : |sPos| ≤ min (B.δT / 8) (1 / 8) :=
    hsPos.trans ((mul_le_mul_of_nonneg_left (max_le hxp0 hyp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsNeg_le : |sNeg| ≤ min (B.δT / 8) (1 / 8) :=
    hsNeg.trans ((mul_le_mul_of_nonneg_left (max_le hxp0 hyp0) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hφwq : dist (φ t w) q ≤ min (B.δProj / 2) (B.ρBr / 2) := by
    have hwx : dist w x ≤ (B.Cbr + 1) * B.ρBrInner := by
      calc dist w x ≤ dist w p + dist p x := dist_triangle _ _ _
        _ ≤ B.Cbr * B.ρBrInner + B.ρBrInner := by
            rw [dist_comm p x]
            have h1 := hmem.2.2.2.trans (mul_le_mul_of_nonneg_left hd_le B.Cbr_pos.le)
            linarith
        _ = (B.Cbr + 1) * B.ρBrInner := by ring
    calc dist (φ t w) q ≤ dist (φ t w) (φ t x) + dist (φ t x) q := dist_triangle _ _ _
      _ ≤ B.Lsp * dist w x + B.ρBrInner := by linarith [B.flow_space_lip t ht w hmem.1 x hx]
      _ ≤ B.Lsp * ((B.Cbr + 1) * B.ρBrInner) + B.ρBrInner := by nlinarith [B.Lsp_pos]
      _ ≤ (2 * B.Lsp * (B.Cbr + 1) + 1) * B.ρBrInner := by
          have : 0 ≤ B.Lsp * (B.Cbr + 1) * B.ρBrInner := by
            positivity [B.Lsp_pos, B.Cbr_pos, B.ρBrInner_pos]
          nlinarith
      _ ≤ min (B.δProj / 2) (B.ρBr / 2) := B.ρBrInner_hol
  have hφyq : dist (φ t y) q ≤ B.ρBr := by
    have hyx : dist y x ≤ 2 * B.ρBrInner := by
      calc dist y x ≤ dist y p + dist p x := dist_triangle _ _ _
        _ ≤ B.ρBrInner + B.ρBrInner := by rw [dist_comm p x]; linarith
        _ = 2 * B.ρBrInner := by ring
    calc dist (φ t y) q ≤ dist (φ t y) (φ t x) + dist (φ t x) q := dist_triangle _ _ _
      _ ≤ B.Lsp * (2 * B.ρBrInner) + B.ρBrInner := by
          have := B.flow_space_lip t ht y hy x hx; nlinarith [B.Lsp_pos]
      _ ≤ (2 * B.Lsp * (B.Cbr + 1) + 1) * B.ρBrInner := by
          have : 0 ≤ B.Lsp * B.Cbr * B.ρBrInner := by
            positivity [B.Lsp_pos, B.Cbr_pos, B.ρBrInner_pos]
          nlinarith
      _ ≤ B.ρBr / 2 := B.ρBrInner_hol.trans (min_le_right _ _)
      _ ≤ B.ρBr := half_le_self B.ρBr_pos.le
  have hφw_ball : φ t w ∈ Metric.ball q B.δProj := by
    rw [Metric.mem_ball]
    exact (hφwq.trans (min_le_left _ _)).trans_lt (half_lt_self B.δProj_pos)
  have hφw_ball' :
      φ t w ∈ Metric.ball q (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rwa [← B.δProj_eq]
  have hq_ball' :
      q ∈ Metric.ball q (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq]; exact Metric.mem_ball_self B.δProj_pos
  have hselfq : diskCoord h 𝒜 P.rBox b q q = 0 ∧ timeToDisk h 𝒜 P.rBox b q q = 0 := by
    have hpr := projToDisk_flow_flowBox P hq hb (v := 0) (map_zero _)
      (by rw [norm_zero]; positivity [P.rBox_pos]) (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [flowBox_zero h 𝒜 hq_src, h.1.zero_apply, neg_zero] at hpr
    exact ⟨hpr.1, hpr.2.1⟩
  have hΩ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le hb hφw_ball'
  have hfp := (flowBoxDomain_props P hq hb).1 (φ t w) hΩ
  have hlip := projToDisk_lipschitz_on_ball P hq hb hφw_ball' hq_ball'
  rw [hselfq.1, hselfq.2, sub_zero, sub_zero] at hlip
  have hφwq_ρ : dist (φ t w) q ≤ B.ρBr :=
    (hφwq.trans (min_le_right _ _)).trans (half_le_self B.ρBr_pos.le)
  let s0 : ℝ := timeToDisk h 𝒜 P.rBox b q (φ t w)
  let w' : M := projToDisk h 𝒜 P.rBox b q (φ t w)
  have hs0_le : |s0| ≤ min (B.δT / 8) (P.rBox / 8) :=
    hlip.2.1.trans
      ((mul_le_mul_of_nonneg_left hφwq_ρ (by positivity [P.BCh_pos, 𝒜.cDist_pos])).trans
        B.ρBr_projTime)
  have hu0_le : ‖diskCoord h 𝒜 P.rBox b q (φ t w)‖ ≤ P.rBox / 8 :=
    (hlip.1.trans
      ((mul_le_mul_of_nonneg_left hφwq_ρ (by positivity [P.BCh_pos, 𝒜.cDist_pos])).trans
        B.ρBr_projTime)).trans (min_le_right _ _)
  have hw'Λ : w' ∈ Λ := by
    rw [show w' = φ s0 (φ t w) from hfp.2.2.2.symm]
    exact h.mem_of_flow s0 (h.mem_of_flow t hmem.1)
  have hw'D : w' ∈ transDisk h 𝒜 b q (P.rBox / 4) :=
    (mem_transDisk_iff_flowBox h 𝒜 hq hq_src).mpr
      ⟨diskCoord h 𝒜 P.rBox b q (φ t w), hfp.1,
        hu0_le.trans (by linarith [P.rBox_pos]), rfl⟩
  have hw'q : dist w' q ≤ B.δSep / 4 := by
    have hch : 𝒜.chart b w' = 𝒜.chart b q + diskCoord h 𝒜 P.rBox b q (φ t w) := by
      dsimp only [w']
      rw [projToDisk_eq, flowBox_of_timeForm_zero h 𝒜 hq hq_src hfp.1]
      exact (𝒜.chart b).right_inv (𝒜.closedBall_two_sub_target b
        (𝒜.add_mem_mid_of_inner hq_in (hfp.2.1.le.trans P.rBox_le_rCh)))
    have hd : dist w' q ≤ 𝒜.CNorm * ‖diskCoord h 𝒜 P.rBox b q (φ t w)‖ := by
      have hb' := (𝒜.dist_bounds_pts hfp.2.2.1 hq_mid).2
      rwa [hch, add_sub_cancel_left] at hb'
    calc dist w' q ≤ 𝒜.CNorm * ((2 * P.BCh / 𝒜.cDist) * dist (φ t w) q) :=
          hd.trans (mul_le_mul_of_nonneg_left hlip.1 hCNorm_pos.le)
      _ = (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist (φ t w) q := by ring
      _ ≤ (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * B.ρBr :=
          mul_le_mul_of_nonneg_left hφwq_ρ (by positivity [hCNorm_pos, P.BCh_pos, 𝒜.cDist_pos])
      _ ≤ B.δSep / 8 := B.ρBr_projDist
      _ ≤ B.δSep / 4 := by linarith [B.δSep_pos]
  refine ⟨hφw_ball, hφwq.trans (min_le_right _ _), ?_⟩
  exact B.eq_flowBracket_of_asymp hq hb (h.mem_of_flow t hx) (h.mem_of_flow t hy)
    (hφxq.trans B.ρBrInner_le) hφyq hw'Λ hw'D hw'q
    (s1 := sPos - s0) (s2 := sNeg - s0)
    ((abs_sub sPos s0).trans (by
      linarith [hsPos_le.trans (min_le_left _ _), hs0_le.trans (min_le_left _ _), B.δT_pos]))
    ((abs_sub sNeg s0).trans (by
      linarith [hsNeg_le.trans (min_le_left _ _), hs0_le.trans (min_le_left _ _), B.δT_pos]))
    (fun u hu ↦ by
      rw [show projToDisk h 𝒜 P.rBox b q (φ t w) = φ s0 (φ t w) from hfp.2.2.2.symm,
        ← h.1.add_apply, ← h.1.add_apply, ← h.1.add_apply,
        show u + (sPos - s0) + s0 + t = (u + t) + sPos by ring]
      by_cases hnn : 0 ≤ u + t
      · exact (hPos (u + t) hnn).trans
          ((bracket_exp_inner_le B (le_trans dist_nonneg (le_max_left _ _)) hd_le (u + t)).trans
            (by linarith [B.δSep_pos]))
      · have hicc : u + t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
        rw [h.1.add_apply, show φ (u + t) x = φ (u + t) (φ 0 x) by rw [h.1.zero_apply]]
        have hlip' := B.flow_space_lip (u + t) hicc _ (h.mem_of_flow sPos hmem.1) _
          (h.mem_of_flow 0 hx)
        have h0 := hPos 0 le_rfl
        simp only [zero_add, Nat.floor_zero, pow_zero, mul_one] at h0
        calc dist (φ (u + t) (φ sPos w)) (φ (u + t) (φ 0 x))
            ≤ B.Lsp * (B.Cbexp * max (dist x p) (dist y p)) :=
              hlip'.trans (mul_le_mul_of_nonneg_left h0 B.Lsp_pos.le)
          _ ≤ B.Lsp * B.Cbexp * B.ρBrInner := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd_le B.Cbexp_pos.le) B.Lsp_pos.le
          _ ≤ B.δSep / 4 := B.ρBrInner_holDist.trans (by linarith [B.δSep_pos]))
    (fun u hu ↦ by
      rw [show projToDisk h 𝒜 P.rBox b q (φ t w) = φ s0 (φ t w) from hfp.2.2.2.symm,
        ← h.1.add_apply, ← h.1.add_apply, ← h.1.add_apply,
        show -u + (sNeg - s0) + s0 + t = -(u - t) + sNeg by ring,
        show -u + t = -(u - t) by ring]
      by_cases hnn : 0 ≤ u - t
      · exact (hNeg (u - t) hnn).trans
          ((bracket_exp_inner_le B (le_trans dist_nonneg (le_max_left _ _)) hd_le (u - t)).trans
            (by linarith [B.δSep_pos]))
      · have hicc : -(u - t) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
        rw [h.1.add_apply, show φ (-(u - t)) y = φ (-(u - t)) (φ (-0) y) by
          rw [neg_zero, h.1.zero_apply]]
        have hlip' := B.flow_space_lip (-(u - t)) hicc _ (h.mem_of_flow sNeg hmem.1) _
          (h.mem_of_flow (-0) hy)
        have h0 := hNeg 0 le_rfl
        simp only [neg_zero, zero_add, Nat.floor_zero, pow_zero, mul_one] at h0
        rw [neg_zero] at hlip' ⊢
        calc dist (φ (-(u - t)) (φ sNeg w)) (φ (-(u - t)) (φ 0 y))
            ≤ B.Lsp * (B.Cbexp * max (dist x p) (dist y p)) :=
              hlip'.trans (mul_le_mul_of_nonneg_left h0 B.Lsp_pos.le)
          _ ≤ B.Lsp * B.Cbexp * B.ρBrInner := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd_le B.Cbexp_pos.le) B.Lsp_pos.le
          _ ≤ B.δSep / 4 := B.ρBrInner_holDist.trans (by linarith [B.δSep_pos]))

/-- Uniform continuity of the local flow bracket on `(Λ ∩ closedBall p ρBr)²`. -/
public theorem FlowBracketParams.uniformContinuousOn_flowBracket
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a) :
    UniformContinuousOn (fun z : M × M ↦ flowBracket P a p z.1 z.2)
      ((Λ ∩ Metric.closedBall p B.ρBr) ×ˢ (Λ ∩ Metric.closedBall p B.ρBr)) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  let K : ℝ := (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * (2 * 𝒜.CNorm * P.ρH / P.cE)
  have hK_pos : 0 < K := by
    dsimp only [K]; positivity [hCNorm_pos, P.BCh_pos, 𝒜.cDist_pos, P.ρH_pos, P.cE_pos]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hK_pos) P.θ_lt_one
  have hKN : K * P.θ ^ N < ε := by
    calc K * P.θ ^ N < K * (ε / K) := mul_lt_mul_of_pos_left hN hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  let T : ℝ := (N : ℝ) + 1
  have hcomp : IsCompact (Set.Icc (-T) T ×ˢ Λ) := isCompact_Icc.prod h.2.1
  have huc := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous h.1.contMDiff.continuous.continuousOn)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (B.δSep / 2) (half_pos B.δSep_pos)
  refine ⟨δ, hδ_pos, fun z₁ hz₁ z₂ hz₂ hdist ↦ ?_⟩
  rcases z₁ with ⟨x₁, y₁⟩
  rcases z₂ with ⟨x₂, y₂⟩
  have hx₁Λ : x₁ ∈ Λ := hz₁.1.1
  have hy₁Λ : y₁ ∈ Λ := hz₁.2.1
  have hx₂Λ : x₂ ∈ Λ := hz₂.1.1
  have hy₂Λ : y₂ ∈ Λ := hz₂.2.1
  have hx₁p : dist x₁ p ≤ B.ρBr := Metric.mem_closedBall.mp hz₁.1.2
  have hy₁p : dist y₁ p ≤ B.ρBr := Metric.mem_closedBall.mp hz₁.2.2
  have hx₂p : dist x₂ p ≤ B.ρBr := Metric.mem_closedBall.mp hz₂.1.2
  have hy₂p : dist y₂ p ≤ B.ρBr := Metric.mem_closedBall.mp hz₂.2.2
  have hdx : dist x₂ x₁ < δ := by
    rw [dist_comm]; exact (le_max_left _ _).trans_lt hdist
  have hdy : dist y₂ y₁ < δ := by
    rw [dist_comm]; exact (le_max_right _ _).trans_lt hdist
  let w₁ := flowBracket P a p x₁ y₁
  let w₂ := flowBracket P a p x₂ y₂
  have hm₁ := B.bracket_mem hp ha hx₁Λ hy₁Λ hx₁p hy₁p
  have hm₂ := B.bracket_mem hp ha hx₂Λ hy₂Λ hx₂p hy₂p
  obtain ⟨sPos₁, sNeg₁, hsP₁, hsN₁, hP₁, hN₁⟩ :=
    B.bracket_asymp hp ha hx₁Λ hy₁Λ hx₁p hy₁p
  obtain ⟨sPos₂, sNeg₂, hsP₂, hsN₂, hP₂, hN₂⟩ :=
    B.bracket_asymp hp ha hx₂Λ hy₂Λ hx₂p hy₂p
  have hsP₁_le : |sPos₁| ≤ min (B.δT / 8) (1 / 8) :=
    hsP₁.trans
      ((mul_le_mul_of_nonneg_left (max_le hx₁p hy₁p) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsN₁_le : |sNeg₁| ≤ min (B.δT / 8) (1 / 8) :=
    hsN₁.trans
      ((mul_le_mul_of_nonneg_left (max_le hx₁p hy₁p) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsP₂_le : |sPos₂| ≤ min (B.δT / 8) (1 / 8) :=
    hsP₂.trans
      ((mul_le_mul_of_nonneg_left (max_le hx₂p hy₂p) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hsN₂_le : |sNeg₂| ≤ min (B.δT / 8) (1 / 8) :=
    hsN₂.trans
      ((mul_le_mul_of_nonneg_left (max_le hx₂p hy₂p) B.Cbshift_pos.le).trans B.ρBr_shift)
  have hAsympBd : ∀ {x y w : M} {s : ℝ}, dist x p ≤ B.ρBr → dist y p ≤ B.ρBr →
      (∀ t : ℝ, 0 ≤ t →
        dist (φ (t + s) w) (φ t x) ≤
          B.Cbexp * P.θ ^ ⌊t⌋₊ * max (dist x p) (dist y p)) →
      ∀ t : ℝ, 0 ≤ t → dist (φ (t + s) w) (φ t x) ≤ B.δSep / 8 :=
    fun hxp hyp hbd t ht ↦ (hbd t ht).trans
      (bracket_exp_le B (le_trans dist_nonneg (le_max_left _ _)) (max_le hxp hyp) t)
  have hAsympBdN : ∀ {x y w : M} {s : ℝ}, dist x p ≤ B.ρBr → dist y p ≤ B.ρBr →
      (∀ t : ℝ, 0 ≤ t →
        dist (φ (-t + s) w) (φ (-t) y) ≤
          B.Cbexp * P.θ ^ ⌊t⌋₊ * max (dist x p) (dist y p)) →
      ∀ t : ℝ, 0 ≤ t → dist (φ (-t + s) w) (φ (-t) y) ≤ B.δSep / 8 :=
    fun hxp hyp hbd t ht ↦ (hbd t ht).trans
      (bracket_exp_le B (le_trans dist_nonneg (le_max_left _ _)) (max_le hxp hyp) t)
  let σ₁ : ℤ → ℝ := fun k ↦ (k : ℝ)
  let σ₂ : ℤ → ℝ := fun k ↦
    if 0 < k then (k : ℝ) + (sPos₂ - sPos₁)
    else if k = 0 then 0 else (k : ℝ) + (sNeg₂ - sNeg₁)
  have hdt : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) →
      |(σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)| ≤ P.rBox / (8 * max P.BCh 1) := by
    intro k _ _
    rw [← B.δT_eq]
    by_cases hpos : 0 < k
    · have hpos1 : 0 < k + 1 := by omega
      simp only [σ₁, σ₂, hpos, hpos1, ↓reduceIte, Int.cast_add, Int.cast_one]
      ring_nf; rw [abs_zero]; exact B.δT_pos.le
    · by_cases h0 : k = 0
      · subst h0
        simp only [σ₁, σ₂, zero_add, zero_lt_one, lt_self_iff_false, ↓reduceIte,
          Int.cast_one, Int.cast_zero, sub_zero]
        have heq : 1 + (sPos₂ - sPos₁) - 1 = sPos₂ - sPos₁ := by ring
        rw [heq]
        exact (abs_sub sPos₂ sPos₁).trans (by
          linarith [hsP₂_le.trans (min_le_left _ _), hsP₁_le.trans (min_le_left _ _),
            B.δT_pos])
      · by_cases hm1 : k = -1
        · subst hm1
          simp only [σ₁, σ₂, neg_add_cancel, lt_self_iff_false, ↓reduceIte,
            show ¬ ((0 : ℤ) < -1) by omega, show (-1 : ℤ) ≠ 0 by omega,
            Int.cast_zero, Int.cast_neg, Int.cast_one]
          have heq : 0 - (-1 + (sNeg₂ - sNeg₁)) - (0 - -1) = -(sNeg₂ - sNeg₁) := by ring
          rw [heq, abs_neg]
          exact (abs_sub sNeg₂ sNeg₁).trans (by
            linarith [hsN₂_le.trans (min_le_left _ _), hsN₁_le.trans (min_le_left _ _),
              B.δT_pos])
        · have hneg1 : ¬ (0 < k + 1) := by omega
          have hne1 : k + 1 ≠ 0 := by omega
          simp only [σ₁, σ₂, hpos, h0, hneg1, hne1, ↓reduceIte, Int.cast_add, Int.cast_one]
          ring_nf; rw [abs_zero]; exact B.δT_pos.le
  have hclose : ∀ k : ℤ, |k| ≤ (N : ℤ) → dist (φ (σ₂ k) w₂) (φ (σ₁ k) w₁) ≤
      min (min (𝒜.δAt / 4) (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)))
        (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1)) := by
    intro k hkN
    rw [← B.δSep_eq]
    have hkN' : |(k : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hkN
    by_cases hpos : 0 < k
    · simp only [σ₁, σ₂, hpos, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      let t : ℝ := (k : ℝ) - sPos₁
      have ht_lo : 0 ≤ t := by
        have hs : sPos₁ ≤ 1 / 8 :=
          (le_abs_self sPos₁).trans (hsP₁_le.trans (min_le_right _ _))
        dsimp only [t]; linarith
      have ht_hi : t ≤ T := by
        have hs : -sPos₁ ≤ 1 / 8 :=
          (neg_le_abs sPos₁).trans (hsP₁_le.trans (min_le_right _ _))
        have hk_le : (k : ℝ) ≤ (N : ℝ) := (le_abs_self _).trans hkN'
        dsimp only [t, T]; linarith
      have ht_icc : t ∈ Set.Icc (-T) T :=
        ⟨by linarith [show (0 : ℝ) ≤ T by positivity], ht_hi⟩
      have hφx : dist (φ t x₂) (φ t x₁) < B.δSep / 2 :=
        hδ (t, x₂) ⟨ht_icc, hx₂Λ⟩ (t, x₁) ⟨ht_icc, hx₁Λ⟩ (by
          rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos hdx)
      have ht1 : (k : ℝ) + (sPos₂ - sPos₁) = t + sPos₂ := by dsimp only [t]; ring
      have ht2 : (k : ℝ) = t + sPos₁ := by dsimp only [t]; ring
      rw [ht1, ht2]
      calc dist (φ (t + sPos₂) w₂) (φ (t + sPos₁) w₁)
          ≤ dist (φ (t + sPos₂) w₂) (φ t x₂) + dist (φ t x₂) (φ t x₁) +
            dist (φ t x₁) (φ (t + sPos₁) w₁) := by
              linarith [dist_triangle (φ (t + sPos₂) w₂) (φ t x₂) (φ (t + sPos₁) w₁),
                dist_triangle (φ t x₂) (φ t x₁) (φ (t + sPos₁) w₁)]
        _ ≤ B.δSep / 8 + B.δSep / 2 + B.δSep / 8 := by
            rw [dist_comm (φ t x₁)]
            linarith [hAsympBd hx₂p hy₂p hP₂ t ht_lo, hAsympBd hx₁p hy₁p hP₁ t ht_lo]
        _ ≤ B.δSep := by linarith [B.δSep_pos]
    · by_cases h0 : k = 0
      · subst h0
        simp only [σ₁, σ₂, lt_self_iff_false, ↓reduceIte, Int.cast_zero, h.1.zero_apply]
        have hw1p : dist w₁ p ≤ B.δSep / 8 := by
          have : B.Cbr * max (dist x₁ p) (dist y₁ p) ≤ (1 + B.Cbr) * B.ρBr := by
            have := max_le hx₁p hy₁p; nlinarith [B.Cbr_pos, B.ρBr_pos]
          exact hm₁.2.2.2.trans (this.trans B.ρBr_dist)
        have hw2p : dist w₂ p ≤ B.δSep / 8 := by
          have : B.Cbr * max (dist x₂ p) (dist y₂ p) ≤ (1 + B.Cbr) * B.ρBr := by
            have := max_le hx₂p hy₂p; nlinarith [B.Cbr_pos, B.ρBr_pos]
          exact hm₂.2.2.2.trans (this.trans B.ρBr_dist)
        calc dist w₂ w₁ ≤ dist w₂ p + dist p w₁ := dist_triangle _ _ _
          _ ≤ B.δSep / 8 + B.δSep / 8 := by rw [dist_comm p w₁]; linarith
          _ ≤ B.δSep := by linarith [B.δSep_pos]
      · simp only [σ₁, σ₂, hpos, h0, ↓reduceIte]
        have hkm1 : k ≤ -1 := by omega
        have hk1 : (1 : ℝ) ≤ -(k : ℝ) := by
          have : (k : ℝ) ≤ -1 := by exact_mod_cast hkm1
          linarith
        let t : ℝ := -(k : ℝ) + sNeg₁
        have ht_lo : 0 ≤ t := by
          have hs : -sNeg₁ ≤ 1 / 8 :=
            (neg_le_abs sNeg₁).trans (hsN₁_le.trans (min_le_right _ _))
          dsimp only [t]; linarith
        have ht_hi : t ≤ T := by
          have hs : sNeg₁ ≤ 1 / 8 :=
            (le_abs_self sNeg₁).trans (hsN₁_le.trans (min_le_right _ _))
          have hk_le : -(k : ℝ) ≤ (N : ℝ) := (neg_le_abs _).trans hkN'
          dsimp only [t, T]; linarith
        have ht_icc : -t ∈ Set.Icc (-T) T :=
          ⟨by linarith, by linarith [show (0 : ℝ) ≤ T by positivity]⟩
        have hφy : dist (φ (-t) y₂) (φ (-t) y₁) < B.δSep / 2 :=
          hδ (-t, y₂) ⟨ht_icc, hy₂Λ⟩ (-t, y₁) ⟨ht_icc, hy₁Λ⟩ (by
            rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos hdy)
        have ht1 : (k : ℝ) + (sNeg₂ - sNeg₁) = -t + sNeg₂ := by dsimp only [t]; ring
        have ht2 : (k : ℝ) = -t + sNeg₁ := by dsimp only [t]; ring
        rw [ht1, ht2]
        calc dist (φ (-t + sNeg₂) w₂) (φ (-t + sNeg₁) w₁)
            ≤ dist (φ (-t + sNeg₂) w₂) (φ (-t) y₂) + dist (φ (-t) y₂) (φ (-t) y₁) +
              dist (φ (-t) y₁) (φ (-t + sNeg₁) w₁) := by
                linarith
                  [dist_triangle (φ (-t + sNeg₂) w₂) (φ (-t) y₂) (φ (-t + sNeg₁) w₁),
                    dist_triangle (φ (-t) y₂) (φ (-t) y₁) (φ (-t + sNeg₁) w₁)]
          _ ≤ B.δSep / 8 + B.δSep / 2 + B.δSep / 8 := by
              rw [dist_comm (φ (-t) y₁)]
              linarith
                [hAsympBdN hx₂p hy₂p hN₂ t ht_lo, hAsympBdN hx₁p hy₁p hN₁ t ht_lo]
          _ ≤ B.δSep := by linarith [B.δSep_pos]
  have hsep := dist_on_transDisk_le_of_shadow_window P hp ha hm₁.1 hm₂.1 hm₁.2.1 hm₂.2.1
    (by simp [σ₁]) (by simp [σ₂]) (fun k _ _ ↦ by simp [σ₁]) hdt hclose
  rw [dist_comm]
  have hKeq : 4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE) * P.θ ^ N =
      K * P.θ ^ N := by
    dsimp only [K]; ring
  rw [hKeq] at hsep
  exact hsep.trans_lt hKN

/-- Continuity of the local flow bracket on `(Λ ∩ closedBall p ρBr)²`. -/
public theorem FlowBracketParams.continuousOn_flowBracket
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a) :
    ContinuousOn (fun z : M × M ↦ flowBracket P a p z.1 z.2)
      ((Λ ∩ Metric.closedBall p B.ρBr) ×ˢ (Λ ∩ Metric.closedBall p B.ρBr)) :=
  (B.uniformContinuousOn_flowBracket hp ha).continuousOn

end BracketAlgebra

end Dynamics
