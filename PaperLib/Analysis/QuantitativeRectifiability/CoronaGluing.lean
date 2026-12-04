module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaGraph

/-!
# Finite-Depth Corona-to-BPLI Gluing

This module proves `MeasureTheory.exists_lipschitz_cover_of_layeredCorona`, converting any
bounded-depth layered Corona decomposition (with `(ε₂, α)`-flat stopping-time trees and
bounded-branching bad steps) into a single Lipschitz map covering all unstopped points.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section LayeredCoronaBPLI

variable {n : ℕ}

/-- Recursive Lipschitz constant bound across `m` levels of a layered Corona decomposition. -/
noncomputable def coronaLipConst (n N_branch : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    Real.sqrt ((n : ℝ) + 1) *
      max 2500 (max (320 * coronaLipConst n N_branch m)
        (max (12 * ((N_branch : ℝ) + 1)) (((N_branch : ℝ) + 1) * coronaLipConst n N_branch m)))

lemma coronaLipConst_pos (n N_branch : ℕ) : ∀ m, 0 < coronaLipConst n N_branch m
  | 0 => by simp [coronaLipConst]
  | m + 1 => by
    unfold coronaLipConst
    have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hmax : (0 : ℝ) <
        max 2500 (max (320 * coronaLipConst n N_branch m)
          (max (12 * ((N_branch : ℝ) + 1))
            (((N_branch : ℝ) + 1) * coronaLipConst n N_branch m))) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact mul_pos hsqrt hmax

/-- One step of a layered Corona decomposition at cube `(k, x)`: either a `FlatTree` good step
(with stopping cubes in the next layer) or a bounded-branching bad step (with a finite partition
of size `≤ N_branch` into strictly smaller subcubes in the next layer). -/
def IsCoronaLayerStep {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (ε₂ α : ℝ) (N_branch : ℕ)
    (nextLayer : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1))))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  (∃ (ν₀ : EuclideanSpace ℝ (Fin (n + 1)))
      (T : FlatTree (E := E) H k x ν₀ ε₂ α),
    ∀ k' x', T.IsStop k' x' → (k', x') ∈ nextLayer) ∨
  (∃ F : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))),
    F.card ≤ N_branch ∧
    (∀ p ∈ F, p ∈ nextLayer ∧ k < p.1 ∧ p.2 ∈ H.net p.1 ∧ H.cube p.1 p.2 ⊆ H.cube k x) ∧
    H.cube k x ⊆ ⋃ p ∈ F, H.cube p.1 p.2)

/-- Inductive BPLI gluing on a single `FlatTree` step: given Lipschitz maps `g_Q` on
`ball 0 (tenScale k')` covering `Q \ U` for every stopping cube `(k', x')` of `T`,
produce a single Lipschitz map `g` on `ball 0 (tenScale k₀)` covering `cube k₀ x₀ \ U`. -/
lemma flatTree_glue_lipschitz {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ} (hε₂ : 0 ≤ ε₂)
    (hεα : 2000 * ε₂ ≤ α) (hα : α ≤ 1 / 8)
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {M : ℝ} (hM : 0 < M)
    (hchild : ∀ k' x', T.IsStop k' x' →
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
        LipschitzWith (Real.toNNReal M) g ∧
        (∀ u, g u ∈ Metric.closedBall x' (3 * tenScale k')) ∧
        H.cube k' x' \ U ⊆ g '' Metric.ball 0 (tenScale k')) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (Real.toNNReal (Real.sqrt ((n : ℝ) + 1) * max 2500 (320 * M))) g ∧
      (∀ u, g u ∈ Metric.closedBall x₀ (3 * tenScale k₀)) ∧
      H.cube k₀ x₀ \ U ⊆ g '' Metric.ball 0 (tenScale k₀) := by
  choose g_stop hg_lip hg_ball hg_cov using hchild
  obtain ⟨A, _, hA_eq⟩ := T.exists_lipschitz_graph hK hKE hε₂ hεα hα
  obtain ⟨hsep_stop, hsep_good⟩ := T.stop_proj_balls_disjoint hK hKE hε₂ hεα hα
  have hsep_all := T.horizProj_separation hK hKE hε₂ hεα hα
  let r₀ : ℝ := tenScale k₀
  have hr₀ : 0 < r₀ := tenScale_pos k₀
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (1 / 4 : ℝ) • (horizProj T.hν₀ y - horizProj T.hν₀ x₀)
  let B_stop : ∀ k' x', T.IsStop k' x' → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k' x' _ ↦ Metric.ball (φ x') (tenScale k' / 320)
  let S_good : Set (EuclideanSpace ℝ (Fin n)) := φ '' T.goodSet
  let Dom : Set (EuclideanSpace ℝ (Fin n)) :=
    S_good ∪ ⋃ (k' : ℕ) (x' : EuclideanSpace ℝ (Fin (n + 1))) (h : T.IsStop k' x'),
      B_stop k' x' h
  have hDom_sub : Dom ⊆ Metric.ball 0 r₀ := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    rcases hu with ⟨y, hy, rfl⟩ | hu_stop
    · have hyB : ‖y - x₀‖ < 2 * r₀ := by
        simpa [r₀, dist_eq_norm] using Metric.mem_ball.mp (H.cube_subset_ball k₀ x₀ hy.1)
      have h1 : ‖φ y‖ ≤ (1 / 4 : ℝ) * ‖y - x₀‖ := by
        simp only [φ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          ← horizProj_sub]
        exact mul_le_mul_of_nonneg_left (norm_horizProj_le T.hν₀ (y - x₀)) (by norm_num)
      linarith
    · simp only [mem_iUnion] at hu_stop
      obtain ⟨k', x', hst, huB⟩ := hu_stop
      have hx'B : ‖x' - x₀‖ < 2 * r₀ := by
        have hx'in := T.isStop_subset_root hst (H.self_mem_cube hK hst.2.1)
        simpa [r₀, dist_eq_norm] using Metric.mem_ball.mp (H.cube_subset_ball k₀ x₀ hx'in)
      have hk'_le : tenScale k' ≤ r₀ / 10 := by
        have h1 : tenScale k' ≤ tenScale (k₀ + 1) := dyadicScale_antitone hst.1
        rw [tenScale_succ] at h1
        linarith
      have h1 : ‖φ x'‖ ≤ (1 / 4 : ℝ) * ‖x' - x₀‖ := by
        simp only [φ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          ← horizProj_sub]
        exact mul_le_mul_of_nonneg_left (norm_horizProj_le T.hν₀ (x' - x₀)) (by norm_num)
      have h2 : ‖u - φ x'‖ < tenScale k' / 320 := by
        simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp huB
      have htri : ‖u‖ ≤ ‖u - φ x'‖ + ‖φ x'‖ := by
        simpa [sub_add_cancel] using norm_add_le (u - φ x') (φ x')
      linarith
  have hφ_dist : ∀ a b,
      ‖φ a - φ b‖ = (1 / 4 : ℝ) * ‖horizProj T.hν₀ a - horizProj T.hν₀ b‖ := by
    intro a b
    have hsub : φ a - φ b = (1 / 4 : ℝ) • (horizProj T.hν₀ a - horizProj T.hν₀ b) := by
      simp only [φ, ← smul_sub]
      congr 1; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hB_disj_good : ∀ k' x' (h : T.IsStop k' x') u, u ∈ B_stop k' x' h → u ∉ S_good := by
    intro k' x' h u hu ⟨y, hy, hyu⟩
    subst hyu
    have h1 : ‖φ y - φ x'‖ < tenScale k' / 320 := by
      simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp hu
    rw [hφ_dist] at h1
    have h2 := hsep_good k' x' y h hy
    linarith [tenScale_pos k']
  have hB_disj_stop : ∀ k₁ x₁ (h1 : T.IsStop k₁ x₁) k₂ x₂ (h2 : T.IsStop k₂ x₂),
      (k₁, x₁) ≠ (k₂, x₂) → Disjoint (B_stop k₁ x₁ h1) (B_stop k₂ x₂ h2) := by
    intro k₁ x₁ h1 k₂ x₂ h2 hne
    rw [Set.disjoint_left]
    intro u hu1 hu2
    have hd1 : ‖u - φ x₁‖ < tenScale k₁ / 320 := by
      simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp hu1
    have hd2 : ‖u - φ x₂‖ < tenScale k₂ / 320 := by
      simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp hu2
    have htri : ‖φ x₁ - φ x₂‖ ≤ ‖u - φ x₁‖ + ‖u - φ x₂‖ := by
      have : φ x₁ - φ x₂ = (u - φ x₂) - (u - φ x₁) := by abel
      rw [this]; linarith [norm_sub_le (u - φ x₂) (u - φ x₁)]
    rw [hφ_dist] at htri
    have hmin := hsep_stop k₁ x₁ k₂ x₂ h1 h2 hne
    have hm1 : tenScale k₁ ≤ max (tenScale k₁) (tenScale k₂) := le_max_left _ _
    have hm2 : tenScale k₂ ≤ max (tenScale k₁) (tenScale k₂) := le_max_right _ _
    have hpos : 0 < max (tenScale k₁) (tenScale k₂) :=
      lt_of_lt_of_le (tenScale_pos k₁) hm1
    linarith
  let graphMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦
    let p := horizProj T.hν₀ x₀ + (4 : ℝ) • u
    (coordIsoOfUnitVec T.hν₀).symm (p.snocCoords (A p))
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦
    @dite _ (∃ k' x', ∃ h : T.IsStop k' x', u ∈ B_stop k' x' h) (Classical.propDecidable _)
      (fun hu ↦
        let k' := Classical.choose hu
        let x' := Classical.choose (Classical.choose_spec hu)
        let h := Classical.choose (Classical.choose_spec (Classical.choose_spec hu))
        g_stop k' x' h ((320 : ℝ) • (u - φ x')))
      (fun _ ↦ graphMap u)
  have hf_on_good : ∀ y ∈ T.goodSet, f (φ y) = y := by
    intro y hy
    have hnot : ¬ ∃ k' x', ∃ h : T.IsStop k' x', φ y ∈ B_stop k' x' h := by
      rintro ⟨k', x', h, huB⟩
      exact hB_disj_good k' x' h (φ y) huB ⟨y, hy, rfl⟩
    simp only [f, hnot, ↓reduceDIte, graphMap]
    have hp : horizProj T.hν₀ x₀ + (4 : ℝ) • φ y = horizProj T.hν₀ y := by
      simp only [φ, smul_smul]
      norm_num
    rw [hp, hA_eq y (Or.inl hy), reconstruct_horizProj_vertCoord]
  have hf_on_stop : ∀ k' x' (h : T.IsStop k' x') u, u ∈ B_stop k' x' h →
      f u = g_stop k' x' h ((320 : ℝ) • (u - φ x')) := by
    intro k' x' h u huB
    have hex : ∃ k₁ x₁, ∃ h₁ : T.IsStop k₁ x₁, u ∈ B_stop k₁ x₁ h₁ := ⟨k', x', h, huB⟩
    simp only [f, hex, ↓reduceDIte]
    set k₁ := Classical.choose hex
    have hspec1 := Classical.choose_spec hex
    set x₁ := Classical.choose hspec1
    have hspec2 := Classical.choose_spec hspec1
    have hst₁ : T.IsStop k₁ x₁ := Classical.choose hspec2
    have huB₁ : u ∈ B_stop k₁ x₁ hst₁ := Classical.choose_spec hspec2
    have heq : (k₁, x₁) = (k', x') := by
      by_contra hne
      exact Set.disjoint_left.mp (hB_disj_stop k₁ x₁ hst₁ k' x' h hne) huB₁ huB
    cases Prod.mk.inj heq with
    | intro hk hx =>
      subst hk; subst hx
      rfl
  have hf_ball : ∀ u ∈ Dom, f u ∈ Metric.closedBall x₀ (3 * r₀) := by
    intro u hu
    rcases hu with ⟨y, hy, rfl⟩ | hu_stop
    · rw [hf_on_good y hy, Metric.mem_closedBall]
      have := Metric.mem_ball.mp (H.cube_subset_ball k₀ x₀ hy.1)
      linarith
    · simp only [mem_iUnion] at hu_stop
      obtain ⟨k', x', hst, huB⟩ := hu_stop
      rw [hf_on_stop k' x' hst u huB, Metric.mem_closedBall]
      have h1 : dist (g_stop k' x' hst ((320 : ℝ) • (u - φ x'))) x' ≤ 3 * tenScale k' :=
        Metric.mem_closedBall.mp (hg_ball k' x' hst _)
      have h2 : dist x' x₀ < 2 * r₀ :=
        Metric.mem_ball.mp (H.cube_subset_ball k₀ x₀
          (T.isStop_subset_root hst (H.self_mem_cube hK hst.2.1)))
      have h3 : tenScale k' ≤ r₀ / 10 := by
        have := dyadicScale_antitone hst.1
        rw [tenScale_succ] at this
        linarith
      linarith [dist_triangle (g_stop k' x' hst ((320 : ℝ) • (u - φ x'))) x' x₀]
  let L : ℝ := max 2500 (320 * M)
  have hL_nn : 0 ≤ L := le_trans (by norm_num) (le_max_left _ _)
  have hf_lip : LipschitzOnWith (Real.toNNReal L) f Dom := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.coe_toNNReal _ hL_nn]
    rcases hu with ⟨y, hy, rfl⟩ | hu_stop <;> rcases hv with ⟨z, hz, rfl⟩ | hv_stop
    · rw [hf_on_good y hy, hf_on_good z hz, dist_eq_norm, dist_eq_norm, hφ_dist]
      have h1 := (hsep_all y z (Or.inl hy) (Or.inl hz)).1
      have h2500 : (8 : ℝ) ≤ L := le_trans (by norm_num) (le_max_left _ _)
      nlinarith [norm_nonneg (y - z), norm_nonneg (horizProj T.hν₀ y - horizProj T.hν₀ z)]
    · simp only [mem_iUnion] at hv_stop
      obtain ⟨k', x', hst, hvB⟩ := hv_stop
      rw [hf_on_good y hy, hf_on_stop k' x' hst v hvB]
      have hv_d : ‖v - φ x'‖ < tenScale k' / 320 := by
        simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp hvB
      have hpx : (1 / 20 : ℝ) * tenScale k' ≤
          ‖horizProj T.hν₀ y - horizProj T.hν₀ x'‖ :=
        hsep_good k' x' y hst hy
      have hφ_ge : (1 / 80 : ℝ) * tenScale k' ≤ ‖φ y - φ x'‖ := by
        rw [hφ_dist]; linarith
      have huv_ge1 : (1 / 2 : ℝ) * ‖φ y - φ x'‖ ≤ ‖φ y - v‖ := by
        have htri : ‖φ y - φ x'‖ ≤ ‖φ y - v‖ + ‖v - φ x'‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (φ y - v) (v - φ x')
        linarith [tenScale_pos k']
      have huv_ge2 : (1 / 160 : ℝ) * tenScale k' ≤ ‖φ y - v‖ := by linarith
      have hyx_le : ‖y - x'‖ ≤ 8 * ‖φ y - φ x'‖ := by
        have h1 := (hsep_all y x' (Or.inl hy) (Or.inr ⟨k', hst⟩)).1
        rw [hφ_dist]; linarith
      have hgv : dist (g_stop k' x' hst ((320 : ℝ) • (v - φ x'))) x' ≤ 3 * tenScale k' :=
        Metric.mem_closedBall.mp (hg_ball k' x' hst _)
      have htri : dist y (g_stop k' x' hst ((320 : ℝ) • (v - φ x'))) ≤
          ‖y - x'‖ + 3 * tenScale k' := by
        have := dist_triangle y x' (g_stop k' x' hst ((320 : ℝ) • (v - φ x')))
        rw [dist_comm x', dist_eq_norm y x'] at this
        linarith
      have hL2500 : (2500 : ℝ) ≤ L := le_max_left _ _
      rw [dist_eq_norm (φ y) v]
      nlinarith [norm_nonneg (φ y - v)]
    · simp only [mem_iUnion] at hu_stop
      obtain ⟨k', x', hst, huB⟩ := hu_stop
      rw [hf_on_stop k' x' hst u huB, hf_on_good z hz, dist_comm, dist_comm u (φ z)]
      have hu_d : ‖u - φ x'‖ < tenScale k' / 320 := by
        simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp huB
      have hpx : (1 / 20 : ℝ) * tenScale k' ≤
          ‖horizProj T.hν₀ z - horizProj T.hν₀ x'‖ :=
        hsep_good k' x' z hst hz
      have hφ_ge : (1 / 80 : ℝ) * tenScale k' ≤ ‖φ z - φ x'‖ := by
        rw [hφ_dist]; linarith
      have huv_ge1 : (1 / 2 : ℝ) * ‖φ z - φ x'‖ ≤ ‖φ z - u‖ := by
        have htri : ‖φ z - φ x'‖ ≤ ‖φ z - u‖ + ‖u - φ x'‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (φ z - u) (u - φ x')
        linarith [tenScale_pos k']
      have huv_ge2 : (1 / 160 : ℝ) * tenScale k' ≤ ‖φ z - u‖ := by linarith
      have hzx_le : ‖z - x'‖ ≤ 8 * ‖φ z - φ x'‖ := by
        have h1 := (hsep_all z x' (Or.inl hz) (Or.inr ⟨k', hst⟩)).1
        rw [hφ_dist]; linarith
      have hgu : dist (g_stop k' x' hst ((320 : ℝ) • (u - φ x'))) x' ≤ 3 * tenScale k' :=
        Metric.mem_closedBall.mp (hg_ball k' x' hst _)
      have htri : dist z (g_stop k' x' hst ((320 : ℝ) • (u - φ x'))) ≤
          ‖z - x'‖ + 3 * tenScale k' := by
        have := dist_triangle z x' (g_stop k' x' hst ((320 : ℝ) • (u - φ x')))
        rw [dist_comm x', dist_eq_norm z x'] at this
        linarith
      have hL2500 : (2500 : ℝ) ≤ L := le_max_left _ _
      rw [dist_eq_norm (φ z) u]
      nlinarith [norm_nonneg (φ z - u)]
    · simp only [mem_iUnion] at hu_stop hv_stop
      obtain ⟨k₁, x₁, hst₁, huB⟩ := hu_stop
      obtain ⟨k₂, x₂, hst₂, hvB⟩ := hv_stop
      rw [hf_on_stop k₁ x₁ hst₁ u huB, hf_on_stop k₂ x₂ hst₂ v hvB]
      by_cases heq : (k₁, x₁) = (k₂, x₂)
      · cases Prod.mk.inj heq with
        | intro hk hx =>
          subst hk; subst hx
          have hlip := (hg_lip k₁ x₁ hst₁).dist_le_mul
            ((320 : ℝ) • (u - φ x₁)) ((320 : ℝ) • (v - φ x₁))
          rw [Real.coe_toNNReal _ hM.le] at hlip
          have hd_sc : dist ((320 : ℝ) • (u - φ x₁)) ((320 : ℝ) • (v - φ x₁)) =
              320 * dist u v := by
            rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
              Real.norm_of_nonneg (by norm_num)]
          rw [hd_sc] at hlip
          have hL320 : 320 * M ≤ L := le_max_right _ _
          nlinarith [dist_nonneg (x := u) (y := v)]
      · have hu_d : ‖u - φ x₁‖ < tenScale k₁ / 320 := by
          simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp huB
        have hv_d : ‖v - φ x₂‖ < tenScale k₂ / 320 := by
          simpa [B_stop, dist_eq_norm] using Metric.mem_ball.mp hvB
        let dmax := max (tenScale k₁) (tenScale k₂)
        have hd1 : tenScale k₁ ≤ dmax := le_max_left _ _
        have hd2 : tenScale k₂ ≤ dmax := le_max_right _ _
        have hpx : (1 / 20 : ℝ) * dmax ≤ ‖horizProj T.hν₀ x₁ - horizProj T.hν₀ x₂‖ :=
          hsep_stop k₁ x₁ k₂ x₂ hst₁ hst₂ heq
        have hφ_ge : (1 / 80 : ℝ) * dmax ≤ ‖φ x₁ - φ x₂‖ := by
          rw [hφ_dist]; linarith
        have huv_ge1 : (1 / 2 : ℝ) * ‖φ x₁ - φ x₂‖ ≤ ‖u - v‖ := by
          have htri : ‖φ x₁ - φ x₂‖ ≤ ‖u - φ x₁‖ + ‖u - v‖ + ‖v - φ x₂‖ := by
            have h1 : φ x₁ - φ x₂ = (φ x₁ - u) + (u - v) + (v - φ x₂) := by abel
            rw [h1]
            calc ‖(φ x₁ - u) + (u - v) + (v - φ x₂)‖
                ≤ ‖(φ x₁ - u) + (u - v)‖ + ‖v - φ x₂‖ := norm_add_le _ _
              _ ≤ ‖φ x₁ - u‖ + ‖u - v‖ + ‖v - φ x₂‖ := by
                  linarith [norm_add_le (φ x₁ - u) (u - v)]
              _ = ‖u - φ x₁‖ + ‖u - v‖ + ‖v - φ x₂‖ := by rw [norm_sub_rev]
          linarith [tenScale_pos k₁]
        have huv_ge2 : (1 / 160 : ℝ) * dmax ≤ ‖u - v‖ := by linarith
        have hx_le : ‖x₁ - x₂‖ ≤ 8 * ‖φ x₁ - φ x₂‖ := by
          have h1 := (hsep_all x₁ x₂ (Or.inr ⟨k₁, hst₁⟩) (Or.inr ⟨k₂, hst₂⟩)).1
          rw [hφ_dist]; linarith
        have hgu : dist (g_stop k₁ x₁ hst₁ ((320 : ℝ) • (u - φ x₁))) x₁ ≤ 3 * tenScale k₁ :=
          Metric.mem_closedBall.mp (hg_ball k₁ x₁ hst₁ _)
        have hgv : dist (g_stop k₂ x₂ hst₂ ((320 : ℝ) • (v - φ x₂))) x₂ ≤ 3 * tenScale k₂ :=
          Metric.mem_closedBall.mp (hg_ball k₂ x₂ hst₂ _)
        have htri : dist (g_stop k₁ x₁ hst₁ ((320 : ℝ) • (u - φ x₁)))
            (g_stop k₂ x₂ hst₂ ((320 : ℝ) • (v - φ x₂))) ≤
            3 * tenScale k₁ + ‖x₁ - x₂‖ + 3 * tenScale k₂ := by
          have t1 := dist_triangle (g_stop k₁ x₁ hst₁ ((320 : ℝ) • (u - φ x₁))) x₁
            (g_stop k₂ x₂ hst₂ ((320 : ℝ) • (v - φ x₂)))
          have t2 := dist_triangle x₁ x₂ (g_stop k₂ x₂ hst₂ ((320 : ℝ) • (v - φ x₂)))
          rw [dist_comm x₂] at t2
          rw [dist_eq_norm x₁ x₂] at t2
          linarith
        have hL2500 : (2500 : ℝ) ≤ L := le_max_left _ _
        rw [dist_eq_norm u v]
        nlinarith [norm_nonneg (u - v)]
  obtain ⟨g, hg_lip, hg_eq, hg_ball⟩ :=
    exists_lipschitzWith_extend_closedBall hf_lip (by positivity : (0 : ℝ) ≤ 3 * r₀) hf_ball
  refine ⟨g, ?_, hg_ball, ?_⟩
  · simpa only [Real.coe_toNNReal _ hL_nn] using hg_lip
  · intro y ⟨hy_root, hyU⟩
    by_cases hyG : y ∈ T.goodSet
    · refine ⟨φ y, hDom_sub (Or.inl ⟨y, hyG, rfl⟩), ?_⟩
      rw [hg_eq (φ y) (Or.inl ⟨y, hyG, rfl⟩), hf_on_good y hyG]
    · have hy_stop :
          y ∈ ⋃ (k' : ℕ) (x' : EuclideanSpace ℝ (Fin (n + 1))) (_ : T.IsStop k' x'),
            H.cube k' x' := by
        by_contra hnot
        exact hyG ⟨hy_root, hnot⟩
      simp only [mem_iUnion] at hy_stop
      obtain ⟨k', x', hst, hy_cube⟩ := hy_stop
      obtain ⟨w, hwB, hgw⟩ := hg_cov k' x' hst ⟨hy_cube, hyU⟩
      let u : EuclideanSpace ℝ (Fin n) := φ x' + (1 / 320 : ℝ) • w
      have huB : u ∈ B_stop k' x' hst := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [u, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 320)]
        have hw_lt : ‖w‖ < tenScale k' := by
          simpa [dist_zero_right] using Metric.mem_ball.mp hwB
        linarith
      have huDom : u ∈ Dom :=
        Or.inr (mem_iUnion.mpr ⟨k', mem_iUnion.mpr ⟨x', mem_iUnion.mpr ⟨hst, huB⟩⟩⟩)
      refine ⟨u, hDom_sub huDom, ?_⟩
      rw [hg_eq u huDom, hf_on_stop k' x' hst u huB]
      have hback : (320 : ℝ) • (u - φ x') = w := by
        simp only [u, add_sub_cancel_left, smul_smul]; norm_num
      rwa [hback]

/-- Inductive BPLI gluing on a bounded-branching bad step (at most `N_branch` subcubes). -/
lemma badStep_glue_lipschitz (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) {k₀ : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {N_branch : ℕ} {F : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1)))} (hcard : F.card ≤ N_branch)
    (hF_sub : ∀ p ∈ F, k₀ < p.1 ∧ p.2 ∈ H.net p.1 ∧ H.cube p.1 p.2 ⊆ H.cube k₀ x₀)
    (hF_cov : H.cube k₀ x₀ ⊆ ⋃ p ∈ F, H.cube p.1 p.2)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {M : ℝ} (hM : 0 < M)
    (hchild : ∀ p ∈ F,
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
        LipschitzWith (Real.toNNReal M) g ∧
        (∀ u, g u ∈ Metric.closedBall p.2 (3 * tenScale p.1)) ∧
        H.cube p.1 p.2 \ U ⊆ g '' Metric.ball 0 (tenScale p.1)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (Real.toNNReal (Real.sqrt ((n : ℝ) + 1) *
        max (12 * ((N_branch : ℝ) + 1)) (((N_branch : ℝ) + 1) * M))) g ∧
      (∀ u, g u ∈ Metric.closedBall x₀ (3 * tenScale k₀)) ∧
      H.cube k₀ x₀ \ U ⊆ g '' Metric.ball 0 (tenScale k₀) := by
  let r₀ : ℝ := tenScale k₀
  have hr₀ : 0 < r₀ := tenScale_pos k₀
  let N : ℝ := (N_branch : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let equivF : Fin F.card ≃ {p // p ∈ F} := (F.equivFin).symm
  have hch' : ∀ i : Fin F.card,
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
        LipschitzWith (Real.toNNReal M) g ∧
        (∀ u, g u ∈ Metric.closedBall (equivF i).1.2 (3 * tenScale (equivF i).1.1)) ∧
        H.cube (equivF i).1.1 (equivF i).1.2 \ U ⊆
          g '' Metric.ball 0 (tenScale (equivF i).1.1) :=
    fun i ↦ hchild (equivF i).1 (equivF i).2
  choose gi hgi_lip hgi_ball hgi_cov using hch'
  let ρ : ℝ := r₀ / (8 * N)
  have hρ_pos : 0 < ρ := by positivity
  let c : Fin F.card → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (-r₀ / 2 + ((i : ℝ) + 1 / 2) * r₀ / N) • e₀
  let Bi : Fin F.card → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ Metric.ball (c i) ρ
  let Dom : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin F.card, Bi i
  have hc_norm : ∀ i : Fin F.card, ‖c i‖ ≤ r₀ / 2 := by
    intro i
    simp only [c, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    have hi_lt : (i : ℝ) + 1 / 2 < N := by
      have hi : (i : ℕ) < F.card := i.isLt
      have : (i : ℝ) + 1 ≤ (F.card : ℝ) := by exact_mod_cast hi
      have hcn : (F.card : ℝ) ≤ (N_branch : ℝ) := by exact_mod_cast hcard
      linarith
    have hpos : 0 < ((i : ℝ) + 1 / 2) * r₀ / N := by positivity
    have hlt : ((i : ℝ) + 1 / 2) * r₀ / N < r₀ := by
      rw [div_lt_iff₀ hN_pos]; nlinarith
    rw [abs_le]; constructor <;> linarith
  have hDom_sub : Dom ⊆ Metric.ball 0 r₀ := by
    intro u hu
    simp only [Dom, mem_iUnion] at hu
    obtain ⟨i, hui⟩ := hu
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u - c i‖ < ρ := by simpa [Bi, dist_eq_norm] using Metric.mem_ball.mp hui
    have h2 : ‖c i‖ ≤ r₀ / 2 := hc_norm i
    have h3 : ρ ≤ r₀ / 8 := by
      have : (1 : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) N_branch]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have htri : ‖u‖ ≤ ‖u - c i‖ + ‖c i‖ := by
      simpa [sub_add_cancel] using norm_add_le (u - c i) (c i)
    linarith
  have hc_sep : ∀ i j : Fin F.card, i ≠ j → r₀ / N ≤ ‖c i - c j‖ := by
    intro i j hij
    have hsub : c i - c j = (((i : ℝ) - (j : ℝ)) * r₀ / N) • e₀ := by
      simp only [c, ← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hr₀, abs_of_pos hN_pos]
    have hge1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have : 1 * r₀ / N ≤ |(i : ℝ) - (j : ℝ)| * r₀ / N := by gcongr
    simpa using this
  have hBi_disj : ∀ i j : Fin F.card, i ≠ j → Disjoint (Bi i) (Bi j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    have h1 : ‖u - c i‖ < ρ := by simpa [Bi, dist_eq_norm] using Metric.mem_ball.mp hui
    have h2 : ‖u - c j‖ < ρ := by simpa [Bi, dist_eq_norm] using Metric.mem_ball.mp huj
    have htri : ‖c i - c j‖ ≤ ‖u - c i‖ + ‖u - c j‖ := by
      have : c i - c j = (u - c j) - (u - c i) := by abel
      rw [this]; linarith [norm_sub_le (u - c j) (u - c i)]
    have hsep := hc_sep i j hij
    have h2ρ : 2 * ρ = r₀ / (4 * N) := by simp only [ρ]; field_simp; ring
    have hlt : r₀ / (4 * N) < r₀ / N := by
      rw [div_lt_div_iff₀ (by positivity) hN_pos]; nlinarith
    linarith
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦
    @dite _ (∃ i : Fin F.card, u ∈ Bi i) (Classical.propDecidable _)
      (fun hu ↦
        let i := Classical.choose hu
        gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i)))
      (fun _ ↦ x₀)
  have hf_on_Bi : ∀ (i : Fin F.card) u, u ∈ Bi i →
      f u = gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i)) := by
    intro i u hui
    have hex : ∃ j : Fin F.card, u ∈ Bi j := ⟨i, hui⟩
    simp only [f, hex, ↓reduceDIte]
    have hj : u ∈ Bi (Classical.choose hex) := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hBi_disj _ _ hne) hj hui
    rw [heq]
  have hf_ball : ∀ u ∈ Dom, f u ∈ Metric.closedBall x₀ (3 * r₀) := by
    intro u hu
    simp only [Dom, mem_iUnion] at hu
    obtain ⟨i, hui⟩ := hu
    rw [hf_on_Bi i u hui, Metric.mem_closedBall]
    obtain ⟨hk_gt, hnet_i, hsub_i⟩ := hF_sub (equivF i).1 (equivF i).2
    have h1 : dist (gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i))) (equivF i).1.2 ≤
        3 * tenScale (equivF i).1.1 :=
      Metric.mem_closedBall.mp (hgi_ball i _)
    have h2 : dist (equivF i).1.2 x₀ < 2 * r₀ :=
      Metric.mem_ball.mp (H.cube_subset_ball k₀ x₀ (hsub_i (H.self_mem_cube hK hnet_i)))
    have h3 : tenScale (equivF i).1.1 ≤ r₀ / 10 := by
      have := dyadicScale_antitone hk_gt
      rw [tenScale_succ] at this
      linarith
    linarith [dist_triangle (gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i)))
      (equivF i).1.2 x₀]
  let L : ℝ := max (12 * N) (N * M)
  have hL_nn : 0 ≤ L := by positivity
  have hf_lip : LipschitzOnWith (Real.toNNReal L) f Dom := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.coe_toNNReal _ hL_nn]
    simp only [Dom, mem_iUnion] at hu hv
    obtain ⟨i, hui⟩ := hu
    obtain ⟨j, hvj⟩ := hv
    rw [hf_on_Bi i u hui, hf_on_Bi j v hvj]
    by_cases hij : i = j
    · subst hij
      have hlip := (hgi_lip i).dist_le_mul
        ((tenScale (equivF i).1.1 / ρ) • (u - c i))
        ((tenScale (equivF i).1.1 / ρ) • (v - c i))
      rw [Real.coe_toNNReal _ hM.le] at hlip
      have hratio_pos : 0 < tenScale (equivF i).1.1 / ρ :=
        div_pos (tenScale_pos _) hρ_pos
      have hd_sc : dist ((tenScale (equivF i).1.1 / ρ) • (u - c i))
          ((tenScale (equivF i).1.1 / ρ) • (v - c i)) =
          (tenScale (equivF i).1.1 / ρ) * dist u v := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg hratio_pos.le]
      rw [hd_sc] at hlip
      have hk_le : tenScale (equivF i).1.1 ≤ r₀ / 10 := by
        have := dyadicScale_antitone (hF_sub (equivF i).1 (equivF i).2).1
        rw [tenScale_succ] at this
        linarith
      have hratio_le : tenScale (equivF i).1.1 / ρ ≤ N := by
        rw [div_le_iff₀ hρ_pos]
        simp only [ρ]
        have : N * (r₀ / (8 * N)) = r₀ / 8 := by field_simp [hN_pos.ne']
        linarith
      have hLNM : N * M ≤ L := le_max_right _ _
      calc dist (gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i)))
            (gi i ((tenScale (equivF i).1.1 / ρ) • (v - c i)))
          ≤ M * ((tenScale (equivF i).1.1 / ρ) * dist u v) := hlip
        _ ≤ M * (N * dist u v) := by gcongr
        _ = (N * M) * dist u v := by ring
        _ ≤ L * dist u v := by gcongr
    · have h1 : ‖u - c i‖ < ρ := by simpa [Bi, dist_eq_norm] using Metric.mem_ball.mp hui
      have h2 : ‖v - c j‖ < ρ := by simpa [Bi, dist_eq_norm] using Metric.mem_ball.mp hvj
      have hsep := hc_sep i j hij
      have huv_ge : r₀ / (2 * N) ≤ dist u v := by
        rw [dist_eq_norm]
        have htri : ‖c i - c j‖ ≤ ‖u - c i‖ + ‖u - v‖ + ‖v - c j‖ := by
          have h : c i - c j = (c i - u) + (u - v) + (v - c j) := by abel
          rw [h]
          calc ‖(c i - u) + (u - v) + (v - c j)‖
              ≤ ‖(c i - u) + (u - v)‖ + ‖v - c j‖ := norm_add_le _ _
            _ ≤ ‖c i - u‖ + ‖u - v‖ + ‖v - c j‖ := by
                linarith [norm_add_le (c i - u) (u - v)]
            _ = ‖u - c i‖ + ‖u - v‖ + ‖v - c j‖ := by rw [norm_sub_rev]
        have hcalc : r₀ / N - 2 * ρ = 3 * r₀ / (4 * N) := by
          simp only [ρ]; field_simp [hN_pos.ne']; ring
        have hlt : r₀ / (2 * N) ≤ 3 * r₀ / (4 * N) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hgu : dist (gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i))) x₀ ≤ 3 * r₀ := by
        rw [← hf_on_Bi i u hui]
        exact Metric.mem_closedBall.mp (hf_ball u (mem_iUnion.mpr ⟨i, hui⟩))
      have hgv : dist (gi j ((tenScale (equivF j).1.1 / ρ) • (v - c j))) x₀ ≤ 3 * r₀ := by
        rw [← hf_on_Bi j v hvj]
        exact Metric.mem_closedBall.mp (hf_ball v (mem_iUnion.mpr ⟨j, hvj⟩))
      have htri : dist (gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i)))
          (gi j ((tenScale (equivF j).1.1 / ρ) • (v - c j))) ≤ 6 * r₀ := by
        have := dist_triangle (gi i ((tenScale (equivF i).1.1 / ρ) • (u - c i))) x₀
          (gi j ((tenScale (equivF j).1.1 / ρ) • (v - c j)))
        rw [dist_comm x₀] at this
        linarith
      have hL12 : 12 * N ≤ L := le_max_left _ _
      have hprod : 6 * r₀ = (12 * N) * (r₀ / (2 * N)) := by field_simp [hN_pos.ne']; ring
      nlinarith [dist_nonneg (x := u) (y := v)]
  obtain ⟨g, hg_lip, hg_eq, hg_ball⟩ :=
    exists_lipschitzWith_extend_closedBall hf_lip (by positivity : (0 : ℝ) ≤ 3 * r₀) hf_ball
  refine ⟨g, ?_, hg_ball, ?_⟩
  · simpa only [Real.coe_toNNReal _ hL_nn] using hg_lip
  · intro y ⟨hy_cube, hyU⟩
    have hy_in := hF_cov hy_cube
    simp only [mem_iUnion] at hy_in
    obtain ⟨p, hpF, hyp⟩ := hy_in
    let i : Fin F.card := equivF.symm ⟨p, hpF⟩
    have hi_eq : (equivF i).1 = p := by simp [i]
    have hyp' : y ∈ H.cube (equivF i).1.1 (equivF i).1.2 \ U := ⟨by rwa [hi_eq], hyU⟩
    obtain ⟨w, hwB, hgw⟩ := hgi_cov i hyp'
    let u : EuclideanSpace ℝ (Fin n) := c i + (ρ / tenScale (equivF i).1.1) • w
    have hui : u ∈ Bi i := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [u, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hρ_pos.le (tenScale_pos _).le)]
      have hw_lt : ‖w‖ < tenScale (equivF i).1.1 := by
        simpa [dist_zero_right] using Metric.mem_ball.mp hwB
      have hpos := tenScale_pos (equivF i).1.1
      calc ρ / tenScale (equivF i).1.1 * ‖w‖
          < ρ / tenScale (equivF i).1.1 * tenScale (equivF i).1.1 := by gcongr
        _ = ρ := div_mul_cancel₀ ρ hpos.ne'
    have huDom : u ∈ Dom := mem_iUnion.mpr ⟨i, hui⟩
    refine ⟨u, hDom_sub huDom, ?_⟩
    rw [hg_eq u huDom, hf_on_Bi i u hui]
    have hback : (tenScale (equivF i).1.1 / ρ) • (u - c i) = w := by
      simp only [u, add_sub_cancel_left, smul_smul]
      have hsc : tenScale (equivF i).1.1 / ρ * (ρ / tenScale (equivF i).1.1) = 1 := by
        field_simp [hρ_pos.ne', (tenScale_pos (equivF i).1.1).ne']
      rw [hsc, one_smul]
    rwa [hback]

/-- Finite-depth Corona-to-BPLI theorem: for any `K_depth`-layer Corona decomposition `L`,
every cube `(k, x) ∈ L 0` admits a `coronaLipConst n N_branch K_depth`-Lipschitz map
`g : ℝ^n → ℝ^{n+1}` such that `H.cube k x \ U_bottom ⊆ g '' ball 0 (tenScale k)`. -/
theorem exists_lipschitz_cover_of_layeredCorona (hn : 1 ≤ n)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {H : NetHierarchy K}
    (hK : IsClosed K) (hKE : K ⊆ E)
    {ε₂ α : ℝ} (hε₂ : 0 ≤ ε₂) (hεα : 2000 * ε₂ ≤ α) (hα : α ≤ 1 / 8)
    (N_branch K_depth : ℕ)
    (L : Fin (K_depth + 1) → Set (ℕ × EuclideanSpace ℝ (Fin (n + 1))))
    (hstep : ∀ (j : ℕ) (hj : j < K_depth), ∀ p ∈ L ⟨j, by omega⟩,
      IsCoronaLayerStep (E := E) H ε₂ α N_branch (L ⟨j + 1, by omega⟩) p.1 p.2) :
    let U_bot : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      ⋃ p ∈ L ⟨K_depth, Nat.lt_succ_self K_depth⟩, H.cube p.1 p.2
    ∀ (m : ℕ) (hm : m ≤ K_depth), ∀ p ∈ L ⟨K_depth - m, by omega⟩,
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
        LipschitzWith (Real.toNNReal (coronaLipConst n N_branch m)) g ∧
        (∀ u, g u ∈ Metric.closedBall p.2 (3 * tenScale p.1)) ∧
        H.cube p.1 p.2 \ U_bot ⊆ g '' Metric.ball 0 (tenScale p.1) := by
  intro U_bot m
  induction m with
  | zero =>
    intro _ p hp
    refine ⟨fun _ ↦ p.2, ?_, fun _ ↦ Metric.mem_closedBall_self (by
      have := tenScale_pos p.1; positivity), ?_⟩
    · simpa [coronaLipConst] using (LipschitzWith.const p.2).weaken (by positivity)
    · intro y ⟨hy_cube, hy_not⟩
      exfalso
      exact hy_not (mem_biUnion (by simpa using hp) hy_cube)
  | succ m ih =>
    intro hm p hp
    have hlt : K_depth - (m + 1) < K_depth := by omega
    have hidx : K_depth - (m + 1) + 1 = K_depth - m := by omega
    have hst := hstep (K_depth - (m + 1)) hlt p hp
    have hM_pos : 0 < coronaLipConst n N_branch m := coronaLipConst_pos n N_branch m
    have hnext : ∀ q ∈ L ⟨K_depth - (m + 1) + 1, by omega⟩,
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
          LipschitzWith (Real.toNNReal (coronaLipConst n N_branch m)) g ∧
          (∀ u, g u ∈ Metric.closedBall q.2 (3 * tenScale q.1)) ∧
          H.cube q.1 q.2 \ U_bot ⊆ g '' Metric.ball 0 (tenScale q.1) := by
      intro q hq
      refine ih (by omega) q ?_
      convert hq using 2
      exact Fin.ext hidx.symm
    rcases hst with ⟨ν₀, T, hT_next⟩ | ⟨F, hF_card, hF_sub, hF_cov⟩
    · obtain ⟨g, hg_lip, hg_ball, hg_cov⟩ :=
        flatTree_glue_lipschitz hK hKE hε₂ hεα hα T hM_pos
          (fun k' x' hst' ↦ hnext (k', x') (hT_next k' x' hst'))
      refine ⟨g, hg_lip.weaken ?_, hg_ball, hg_cov⟩
      refine Real.toNNReal_mono ?_
      rw [coronaLipConst]
      exact mul_le_mul_of_nonneg_left (max_le_max_left 2500 (le_max_left _ _)) (Real.sqrt_nonneg _)
    · obtain ⟨g, hg_lip, hg_ball, hg_cov⟩ :=
        badStep_glue_lipschitz hn hK hF_card
          (fun q hq ↦ (hF_sub q hq).2) hF_cov hM_pos
          (fun q hq ↦ hnext q (hF_sub q hq).1)
      refine ⟨g, hg_lip.weaken ?_, hg_ball, hg_cov⟩
      refine Real.toNNReal_mono ?_
      rw [coronaLipConst]
      exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
        (Real.sqrt_nonneg _)

end LayeredCoronaBPLI

end MeasureTheory
