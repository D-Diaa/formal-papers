module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Completion

/-!
# Kelley–Urysohn Two-Sided Complete Metric on Polish Topological Groups

This module constructs, for every Polish topological group $G$, a symmetric subadditive
pre-norm $N \colon G \to [0, \infty)$ inducing the topology of $G$ via the left-invariant
metric $d_L(x, y) = N(x^{-1} y)$ (obtained from Birkhoff–Kakutani metrization via
`TopologicalGroup.exists_leftInvariant_metricSpace`) and the two-sided complete compatible
metric $d(x, y) = N(x^{-1} y) + N(x y^{-1})$ (the Kelley–Urysohn construction). All results
are proved under standard Lean axioms.

## Main declarations

- `TopologicalGroup.exists_twoSidedMetric_of_polishGroup`: existence of the Kelley–Urysohn pre-norm
  and two-sided complete compatible metric on any Polish topological group.
- `TopologicalGroup.exists_twoSidedMetric_real`, `TopologicalGroup.exists_twoSidedMetric_circle`:
  concrete non-degenerate instantiations on `Multiplicative ℝ` and `Circle`.
-/

public section

open Set Filter Topology

namespace TopologicalGroup

section KelleyUrysohn

private lemma birkhoffKakutani_prenorm
    (G : Type*) [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    ∃ N : G → ℝ,
      (∀ x : G, 0 ≤ N x) ∧ N 1 = 0 ∧ (∀ x : G, N x⁻¹ = N x) ∧
      (∀ x y : G, N (x * y) ≤ N x + N y) ∧
      (∀ (x : G) (S : Set G),
        S ∈ 𝓝 x ↔ ∃ r > 0, ∀ y : G, N (x⁻¹ * y) + N ((x⁻¹)⁻¹ * y⁻¹) < r → y ∈ S) := by
  let mG := TopologicalSpace.upgradeIsCompletelyMetrizable G
  have : FirstCountableTopology G := by let := mG; infer_instance
  have : T0Space G := by let := mG; infer_instance
  obtain ⟨mL, hmL_unif, hmL_inv⟩ := exists_leftInvariant_metricSpace (G := G)
  have hmL_top : mL.toUniformSpace.toTopologicalSpace = t := by
    rw [hmL_unif]; rfl
  let dL : G → G → ℝ := @dist G mL.toDist
  let N : G → ℝ := fun x ↦ dL 1 x
  have hN_nonneg : ∀ x : G, 0 ≤ N x := fun x ↦ @dist_nonneg G mL.toPseudoMetricSpace 1 x
  have hN_one : N 1 = 0 := @dist_self G mL.toPseudoMetricSpace 1
  have hN_inv : ∀ x : G, N x⁻¹ = N x := fun x ↦ by
    calc dL 1 x⁻¹ = dL (x * 1) (x * x⁻¹) := (hmL_inv 1 x⁻¹ x).symm
      _ = dL x 1 := by rw [mul_one, mul_inv_cancel]
      _ = dL 1 x := @dist_comm G mL.toPseudoMetricSpace x 1
  have hN_mul_le : ∀ x y : G, N (x * y) ≤ N x + N y := fun x y ↦ by
    calc dL 1 (x * y) ≤ dL 1 x + dL x (x * y) :=
          @dist_triangle G mL.toPseudoMetricSpace 1 x (x * y)
      _ = dL 1 x + dL (x * 1) (x * y) := by rw [mul_one]
      _ = dL 1 x + dL 1 y := congrArg (dL 1 x + ·) (hmL_inv 1 y x)
  have hN_eq_dL : ∀ x y : G, N (x⁻¹ * y) = dL x y := fun x y ↦ by
    calc dL 1 (x⁻¹ * y) = dL (x * 1) (x * (x⁻¹ * y)) := (hmL_inv 1 (x⁻¹ * y) x).symm
      _ = dL x y := by rw [mul_one, mul_inv_cancel_left]
  have hdL_nhds : ∀ (x : G) (S : Set G), S ∈ 𝓝 x ↔ ∃ r > 0, ∀ y : G, dL x y < r → y ∈ S := by
    intro x S
    have hmem := @Metric.mem_nhds_iff G mL.toPseudoMetricSpace x S
    rw [hmL_top] at hmem
    rw [hmem]
    refine exists_congr fun r ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
    have hcomm : dL y x = dL x y := @dist_comm G mL.toPseudoMetricSpace y x
    change (dL y x < r → y ∈ S) ↔ (dL x y < r → y ∈ S)
    rw [hcomm]
  have hd_nhds_iff : ∀ (x : G) (S : Set G),
      S ∈ 𝓝 x ↔ ∃ r > 0, ∀ y : G, N (x⁻¹ * y) + N ((x⁻¹)⁻¹ * y⁻¹) < r → y ∈ S := by
    intro x S
    constructor
    · intro hS
      obtain ⟨r, hr, hsub⟩ := (hdL_nhds x S).mp hS
      refine ⟨r, hr, fun y hy ↦ hsub y ?_⟩
      rw [hN_eq_dL] at hy
      linarith [hN_nonneg ((x⁻¹)⁻¹ * y⁻¹)]
    · rintro ⟨r, hr, hsub⟩
      have h1 : {y : G | dL x y < r / 2} ∈ 𝓝 x :=
        (hdL_nhds x _).mpr ⟨r / 2, by positivity, fun _ hy ↦ hy⟩
      have h2_inv : {z : G | dL x⁻¹ z < r / 2} ∈ 𝓝 x⁻¹ :=
        (hdL_nhds x⁻¹ _).mpr ⟨r / 2, by positivity, fun _ hz ↦ hz⟩
      have h2 : {y : G | dL x⁻¹ y⁻¹ < r / 2} ∈ 𝓝 x :=
        continuous_inv.continuousAt.preimage_mem_nhds h2_inv
      refine Filter.mem_of_superset (Filter.inter_mem h1 h2) fun y ⟨hy1, hy2⟩ ↦ hsub y ?_
      rw [hN_eq_dL x y, hN_eq_dL x⁻¹ y⁻¹]
      have hy1' : dL x y < r / 2 := hy1
      have hy2' : dL x⁻¹ y⁻¹ < r / 2 := hy2
      linarith
  exact ⟨N, hN_nonneg, hN_one, hN_inv, hN_mul_le, hd_nhds_iff⟩

/-- **Kelley–Urysohn two-sided complete metric on a Polish topological group**: every Polish
topological group `G` admits a symmetric subadditive pre-norm `N : G → ℝ` such that
`d_L x y = N (x⁻¹ * y)` is a compatible left-invariant metric and
`d x y = d_L x y + d_L x⁻¹ y⁻¹` is a complete compatible metric on `G`. -/
theorem exists_twoSidedMetric_of_polishGroup
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    ∃ (N : G → ℝ) (d_L d : G → G → ℝ),
      (∀ x : G, 0 ≤ N x) ∧ N 1 = 0 ∧ (∀ x : G, N x⁻¹ = N x) ∧
      (∀ x y : G, N (x * y) ≤ N x + N y) ∧
      (∀ x y : G, d_L x y = N (x⁻¹ * y)) ∧
      (∀ x y : G, 0 ≤ d_L x y) ∧ (∀ x : G, d_L x x = 0) ∧
      (∀ x y : G, d_L x y = d_L y x) ∧ (∀ x y z : G, d_L x z ≤ d_L x y + d_L y z) ∧
      (∀ x y : G, d x y = d_L x y + d_L x⁻¹ y⁻¹) ∧
      (∀ x y : G, 0 ≤ d x y) ∧ (∀ x : G, d x x = 0) ∧
      (∀ x y : G, d x y = d y x) ∧ (∀ x y z : G, d x z ≤ d x y + d y z) ∧
      (∀ (x : G) (S : Set G), S ∈ 𝓝 x ↔ ∃ r > 0, ∀ y : G, d x y < r → y ∈ S) ∧
      (∀ p : ℕ → G, (∀ ε > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ k ≥ N₀, d (p m) (p k) < ε) →
        ∃ g : G, Tendsto p atTop (𝓝 g)) := by
  let mG := TopologicalSpace.upgradeIsCompletelyMetrizable G
  let := mG
  obtain ⟨N, hN_nonneg, hN_one, hN_inv, hN_mul_le, hd_nhds_iff⟩ := birkhoffKakutani_prenorm G
  let d_L (x y : G) : ℝ := N (x⁻¹ * y)
  have hdL_nonneg : ∀ x y : G, 0 ≤ d_L x y := fun x y ↦ hN_nonneg _
  have hdL_self : ∀ x : G, d_L x x = 0 := fun x ↦ by simp [d_L, hN_one]
  have hdL_symm : ∀ x y : G, d_L x y = d_L y x := fun x y ↦ by
    dsimp [d_L]; rw [← hN_inv (x⁻¹ * y), mul_inv_rev, inv_inv]
  have hdL_triangle : ∀ x y z : G, d_L x z ≤ d_L x y + d_L y z := fun x y z ↦ by
    dsimp [d_L]; calc N (x⁻¹ * z) = N ((x⁻¹ * y) * (y⁻¹ * z)) := by group
      _ ≤ N (x⁻¹ * y) + N (y⁻¹ * z) := hN_mul_le _ _
  let d (x y : G) : ℝ := d_L x y + d_L x⁻¹ y⁻¹
  have hd_nonneg : ∀ x y : G, 0 ≤ d x y :=
    fun x y ↦ add_nonneg (hdL_nonneg x y) (hdL_nonneg x⁻¹ y⁻¹)
  have hd_self : ∀ x : G, d x x = 0 := fun x ↦ by simp [d, hdL_self]
  have hd_symm : ∀ x y : G, d x y = d y x := fun x y ↦ by simp [d, hdL_symm]
  have hd_triangle : ∀ x y z : G, d x z ≤ d x y + d y z := fun x y z ↦ by
    dsimp [d]; linarith [hdL_triangle x y z, hdL_triangle x⁻¹ y⁻¹ z⁻¹]
  have hd_cauchy_tendsto : ∀ p : ℕ → G,
      (∀ ε > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ k ≥ N₀, d (p m) (p k) < ε) →
      ∃ g : G, Tendsto p atTop (𝓝 g) := by
    intro p hp
    have hd_def : ∀ x y : G, d x y = d_L x y + d_L x⁻¹ y⁻¹ := fun _ _ ↦ rfl
    have hopen_dL : ∀ r : ℝ, IsOpen {z : G | d_L 1 z < r} := fun r ↦ by
      rw [isOpen_iff_mem_nhds]; intro z hz; rw [hd_nhds_iff]
      refine ⟨r - d_L 1 z, sub_pos.mpr hz, fun y hy ↦ ?_⟩
      have h2 : d_L z y ≤ d z y := by rw [hd_def]; exact le_add_of_nonneg_right (hdL_nonneg _ _)
      change d_L 1 y < r; linarith [hdL_triangle 1 z y]
    let : MetricSpace G := mG.toMetricSpace
    let : CompleteSpace G := mG.toCompleteSpace
    let instPM : PseudoMetricSpace (G ⊕ Empty) :=
      { dist := fun a b ↦ match a, b with | .inl x, .inl y => d x y
        dist_self := fun | .inl x => hd_self x
        dist_comm := fun | .inl x, .inl y => hd_symm x y
        dist_triangle := fun | .inl x, .inl y, .inl z => hd_triangle x y z
        edist_dist := fun
          | .inl x, .inl y => (ENNReal.ofReal_eq_coe_nnreal (hd_nonneg x y)).symm }
    let Ghat := @UniformSpace.Completion (G ⊕ Empty) instPM.toUniformSpace
    let : MetricSpace Ghat := @UniformSpace.Completion.instMetricSpace (G ⊕ Empty) instPM
    let coeG : G → Ghat := fun x ↦ @UniformSpace.Completion.coe' (G ⊕ Empty) instPM.toUniformSpace
      (Sum.inl x)
    have hdist_coe : ∀ x y : G, dist (coeG x) (coeG y) = d x y := fun x y ↦ by
      exact @UniformSpace.Completion.dist_eq (G ⊕ Empty) instPM (Sum.inl x) (Sum.inl y)
    have hdense_coe : DenseRange coeG := by
      have hsurj : Function.Surjective (Sum.inl : G → G ⊕ Empty) := fun | .inl x => ⟨x, rfl⟩
      have hrange : Set.range coeG =
          Set.range (@UniformSpace.Completion.coe' (G ⊕ Empty) instPM.toUniformSpace) := by
        change Set.range
          ((@UniformSpace.Completion.coe' (G ⊕ Empty) instPM.toUniformSpace) ∘ Sum.inl) = _
        rw [Set.range_comp, hsurj.range_eq, Set.image_univ]
      rw [DenseRange, hrange]
      exact @UniformSpace.Completion.denseRange_coe (G ⊕ Empty) instPM.toUniformSpace
    have hp_hat : CauchySeq (fun n ↦ coeG (p n)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N₀, hN₀⟩ := hp ε hε
      exact ⟨N₀, fun m hm k hk ↦ by rw [hdist_coe]; exact hN₀ m hm k hk⟩
    obtain ⟨g_hat, hg_hat⟩ := cauchySeq_tendsto_of_complete hp_hat
    have hrange_gδ : IsGδ (Set.range coeG) := by
      let O (k : ℕ) : Set Ghat :=
        ⋃ (x : G) (r : ℝ) (_ : 0 < r) (_ : r ≤ (1 / 2 : ℝ) ^ k)
          (_ : ∀ y : G, d x y < r → dist x y < (1 / 2 : ℝ) ^ k), Metric.ball (coeG x) (r / 2)
      have hO_open : ∀ k : ℕ, IsOpen (O k) := fun k ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
        isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
      have heq_range : Set.range coeG = ⋂ k : ℕ, O k := by
        ext z; constructor
        · rintro ⟨x, rfl⟩; rw [Set.mem_iInter]; intro k
          obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := (hd_nhds_iff x (Metric.ball x ((1 / 2 : ℝ) ^ k))).mp
            (Metric.ball_mem_nhds x (by positivity))
          let r := min r₀ ((1 / 2 : ℝ) ^ k)
          have hr_pos' : 0 < r := lt_min hr₀_pos (by positivity)
          simp only [O, Set.mem_iUnion]
          exact ⟨x, r, hr_pos', min_le_right _ _,
            fun y hy ↦ Metric.mem_ball'.mp (hr₀_sub y (lt_of_lt_of_le hy (min_le_left _ _))),
            Metric.mem_ball_self (by positivity)⟩
        · intro hz; rw [Set.mem_iInter] at hz
          choose x_seq r_seq hr_pos hr_le hr_dist hz_ball using fun k : ℕ ↦ by
            simpa only [O, Set.mem_iUnion] using hz k
          have hx_cauchy : CauchySeq x_seq := by
            rw [Metric.cauchySeq_iff]; intro ε hε
            obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
            refine ⟨N, fun i hi j hj ↦ ?_⟩
            wlog hij : i ≤ j generalizing i j
            · rw [dist_comm]; exact this j hj i hi (le_of_not_ge hij)
            have hd_ij : d (x_seq i) (x_seq j) < r_seq i / 2 + r_seq j / 2 := by
              rw [← hdist_coe]
              have h1 : dist (coeG (x_seq i)) z < r_seq i / 2 := by
                rw [dist_comm]; exact Metric.mem_ball.mp (hz_ball i)
              linarith [dist_triangle (coeG (x_seq i)) z (coeG (x_seq j)),
                Metric.mem_ball.mp (hz_ball j)]
            have hdist_ij : dist (x_seq i) (x_seq j) < (1 / 2 : ℝ) ^ i := by
              rcases le_or_gt (r_seq j) (r_seq i) with hle | hlt
              · exact hr_dist i (x_seq j) (by linarith)
              · rw [dist_comm]
                rw [hd_symm] at hd_ij
                exact (hr_dist j (x_seq i) (by linarith)).trans_le
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)
            exact lt_of_lt_of_le (lt_of_lt_of_le hdist_ij
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)) hN.le
          obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
          refine ⟨x, tendsto_nhds_unique (f := fun k ↦ coeG (x_seq k)) (l := Filter.atTop) ?_ ?_⟩
          · refine tendsto_iff_dist_tendsto_zero.mpr ?_
            simp_rw [hdist_coe]; rw [Metric.tendsto_nhds]
            intro ε hε
            have hopen : IsOpen {y : G | d x y < ε} := by
              rw [isOpen_iff_mem_nhds]; intro y hy; rw [hd_nhds_iff]
              refine ⟨ε - d x y, sub_pos.mpr hy, fun w hw ↦ ?_⟩
              change d x w < ε; linarith [hd_triangle x y w]
            have hmem_nhds : {y : G | d x y < ε} ∈ 𝓝 x :=
              hopen.mem_nhds (by change d x x < ε; rw [hd_self]; exact hε)
            filter_upwards [hx_lim.eventually hmem_nhds] with k hk
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg _ _), hd_symm]
            exact hk
          · rw [tendsto_iff_dist_tendsto_zero]
            refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
            have h1 : dist (coeG (x_seq k)) z < r_seq k / 2 := by
              rw [dist_comm]; exact Metric.mem_ball.mp (hz_ball k)
            have h2 := hr_le k; have h3 := hr_pos k; linarith
      exact isGδ_iff_eq_iInter_nat.mpr ⟨O, hO_open, heq_range⟩
    have hmul_seq_cauchy : ∀ (a b : ℕ → G), CauchySeq (fun n ↦ coeG (a n)) →
        CauchySeq (fun n ↦ coeG (b n)) → CauchySeq (fun n ↦ coeG (a n * b n)) := by
      intro a b ha hb
      have ha' := Metric.cauchySeq_iff.mp ha
      have hb' := Metric.cauchySeq_iff.mp hb
      rw [Metric.cauchySeq_iff]; intro ε hε
      have h1_mem : ∀ r > 0, {w : G | d_L 1 w < r} ∈ 𝓝 (1 : G) := fun r hr ↦
        (hopen_dL r).mem_nhds (by change d_L 1 1 < r; rw [hdL_self]; exact hr)
      have h1_inv_mem : {w : G | d_L 1 w⁻¹ < ε / 4} ∈ 𝓝 (1 : G) := by
        change Inv.inv ⁻¹' {w : G | d_L 1 w < ε / 4} ∈ 𝓝 (1 : G)
        exact continuous_inv.continuousAt (x := (1 : G)).preimage_mem_nhds
          (by simpa [inv_one] using h1_mem (ε / 4) (by positivity))
      have hconj_uw : (fun q : G × G ↦ q.1⁻¹ * q.2 * q.1) ⁻¹'
          ({w : G | d_L 1 w < ε / 4} ∩ {w : G | d_L 1 (w⁻¹) < ε / 4}) ∈ 𝓝 ((1 : G), (1 : G)) :=
        (((continuous_fst.inv.mul continuous_snd).mul
          continuous_fst).continuousAt).preimage_mem_nhds
          (by simpa using Filter.inter_mem (h1_mem (ε / 4) (by positivity)) h1_inv_mem)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hconj_uw
      obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hconj_uw
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := (hd_nhds_iff 1 U₁).mp hU₁
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := (hd_nhds_iff 1 U₂).mp hU₂
      obtain ⟨N₁, hN₁⟩ := ha' (δ₁ / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hb' (δ₁ / 2) (by positivity)
      let N₀ := max N₁ N₂; let a₀ := a N₀; let b₀ := b N₀
      have hconj_b0 : {w : G | d_L 1 (b₀⁻¹ * w * b₀) < δ₂ / 2} ∈ 𝓝 (1 : G) := by
        change (fun w : G ↦ b₀⁻¹ * w * b₀) ⁻¹' {w : G | d_L 1 w < δ₂ / 2} ∈ 𝓝 (1 : G)
        exact (((continuous_const_mul b₀⁻¹).mul_const b₀).continuousAt
          (x := (1 : G))).preimage_mem_nhds
          (by simpa [mul_one, inv_mul_cancel] using h1_mem (δ₂ / 2) (by positivity))
      have hconj_a0 : {w : G | d_L 1 (a₀ * w * a₀⁻¹) < δ₂ / 2} ∈ 𝓝 (1 : G) := by
        change (fun w : G ↦ a₀ * w * a₀⁻¹) ⁻¹' {w : G | d_L 1 w < δ₂ / 2} ∈ 𝓝 (1 : G)
        exact (((continuous_const_mul a₀).mul_const a₀⁻¹).continuousAt
          (x := (1 : G))).preimage_mem_nhds
          (by simpa [mul_one, mul_inv_cancel] using h1_mem (δ₂ / 2) (by positivity))
      obtain ⟨δ₃, hδ₃, hδ₃_sub⟩ := (hd_nhds_iff 1
        ({w : G | d_L 1 (b₀⁻¹ * w * b₀) < δ₂ / 2} ∩
          {w : G | d_L 1 (a₀ * w * a₀⁻¹) < δ₂ / 2})).mp (Filter.inter_mem hconj_b0 hconj_a0)
      obtain ⟨M₁, hM₁⟩ := ha' (min (δ₃ / 2) (ε / 8)) (by positivity)
      obtain ⟨M₂, hM₂⟩ := hb' (min (δ₃ / 2) (ε / 8)) (by positivity)
      let M := max N₀ (max M₁ M₂)
      refine ⟨M, fun n hn m hm ↦ ?_⟩; rw [hdist_coe, hd_def]
      have hb_n0 : d b₀ (b n) < δ₁ / 2 := by
        rw [← hdist_coe]
        exact hN₂ N₀ (le_max_right N₁ N₂) n
          ((le_max_right N₁ N₂).trans ((le_max_left N₀ _).trans hn))
      have ha_n0 : d a₀ (a n) < δ₁ / 2 := by
        rw [← hdist_coe]
        exact hN₁ N₀ (le_max_left N₁ N₂) n
          ((le_max_left N₁ N₂).trans ((le_max_left N₀ _).trans hn))
      have ha_nm : d (a n) (a m) < min (δ₃ / 2) (ε / 8) := by
        rw [← hdist_coe]; exact hM₁ n ((le_max_left M₁ M₂).trans ((le_max_right N₀ _).trans hn))
          m ((le_max_left M₁ M₂).trans ((le_max_right N₀ _).trans hm))
      have hb_nm : d (b n) (b m) < min (δ₃ / 2) (ε / 8) := by
        rw [← hdist_coe]; exact hM₂ n ((le_max_right M₁ M₂).trans ((le_max_right N₀ _).trans hn))
          m ((le_max_right M₁ M₂).trans ((le_max_right N₀ _).trans hm))
      have hd1_inv : ∀ g : G, d 1 g⁻¹ = d 1 g := fun g ↦ by
        change N (1⁻¹ * g⁻¹) + N ((1⁻¹)⁻¹ * (g⁻¹)⁻¹) = N (1⁻¹ * g) + N ((1⁻¹)⁻¹ * g⁻¹)
        simp only [inv_one, one_mul, inv_inv, add_comm]
      have hd1_bound : ∀ x y : G, d 1 (x⁻¹ * y) ≤ 2 * d x y := fun x y ↦ by
        have h1 : d_L 1 (x⁻¹ * y) = d_L x y := by dsimp [d_L]; rw [inv_one, one_mul]
        have h2 : d_L 1⁻¹ (x⁻¹ * y)⁻¹ = d_L x y := by
          simp only [d_L, inv_one, one_mul, hN_inv]
        have hle : d_L x y ≤ d x y := by rw [hd_def]; exact le_add_of_nonneg_right (hdL_nonneg _ _)
        change d_L 1 (x⁻¹ * y) + d_L 1⁻¹ (x⁻¹ * y)⁻¹ ≤ 2 * d x y
        linarith
      have hd1_bound_rev : ∀ x y : G, d 1 (x * y⁻¹) ≤ 2 * d x y := fun x y ↦ by
        have h1 : d_L 1 (x * y⁻¹) = d_L x⁻¹ y⁻¹ := by dsimp [d_L]; rw [inv_one, one_mul, inv_inv]
        have h2 : d_L 1⁻¹ (x * y⁻¹)⁻¹ = d_L x⁻¹ y⁻¹ := by
          simp only [d_L, inv_one, one_mul, inv_inv, hN_inv]
        have hle : d_L x⁻¹ y⁻¹ ≤ d x y := by
          rw [hd_def]; exact le_add_of_nonneg_left (hdL_nonneg _ _)
        change d_L 1 (x * y⁻¹) + d_L 1⁻¹ (x * y⁻¹)⁻¹ ≤ 2 * d x y
        linarith
      have h_bn_U1 : b₀⁻¹ * b n ∈ U₁ :=
        hδ₁_sub _ ((hd1_bound b₀ (b n)).trans_lt (by linarith))
      have h_an_U1 : a₀ * (a n)⁻¹ ∈ U₁ :=
        hδ₁_sub _ ((hd1_bound_rev a₀ (a n)).trans_lt (by linarith))
      have h_anm_d3 : d 1 ((a n)⁻¹ * a m) < δ₃ :=
        (hd1_bound (a n) (a m)).trans_lt (by linarith [lt_of_lt_of_le ha_nm (min_le_left _ _)])
      have h_bnm_d3 : d 1 (b n * (b m)⁻¹) < δ₃ :=
        (hd1_bound_rev (b n) (b m)).trans_lt (by linarith [lt_of_lt_of_le hb_nm (min_le_left _ _)])
      have hconj1 : d_L 1 ((b n)⁻¹ * ((a n)⁻¹ * a m) * b n) < ε / 4 := by
        have hmem_u2 : b₀⁻¹ * ((a n)⁻¹ * a m) * b₀ ∈ U₂ := by
          refine hδ₂_sub _ ?_
          change d_L 1 (b₀⁻¹ * ((a n)⁻¹ * a m) * b₀) +
            d_L 1⁻¹ (b₀⁻¹ * ((a n)⁻¹ * a m) * b₀)⁻¹ < δ₂
          have hinv_eq : (b₀⁻¹ * ((a n)⁻¹ * a m) * b₀)⁻¹ = b₀⁻¹ * ((a n)⁻¹ * a m)⁻¹ * b₀ := by group
          have h_anm_inv_d3 : d 1 ((a n)⁻¹ * a m)⁻¹ < δ₃ := (hd1_inv _).symm ▸ h_anm_d3
          have h1 : d_L 1 (b₀⁻¹ * ((a n)⁻¹ * a m) * b₀) < δ₂ / 2 := (hδ₃_sub _ h_anm_d3).1
          have h2 : d_L 1 (b₀⁻¹ * ((a n)⁻¹ * a m)⁻¹ * b₀) < δ₂ / 2 := (hδ₃_sub _ h_anm_inv_d3).1
          rw [inv_one, hinv_eq]; linarith
        have h_prod := (hU_sub (mk_mem_prod h_bn_U1 hmem_u2)).1
        change d_L 1 ((b₀⁻¹ * b n)⁻¹ * (b₀⁻¹ * ((a n)⁻¹ * a m) * b₀) * (b₀⁻¹ * b n)) < ε / 4
          at h_prod
        rwa [show (b₀⁻¹ * b n)⁻¹ * (b₀⁻¹ * ((a n)⁻¹ * a m) * b₀) * (b₀⁻¹ * b n) =
          (b n)⁻¹ * ((a n)⁻¹ * a m) * b n by group] at h_prod
      have hconj2 : d_L 1 (a n * (b n * (b m)⁻¹) * (a n)⁻¹) < ε / 4 := by
        have hmem_u2 : a₀ * (b n * (b m)⁻¹) * a₀⁻¹ ∈ U₂ := by
          refine hδ₂_sub _ ?_
          change d_L 1 (a₀ * (b n * (b m)⁻¹) * a₀⁻¹) +
            d_L 1⁻¹ (a₀ * (b n * (b m)⁻¹) * a₀⁻¹)⁻¹ < δ₂
          have hinv_eq : (a₀ * (b n * (b m)⁻¹) * a₀⁻¹)⁻¹ = a₀ * (b n * (b m)⁻¹)⁻¹ * a₀⁻¹ := by group
          have h_bnm_inv_d3 : d 1 (b n * (b m)⁻¹)⁻¹ < δ₃ := (hd1_inv _).symm ▸ h_bnm_d3
          have h1 : d_L 1 (a₀ * (b n * (b m)⁻¹) * a₀⁻¹) < δ₂ / 2 := (hδ₃_sub _ h_bnm_d3).2
          have h2 : d_L 1 (a₀ * (b n * (b m)⁻¹)⁻¹ * a₀⁻¹) < δ₂ / 2 := (hδ₃_sub _ h_bnm_inv_d3).2
          rw [inv_one, hinv_eq]; linarith
        have h_prod := (hU_sub (mk_mem_prod h_an_U1 hmem_u2)).1
        change d_L 1 ((a₀ * (a n)⁻¹)⁻¹ * (a₀ * (b n * (b m)⁻¹) * a₀⁻¹) * (a₀ * (a n)⁻¹)) < ε / 4
          at h_prod
        rwa [show (a₀ * (a n)⁻¹)⁻¹ * (a₀ * (b n * (b m)⁻¹) * a₀⁻¹) * (a₀ * (a n)⁻¹) =
          a n * (b n * (b m)⁻¹) * (a n)⁻¹ by group] at h_prod
      have h_left : d_L (a n * b n) (a m * b m) < ε / 2 := by
        have h1 := hdL_triangle (a n * b n)
          ((a n * b n) * ((b n)⁻¹ * ((a n)⁻¹ * a m) * b n)) (a m * b m)
        have h2 : d_L (a n * b n) ((a n * b n) * ((b n)⁻¹ * ((a n)⁻¹ * a m) * b n)) =
            d_L 1 ((b n)⁻¹ * ((a n)⁻¹ * a m) * b n) := by dsimp [d_L]; congr 1; group
        have h3 : d_L ((a n * b n) * ((b n)⁻¹ * ((a n)⁻¹ * a m) * b n)) (a m * b m) =
            d_L (b n) (b m) := by dsimp [d_L]; congr 1; group
        have h_bnm_l : d_L (b n) (b m) < ε / 8 := by
          have : d_L (b n) (b m) ≤ d (b n) (b m) := by
            rw [hd_def]; exact le_add_of_nonneg_right (hdL_nonneg _ _)
          linarith [lt_of_lt_of_le hb_nm (min_le_right _ _)]
        linarith
      have h_right : d_L (a n * b n)⁻¹ (a m * b m)⁻¹ < ε / 2 := by
        have h1 := hdL_triangle (a n * b n)⁻¹
          ((a n * b n)⁻¹ * (a n * (b n * (b m)⁻¹) * (a n)⁻¹)) (a m * b m)⁻¹
        have h2 : d_L (a n * b n)⁻¹ ((a n * b n)⁻¹ * (a n * (b n * (b m)⁻¹) * (a n)⁻¹)) =
            d_L 1 (a n * (b n * (b m)⁻¹) * (a n)⁻¹) := by dsimp [d_L]; congr 1; group
        have h3 : d_L ((a n * b n)⁻¹ * (a n * (b n * (b m)⁻¹) * (a n)⁻¹)) (a m * b m)⁻¹ =
            d_L (a n)⁻¹ (a m)⁻¹ := by dsimp [d_L]; congr 1; group
        have h_anm_r : d_L (a n)⁻¹ (a m)⁻¹ < ε / 8 := by
          have : d_L (a n)⁻¹ (a m)⁻¹ ≤ d (a n) (a m) := by
            rw [hd_def]; exact le_add_of_nonneg_left (hdL_nonneg _ _)
          linarith [lt_of_lt_of_le ha_nm (min_le_right _ _)]
        linarith
      linarith
    have : Nonempty Ghat := ⟨coeG 1⟩
    have hex_approx : ∀ z : Ghat, ∃ a : ℕ → G, Tendsto (fun n ↦ coeG (a n)) atTop (𝓝 z) := by
      intro z
      choose a ha using fun n : ℕ ↦
        Metric.denseRange_iff.mp hdense_coe z ((1 / 2 : ℝ) ^ n) (by positivity)
      refine ⟨a, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [dist_comm]; exact (ha n).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)))⟩
    let invSum : G ⊕ Empty → G ⊕ Empty := fun | .inl x => .inl x⁻¹
    have hinvSum_uc : @UniformContinuous (G ⊕ Empty) (G ⊕ Empty)
        instPM.toUniformSpace instPM.toUniformSpace invSum := by
      rw [@Metric.uniformContinuous_iff (G ⊕ Empty) (G ⊕ Empty) instPM instPM]
      intro ε hε
      refine ⟨ε, hε, fun {a b} hab ↦ ?_⟩
      cases a with
      | inl x =>
        cases b with
        | inl y =>
          change d x⁻¹ y⁻¹ < ε
          have heq : d x⁻¹ y⁻¹ = d x y := by rw [hd_def, hd_def, inv_inv, inv_inv, add_comm]
          rwa [heq]
        | inr e => exact e.elim
      | inr e => exact e.elim
    let invG : Ghat → Ghat := @UniformSpace.Completion.map (G ⊕ Empty) instPM.toUniformSpace
      (G ⊕ Empty) instPM.toUniformSpace invSum
    have hinvG_coe : ∀ x : G, invG (coeG x) = coeG x⁻¹ := fun x ↦
      @UniformSpace.Completion.map_coe (G ⊕ Empty) instPM.toUniformSpace
        (G ⊕ Empty) instPM.toUniformSpace invSum hinvSum_uc (.inl x)
    have hinvG_cont : Continuous invG :=
      @UniformSpace.Completion.continuous_map (G ⊕ Empty) instPM.toUniformSpace
        (G ⊕ Empty) instPM.toUniformSpace invSum
    have hinvG_inv : ∀ z : Ghat, invG (invG z) = z := fun z ↦ by
      obtain ⟨a, ha⟩ := hex_approx z
      have h1 : Tendsto (fun n ↦ invG (invG (coeG (a n)))) atTop (𝓝 (invG (invG z))) :=
        (hinvG_cont.comp hinvG_cont).continuousAt.tendsto.comp ha
      have h2 : (fun n ↦ invG (invG (coeG (a n)))) = (fun n ↦ coeG (a n)) := by
        ext n; rw [hinvG_coe, hinvG_coe, inv_inv]
      rw [h2] at h1; exact tendsto_nhds_unique h1 ha
    let mulHat (z₁ z₂ : Ghat) : Ghat :=
      limUnder Filter.atTop (fun n ↦ coeG ((hex_approx z₁).choose n * (hex_approx z₂).choose n))
    have hmulHat_lim : ∀ (z₁ z₂ : Ghat) (a b : ℕ → G),
        Tendsto (fun n ↦ coeG (a n)) atTop (𝓝 z₁) → Tendsto (fun n ↦ coeG (b n)) atTop (𝓝 z₂) →
        Tendsto (fun n ↦ coeG (a n * b n)) atTop (𝓝 (mulHat z₁ z₂)) := by
      intro z₁ z₂ a b ha hb
      let a' := (hex_approx z₁).choose; let b' := (hex_approx z₂).choose
      have ha' := (hex_approx z₁).choose_spec; have hb' := (hex_approx z₂).choose_spec
      have hlim' := (hmul_seq_cauchy a' b' ha'.cauchySeq hb'.cauchySeq).tendsto_limUnder
      let a_mix : ℕ → G := fun n ↦ if Even n then a (n / 2) else a' (n / 2)
      let b_mix : ℕ → G := fun n ↦ if Even n then b (n / 2) else b' (n / 2)
      have ha_mix : Tendsto (fun n ↦ coeG (a_mix n)) atTop (𝓝 z₁) := by
        rw [Metric.tendsto_nhds] at ha ha' ⊢; intro ε hε
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ha ε hε)
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (ha' ε hε)
        refine Filter.eventually_atTop.mpr ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
        dsimp [a_mix]; split_ifs
        · exact hN₁ (n / 2) (by omega)
        · exact hN₂ (n / 2) (by omega)
      have hb_mix : Tendsto (fun n ↦ coeG (b_mix n)) atTop (𝓝 z₂) := by
        rw [Metric.tendsto_nhds] at hb hb' ⊢; intro ε hε
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hb ε hε)
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hb' ε hε)
        refine Filter.eventually_atTop.mpr ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
        dsimp [b_mix]; split_ifs
        · exact hN₁ (n / 2) (by omega)
        · exact hN₂ (n / 2) (by omega)
      obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
        (hmul_seq_cauchy a_mix b_mix ha_mix.cauchySeq hb_mix.cauchySeq)
      have hodd_tendsto : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
      have hev_tendsto : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
      have hw_eq : w = mulHat z₁ z₂ := by
        refine tendsto_nhds_unique (hw.comp hodd_tendsto) ?_
        have hsub : (fun k ↦ coeG (a_mix (2 * k + 1) * b_mix (2 * k + 1))) =
            (fun k ↦ coeG (a' k * b' k)) := by
          ext k
          have hodd : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp only [a_mix, b_mix, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hdiv]
        dsimp only [mulHat]; simpa only [Function.comp_def, hsub] using hlim'
      rw [← hw_eq]
      have hev_sub : (fun k ↦ coeG (a_mix (2 * k) * b_mix (2 * k))) =
          (fun k ↦ coeG (a k * b k)) := by
        ext k
        have hev : Even (2 * k) := ⟨k, by omega⟩
        have hdiv : 2 * k / 2 = k := by omega
        simp only [a_mix, b_mix, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv]
      simpa only [Function.comp_def, hev_sub] using hw.comp hev_tendsto
    have hmulHat_coe : ∀ x y : G, mulHat (coeG x) (coeG y) = coeG (x * y) := fun x y ↦
      tendsto_nhds_unique (hmulHat_lim (coeG x) (coeG y) (fun _ ↦ x) (fun _ ↦ y)
        tendsto_const_nhds tendsto_const_nhds) tendsto_const_nhds
    have hmulHat_assoc : ∀ z₁ z₂ z₃ : Ghat,
        mulHat (mulHat z₁ z₂) z₃ = mulHat z₁ (mulHat z₂ z₃) := by
      intro z₁ z₂ z₃
      obtain ⟨a, ha⟩ := hex_approx z₁
      obtain ⟨b, hb⟩ := hex_approx z₂
      obtain ⟨c, hc⟩ := hex_approx z₃
      have h1 := hmulHat_lim (mulHat z₁ z₂) z₃ (fun n ↦ a n * b n) c
        (hmulHat_lim z₁ z₂ a b ha hb) hc
      have h2 := hmulHat_lim z₁ (mulHat z₂ z₃) a (fun n ↦ b n * c n) ha
        (hmulHat_lim z₂ z₃ b c hb hc)
      simp_rw [mul_assoc] at h1; exact tendsto_nhds_unique h1 h2
    have hmulHat_one_left : ∀ z : Ghat, mulHat (coeG 1) z = z := by
      intro z; obtain ⟨a, ha⟩ := hex_approx z
      have h1 := hmulHat_lim (coeG 1) z (fun _ ↦ 1) a tendsto_const_nhds ha
      simp_rw [one_mul] at h1; exact tendsto_nhds_unique h1 ha
    have hmulHat_inv_left : ∀ z : Ghat, mulHat (invG z) z = coeG 1 := by
      intro z; obtain ⟨a, ha⟩ := hex_approx z
      have hinv : Tendsto (fun n ↦ coeG (a n)⁻¹) atTop (𝓝 (invG z)) := by
        simpa only [Function.comp_def, hinvG_coe] using hinvG_cont.continuousAt.tendsto.comp ha
      have h1 := hmulHat_lim (invG z) z (fun n ↦ (a n)⁻¹) a hinv ha
      simp_rw [inv_mul_cancel] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hmulHat_cont_right : ∀ z₀ : Ghat, Continuous (fun z : Ghat ↦ mulHat z₀ z) := by
      intro z₀; refine continuous_iff_seqContinuous.mpr fun u z hu ↦ ?_
      obtain ⟨a, ha⟩ := hex_approx z₀; choose b hb using fun n : ℕ ↦ hex_approx (u n)
      have hex_k : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ dist (coeG (b n k)) (u n) < (1 / 2 : ℝ) ^ n ∧
          dist (coeG (a k * b n k)) (mulHat z₀ (u n)) < (1 / 2 : ℝ) ^ n := by
        intro n
        have h1 := Metric.tendsto_nhds.mp (hb n) ((1 / 2 : ℝ) ^ n) (by positivity)
        have h2 := Metric.tendsto_nhds.mp (hmulHat_lim z₀ (u n) a (b n) ha (hb n))
          ((1 / 2 : ℝ) ^ n) (by positivity)
        obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (h1.and h2)
        exact ⟨max k n, le_max_right k n, (hk (max k n) (le_max_left k n)).1,
          (hk (max k n) (le_max_left k n)).2⟩
      choose k hk_ge hk_u hk_mul using hex_k
      have ha_sub : Tendsto (fun n ↦ coeG (a (k n))) atTop (𝓝 z₀) :=
        ha.comp (Filter.tendsto_atTop_mono hk_ge tendsto_id)
      have hb_diag : Tendsto (fun n ↦ coeG (b n (k n))) atTop (𝓝 z) := by
        rw [Metric.tendsto_nhds] at hu ⊢; intro ε hε
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hu (ε / 2) (by positivity))
        obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have h1 : dist (coeG (b n (k n))) (u n) < ε / 2 := (hk_u n).trans_le
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((le_max_right N₁ N₂).trans hn)).trans hN₂.le)
        linarith [dist_triangle (coeG (b n (k n))) (u n) z, hN₁ n ((le_max_left N₁ N₂).trans hn)]
      have hmul_diag := hmulHat_lim z₀ z (fun n ↦ a (k n)) (fun n ↦ b n (k n)) ha_sub hb_diag
      rw [Metric.tendsto_nhds] at hmul_diag ⊢; intro ε hε
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hmul_diag (ε / 2) (by positivity))
      obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : dist (mulHat z₀ (u n)) (coeG (a (k n) * b n (k n))) < ε / 2 := by
        rw [dist_comm]; exact (hk_mul n).trans_le
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((le_max_right N₁ N₂).trans hn)).trans hN₂.le)
      dsimp only [Function.comp_def]
      linarith [dist_triangle (mulHat z₀ (u n)) (coeG (a (k n) * b n (k n))) (mulHat z₀ z),
        hN₁ n ((le_max_left N₁ N₂).trans hn)]
    let leftMulHomeo (z₀ : Ghat) : Ghat ≃ₜ Ghat :=
      { toFun := fun z ↦ mulHat z₀ z, invFun := fun z ↦ mulHat (invG z₀) z
        left_inv := fun z ↦ by
          dsimp only
          rw [← hmulHat_assoc (invG z₀) z₀ z, hmulHat_inv_left z₀, hmulHat_one_left z]
        right_inv := fun z ↦ by
          dsimp only
          calc mulHat z₀ (mulHat (invG z₀) z)
              = mulHat (invG (invG z₀)) (mulHat (invG z₀) z) := by rw [hinvG_inv z₀]
            _ = mulHat (mulHat (invG (invG z₀)) (invG z₀)) z := (hmulHat_assoc _ _ _).symm
            _ = mulHat (coeG 1) z := by rw [hmulHat_inv_left (invG z₀)]
            _ = z := hmulHat_one_left z
        continuous_toFun := hmulHat_cont_right z₀
        continuous_invFun := hmulHat_cont_right (invG z₀) }
    have htrans_gδ : IsGδ ((leftMulHomeo g_hat) '' Set.range coeG) := by
      rw [Homeomorph.image_eq_preimage_symm]
      exact hrange_gδ.preimage (leftMulHomeo g_hat).symm.continuous
    have htrans_dense : Dense ((leftMulHomeo g_hat) '' Set.range coeG) := by
      rw [← Set.range_comp]
      exact DenseRange.comp (leftMulHomeo g_hat).surjective.denseRange hdense_coe
        (leftMulHomeo g_hat).continuous
    obtain ⟨T₁, hTo₁, hTc₁, hT₁⟩ := hrange_gδ
    obtain ⟨T₂, hTo₂, hTc₂, hT₂⟩ := htrans_gδ
    have hd_inter : Dense (⋂₀ (T₁ ∪ T₂)) :=
      dense_sInter_of_isOpen
        (fun t ht ↦ Or.elim ht (hTo₁ t) (hTo₂ t))
        (hTc₁.union hTc₂)
        (fun t ht ↦ Or.elim ht
          (fun ht₁ ↦ hdense_coe.mono (hT₁ ▸ Set.sInter_subset_of_mem ht₁))
          (fun ht₂ ↦ htrans_dense.mono (hT₂ ▸ Set.sInter_subset_of_mem ht₂)))
    have h_eq_inter : ⋂₀ (T₁ ∪ T₂) = Set.range coeG ∩ (leftMulHomeo g_hat) '' Set.range coeG := by
      rw [Set.sInter_union, ← hT₁, ← hT₂]
    obtain ⟨w, hw1, hw2⟩ := (h_eq_inter ▸ hd_inter).nonempty
    obtain ⟨a, ha_eq⟩ := hw1; obtain ⟨_, ⟨b, rfl⟩, hb_eq⟩ := hw2
    have hmulHat_one_right : ∀ z : Ghat, mulHat z (coeG 1) = z := by
      intro z; obtain ⟨c, hc⟩ := hex_approx z
      have h1 := hmulHat_lim z (coeG 1) c (fun _ ↦ 1) hc tendsto_const_nhds
      simp_rw [mul_one] at h1; exact tendsto_nhds_unique h1 hc
    have hg_eq : g_hat = coeG (a * b⁻¹) := by
      have h1 : mulHat g_hat (coeG b) = coeG a := hb_eq.trans ha_eq.symm
      calc g_hat = mulHat g_hat (coeG 1) := (hmulHat_one_right g_hat).symm
        _ = mulHat g_hat (coeG (b * b⁻¹)) := by rw [mul_inv_cancel]
        _ = mulHat g_hat (mulHat (coeG b) (coeG b⁻¹)) := by rw [hmulHat_coe]
        _ = mulHat (mulHat g_hat (coeG b)) (coeG b⁻¹) := (hmulHat_assoc _ _ _).symm
        _ = mulHat (coeG a) (coeG b⁻¹) := by rw [h1]
        _ = coeG (a * b⁻¹) := hmulHat_coe a b⁻¹
    refine ⟨a * b⁻¹, tendsto_nhds.mpr fun S hS haS ↦ ?_⟩
    obtain ⟨r, hr, hr_sub⟩ := (hd_nhds_iff (a * b⁻¹) S).mp (hS.mem_nhds haS)
    rw [hg_eq] at hg_hat
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hg_hat r hr)
    rw [Filter.mem_atTop_sets]; refine ⟨N₀, fun n hn ↦ hr_sub (p n) ?_⟩
    have h1 := hN₀ n hn; rw [hdist_coe, hd_symm] at h1; exact h1
  exact ⟨N, d_L, d, hN_nonneg, hN_one, hN_inv, hN_mul_le, fun _ _ ↦ rfl,
    hdL_nonneg, hdL_self, hdL_symm, hdL_triangle, fun _ _ ↦ rfl,
    hd_nonneg, hd_self, hd_symm, hd_triangle, hd_nhds_iff, hd_cauchy_tendsto⟩

end KelleyUrysohn

section Witnesses

/-- Concrete witness on `Multiplicative ℝ`: existence of a Kelley–Urysohn two-sided complete
metric on `Multiplicative ℝ`. -/
theorem exists_twoSidedMetric_real :
    ∃ (N : Multiplicative ℝ → ℝ) (d_L d : Multiplicative ℝ → Multiplicative ℝ → ℝ),
      (∀ x, 0 ≤ N x) ∧ N 1 = 0 ∧ (∀ x, N x⁻¹ = N x) ∧
      (∀ x y, N (x * y) ≤ N x + N y) ∧
      (∀ x y, d_L x y = N (x⁻¹ * y)) ∧
      (∀ x y, d x y = d_L x y + d_L x⁻¹ y⁻¹) ∧
      (∀ (x : Multiplicative ℝ) (S : Set (Multiplicative ℝ)),
        S ∈ 𝓝 x ↔ ∃ r > 0, ∀ y, d x y < r → y ∈ S) := by
  obtain ⟨N, d_L, d, h1, h2, h3, h4, h5, _, _, _, _, h6, _, _, _, _, h7, _⟩ :=
    exists_twoSidedMetric_of_polishGroup (Multiplicative ℝ)
  exact ⟨N, d_L, d, h1, h2, h3, h4, h5, h6, h7⟩

/-- Concrete witness on `Circle`: existence of a Kelley–Urysohn two-sided complete metric on
`Circle`. -/
theorem exists_twoSidedMetric_circle :
    ∃ (N : Circle → ℝ) (d_L d : Circle → Circle → ℝ),
      (∀ x, 0 ≤ N x) ∧ N 1 = 0 ∧ (∀ x, N x⁻¹ = N x) ∧
      (∀ x y, N (x * y) ≤ N x + N y) ∧
      (∀ x y, d_L x y = N (x⁻¹ * y)) ∧
      (∀ x y, d x y = d_L x y + d_L x⁻¹ y⁻¹) ∧
      (∀ (x : Circle) (S : Set Circle),
        S ∈ 𝓝 x ↔ ∃ r > 0, ∀ y, d x y < r → y ∈ S) := by
  obtain ⟨N, d_L, d, h1, h2, h3, h4, h5, _, _, _, _, h6, _, _, _, _, h7, _⟩ :=
    exists_twoSidedMetric_of_polishGroup Circle
  exact ⟨N, d_L, d, h1, h2, h3, h4, h5, h6, h7⟩

end Witnesses

end TopologicalGroup
