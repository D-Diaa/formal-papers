module

public import PaperLib.Geometry.Metric.GCBAStrainer
public import PaperLib.MeasureTheory.Geometric.Kirchheim
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.MetricSpace.PointedGromovHausdorff

/-!
# Kirchheim's Blow-Up Theorem and Local Metric Differentiability

This module develops local McShane–Kuratowski Lipschitz extensions without separability hypotheses,
local metric differentiability on open charts, almost-everywhere positive-definite metric
differentiability on open bi-Lipschitz charts, Kirchheim's rescaled pointed Gromov–Hausdorff
blow-up theorem to finite-dimensional real normed spaces, and nontrivial witnesses.

## Main declarations

- `Metric.exists_lipschitzWith_kuratowski_mcShane_extension`: local `K₂`-Lipschitz extension of a
  map on a closed ball `closedBall u₀ r` into `X →ᵇ ℝ` agreeing isometrically on the closed ball,
  without requiring `SeparableSpace X`.
- `Metric.HasLocalMetricDerivAt`, `Metric.hasLocalMetricDerivAt_def`,
  `Metric.hasLocalMetricDerivAt_iff`, `Metric.hasLocalMetricDerivAt_univ`,
  `Metric.hasLocalMetricDerivAt_iff_hasMetricDerivAt_of_mem_nhds`,
  `Metric.HasLocalMetricDerivAt.tendsto_slope`, `Metric.HasLocalMetricDerivAt.unique`,
  `Metric.HasLocalMetricDerivAt.le_mul_norm`,
  `Metric.HasLocalMetricDerivAt.norm_le_mul_of_antilipschitzOnWith`,
  `Metric.HasLocalMetricDerivAt.posDef_of_antilipschitzOnWith`: local metric derivative on subsets.
- `Metric.exists_ae_hasLocalMetricDerivAt_of_lipschitzOnWith`,
  `Metric.exists_ae_hasLocalMetricDerivAt_of_biLipschitzOnWith`,
  `Metric.ae_exists_hasLocalMetricDerivAt_of_biLipschitz_mapsTo`,
  `Metric.ae_exists_hasLocalMetricDerivAt_of_biLipschitzOnWith`: almost-everywhere
  (positive-definite) local metric differentiability on open charts and transfer along bi-Lipschitz
  charts.
- `Metric.tendsto_pointedGHDist_rescaledMetric_of_hasLocalMetricDerivAt`,
  `Metric.tendsto_pointedGHDist_rescaledMetric_seq_of_hasLocalMetricDerivAt`,
  `Metric.exists_normedSpace_tendsto_pointedGHDist_zero_of_isOpen_biLipschitz`: Kirchheim's
  blow-up theorem for rescaled pointed Gromov–Hausdorff convergence to `(ℝ^n, N)` and rigidity of
  proper pointed Gromov–Hausdorff tangent limits.
- Nontrivial witnesses:
  `Metric.tendsto_pointedGHDist_rescaledMetric_piLpFour`,
  `Metric.tendsto_pointedGHDist_rescaledMetric_mulTwo`,
  `Metric.tendsto_pointedGHDist_rescaledMetric_cubicPerturbed`.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Measure Set Module TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Metric

/-! ### 1. Local McShane–Kuratowski Extension -/

section McShaneKuratowski

private noncomputable def kuratowskiMcShaneVal {E X : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace X] (g : E → X) (u₀ : E) (r : ℝ) (K₂ : ℝ≥0) (v : E) (x : X) : ℝ :=
  ⨅ u : closedBall u₀ r, (dist (g u.1) x - dist (g u₀) x) + (K₂ : ℝ) * dist v u.1

private lemma kuratowskiMcShaneVal_bddBelow {E X : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace X] {g : E → X} {u₀ : E} {r : ℝ} (hr : 0 < r) {K₂ : ℝ≥0}
    (hg : LipschitzOnWith K₂ g (closedBall u₀ r)) (v : E) (x : X) :
    BddBelow (range fun u : closedBall u₀ r ↦
      (dist (g u.1) x - dist (g u₀) x) + (K₂ : ℝ) * dist v u.1) := by
  have : Nonempty (closedBall u₀ r) := ⟨⟨u₀, mem_closedBall_self hr.le⟩⟩
  refine ⟨-((K₂ : ℝ) * r), ?_⟩
  rintro _ ⟨u, rfl⟩
  have hu₀ : u₀ ∈ closedBall u₀ r := mem_closedBall_self hr.le
  have hlip : dist (g u₀) (g u.1) ≤ (K₂ : ℝ) * r :=
    (hg.dist_le_mul u₀ hu₀ u.1 u.2).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using mem_closedBall.1 u.2) K₂.2)
  have htri : dist (g u₀) x ≤ dist (g u₀) (g u.1) + dist (g u.1) x := dist_triangle _ _ _
  have hnn : 0 ≤ (K₂ : ℝ) * dist v u.1 := mul_nonneg K₂.2 dist_nonneg
  linarith

private noncomputable def kuratowskiMcShaneExt {E X : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace X] {g : E → X} {u₀ : E} {r : ℝ} (hr : 0 < r) {K₂ : ℝ≥0}
    (hg : LipschitzOnWith K₂ g (closedBall u₀ r)) (v : E) : X →ᵇ ℝ :=
  have hu₀ : u₀ ∈ closedBall u₀ r := mem_closedBall_self hr.le
  have : Nonempty (closedBall u₀ r) := ⟨⟨u₀, hu₀⟩⟩
  have hlip : LipschitzWith 2 (kuratowskiMcShaneVal g u₀ r K₂ v) := by
    refine LipschitzWith.of_le_add_mul 2 fun x y ↦ ?_
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun u ↦ ?_
    rw [sub_le_iff_le_add]
    have h1 : dist (g u.1) x ≤ dist (g u.1) y + dist x y := by
      rw [dist_comm x y]; exact dist_triangle _ _ _
    have h2 : dist (g u₀) y ≤ dist (g u₀) x + dist x y := dist_triangle _ _ _
    have hle : kuratowskiMcShaneVal g u₀ r K₂ v x ≤
        (dist (g u.1) x - dist (g u₀) x) + (K₂ : ℝ) * dist v u.1 :=
      ciInf_le (kuratowskiMcShaneVal_bddBelow hr hg v x) u
    dsimp only [kuratowskiMcShaneVal] at hle ⊢
    rw [NNReal.coe_ofNat]
    linarith
  BoundedContinuousFunction.mkOfBound ⟨kuratowskiMcShaneVal g u₀ r K₂ v, hlip.continuous⟩
    ((K₂ : ℝ) * dist v u₀ + (K₂ : ℝ) * r) fun x y ↦ by
      have hbd (z : X) :
          -((K₂ : ℝ) * r) ≤ kuratowskiMcShaneVal g u₀ r K₂ v z ∧
            kuratowskiMcShaneVal g u₀ r K₂ v z ≤ (K₂ : ℝ) * dist v u₀ := by
        refine ⟨le_ciInf fun u ↦ ?_, ?_⟩
        · have hl : dist (g u₀) (g u.1) ≤ (K₂ : ℝ) * r :=
            (hg.dist_le_mul u₀ hu₀ u.1 u.2).trans
              (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using mem_closedBall.1 u.2) K₂.2)
          have htri : dist (g u₀) z ≤ dist (g u₀) (g u.1) + dist (g u.1) z := dist_triangle _ _ _
          have hnn : 0 ≤ (K₂ : ℝ) * dist v u.1 := mul_nonneg K₂.2 dist_nonneg
          linarith
        · exact (ciInf_le (kuratowskiMcShaneVal_bddBelow hr hg v z) ⟨u₀, hu₀⟩).trans_eq (by simp)
      rw [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      exact ⟨by linarith [(hbd x).1, (hbd y).2], by linarith [(hbd x).2, (hbd y).1]⟩

/-- **Local McShane–Kuratowski extension** without separability of the target: any map
`g : E → X` that is `K₂`-Lipschitz on `closedBall u₀ r` (`0 < r`) extends to a globally
`K₂`-Lipschitz map `G : E → (X →ᵇ ℝ)` agreeing isometrically with `g` on `closedBall u₀ r`. -/
theorem exists_lipschitzWith_kuratowski_mcShane_extension {E X : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace X] {g : E → X} {u₀ : E} {r : ℝ} (hr : 0 < r) {K₂ : ℝ≥0}
    (hg : LipschitzOnWith K₂ g (closedBall u₀ r)) :
    ∃ G : E → (X →ᵇ ℝ), LipschitzWith K₂ G ∧
      ∀ u ∈ closedBall u₀ r, ∀ w ∈ closedBall u₀ r, dist (G u) (G w) = dist (g u) (g w) := by
  have : Nonempty (closedBall u₀ r) := ⟨⟨u₀, mem_closedBall_self hr.le⟩⟩
  let G : E → (X →ᵇ ℝ) := kuratowskiMcShaneExt hr hg
  refine ⟨G, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_, fun u hu w hw ↦ ?_⟩
  · refine (BoundedContinuousFunction.dist_le (mul_nonneg K₂.2 dist_nonneg)).2 fun x ↦ ?_
    have hstep (a b : E) : G a x - G b x ≤ (K₂ : ℝ) * dist a b := by
      rw [sub_le_iff_le_add']
      change kuratowskiMcShaneVal g u₀ r K₂ a x ≤
        kuratowskiMcShaneVal g u₀ r K₂ b x + (K₂ : ℝ) * dist a b
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun u ↦ ?_
      rw [sub_le_iff_le_add]
      have hle : kuratowskiMcShaneVal g u₀ r K₂ a x ≤
          (dist (g u.1) x - dist (g u₀) x) + (K₂ : ℝ) * dist a u.1 :=
        ciInf_le (kuratowskiMcShaneVal_bddBelow hr hg a x) u
      have htri : (K₂ : ℝ) * dist a u.1 ≤ (K₂ : ℝ) * (dist a b + dist b u.1) :=
        mul_le_mul_of_nonneg_left (dist_triangle a b u.1) K₂.2
      linarith
    have h12 := hstep v₁ v₂
    have h21 := hstep v₂ v₁
    rw [dist_comm v₂ v₁] at h21
    rw [Real.dist_eq, abs_le]
    exact ⟨neg_le_sub_iff_le_add'.2 (sub_le_iff_le_add.1 h21), h12⟩
  · have hG_eq (v : E) (hv : v ∈ closedBall u₀ r) :
        G v = TauCeti.kuratowskiEmbedding (g u₀) (g v) := by
      ext x
      rw [TauCeti.kuratowskiEmbedding_apply]
      change kuratowskiMcShaneVal g u₀ r K₂ v x = dist (g v) x - dist (g u₀) x
      refine le_antisymm ?_ (le_ciInf fun u ↦ ?_)
      · exact (ciInf_le (kuratowskiMcShaneVal_bddBelow hr hg v x) ⟨v, hv⟩).trans_eq (by simp)
      · have htri : dist (g v) x ≤ dist (g v) (g u.1) + dist (g u.1) x := dist_triangle _ _ _
        have hlip : dist (g v) (g u.1) ≤ (K₂ : ℝ) * dist v u.1 := hg.dist_le_mul v hv u.1 u.2
        linarith
    rw [hG_eq u hu, hG_eq w hw]
    exact (TauCeti.isometry_kuratowskiEmbedding (g u₀)).dist_eq (g u) (g w)

end McShaneKuratowski

/-! ### 2. Local Metric Derivatives on Subsets -/

section LocalMetricDerivAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [PseudoMetricSpace X]

/-- `HasLocalMetricDerivAt g V N u` means that `u ∈ V` and the seminorm `N` approximates
pairwise `g`-distances on `V` near `u` up to `o(‖y - u‖ + ‖z - u‖)`. -/
def HasLocalMetricDerivAt (g : E → X) (V : Set E) (N : Seminorm ℝ E) (u : E) : Prop :=
  u ∈ V ∧ ∀ ε > 0, ∃ δ > 0, ∀ y ∈ ball u δ ∩ V, ∀ z ∈ ball u δ ∩ V,
    |dist (g y) (g z) - N (y - z)| ≤ ε * (‖y - u‖ + ‖z - u‖)

/-- Definitional unfolding of `HasLocalMetricDerivAt`. -/
theorem hasLocalMetricDerivAt_def (g : E → X) (V : Set E) (N : Seminorm ℝ E) (u : E) :
    HasLocalMetricDerivAt g V N u = (u ∈ V ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ y ∈ ball u δ ∩ V, ∀ z ∈ ball u δ ∩ V,
        |dist (g y) (g z) - N (y - z)| ≤ ε * (‖y - u‖ + ‖z - u‖)) := rfl

/-- Characterization of `HasLocalMetricDerivAt`. -/
@[simp, grind =]
theorem hasLocalMetricDerivAt_iff {g : E → X} {V : Set E} {N : Seminorm ℝ E} {u : E} :
    HasLocalMetricDerivAt g V N u ↔ u ∈ V ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ y ∈ ball u δ ∩ V, ∀ z ∈ ball u δ ∩ V,
        |dist (g y) (g z) - N (y - z)| ≤ ε * (‖y - u‖ + ‖z - u‖) := Iff.rfl

/-- Subset monotonicity of `HasLocalMetricDerivAt`. -/
theorem HasLocalMetricDerivAt.mono {g : E → X} {V W : Set E} {N : Seminorm ℝ E} {u : E}
    (h : HasLocalMetricDerivAt g V N u) (hWV : W ⊆ V) (huW : u ∈ W) :
    HasLocalMetricDerivAt g W N u := by
  refine ⟨huW, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun y hy z hz ↦ hbound y ⟨hy.1, hWV hy.2⟩ z ⟨hz.1, hWV hz.2⟩⟩

/-- Global metric differentiability implies local metric differentiability on any set containing
`u`. -/
theorem hasLocalMetricDerivAt_of_hasMetricDerivAt {g : E → X} {V : Set E} {N : Seminorm ℝ E}
    {u : E} (hg : HasMetricDerivAt g N u) (hu : u ∈ V) : HasLocalMetricDerivAt g V N u := by
  refine ⟨hu, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := hasMetricDerivAt_iff.1 hg ε hε
  exact ⟨δ, hδ, fun y hy z hz ↦ hbound (mem_ball_iff_norm.1 hy.1) (mem_ball_iff_norm.1 hz.1)⟩

/-- On `Set.univ`, `HasLocalMetricDerivAt` coincides with `HasMetricDerivAt`. -/
theorem hasLocalMetricDerivAt_univ (g : E → X) (N : Seminorm ℝ E) (u : E) :
    HasLocalMetricDerivAt g univ N u ↔ HasMetricDerivAt g N u := by
  rw [hasLocalMetricDerivAt_iff, hasMetricDerivAt_iff]
  simp only [mem_univ, inter_univ, mem_ball_iff_norm, true_and]
  exact ⟨fun h ε hε ↦ let ⟨δ, hδ, hb⟩ := h ε hε; ⟨δ, hδ, fun y z hy hz ↦ hb y hy z hz⟩,
    fun h ε hε ↦ let ⟨δ, hδ, hb⟩ := h ε hε; ⟨δ, hδ, fun y hy z hz ↦ hb hy hz⟩⟩

/-- When `V` is a neighborhood of `u`, `HasLocalMetricDerivAt g V N u` is equivalent to
`HasMetricDerivAt g N u`. -/
theorem hasLocalMetricDerivAt_iff_hasMetricDerivAt_of_mem_nhds {g : E → X} {V : Set E}
    {N : Seminorm ℝ E} {u : E} (hV : V ∈ 𝓝 u) :
    HasLocalMetricDerivAt g V N u ↔ HasMetricDerivAt g N u := by
  constructor
  · intro hg
    obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.mem_nhds_iff.1 hV
    rw [hasMetricDerivAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hg.2 ε hε
    exact ⟨min δ r₀, lt_min hδ hr₀, fun y z hy hz ↦ hbound y
      ⟨mem_ball_iff_norm.2 (hy.trans_le (min_le_left _ _)),
        hr₀V (mem_ball_iff_norm.2 (hy.trans_le (min_le_right _ _)))⟩
      z ⟨mem_ball_iff_norm.2 (hz.trans_le (min_le_left _ _)),
        hr₀V (mem_ball_iff_norm.2 (hz.trans_le (min_le_right _ _)))⟩⟩
  · intro hg
    exact hasLocalMetricDerivAt_of_hasMetricDerivAt hg (mem_of_mem_nhds hV)

/-- If `G` has metric derivative `N` at `u` and agrees isometrically with `g` on a neighborhood
`W ⊆ V` of `u`, then `g` has local metric derivative `N` on `V` at `u`. -/
theorem hasLocalMetricDerivAt_of_dist_eq_on {Y : Type*} [PseudoMetricSpace Y] {g : E → X}
    {G : E → Y} {V W : Set E} {N : Seminorm ℝ E} {u : E} (hWV : W ⊆ V) (hW : W ∈ 𝓝 u)
    (heq : ∀ y ∈ W, ∀ z ∈ W, dist (G y) (G z) = dist (g y) (g z))
    (hG : HasMetricDerivAt G N u) : HasLocalMetricDerivAt g V N u := by
  refine ⟨hWV (mem_of_mem_nhds hW), fun ε hε ↦ ?_⟩
  obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨δ, hδ, hbound⟩ := hasMetricDerivAt_iff.1 hG ε hε
  refine ⟨min δ r₀, lt_min hδ hr₀, fun y hy z hz ↦ ?_⟩
  have hyW : y ∈ W := hr₀W (ball_subset_ball (min_le_right _ _) hy.1)
  have hzW : z ∈ W := hr₀W (ball_subset_ball (min_le_right _ _) hz.1)
  rw [← heq y hyW z hzW]
  exact hbound (mem_ball_iff_norm.1 (ball_subset_ball (min_le_left _ _) hy.1))
    (mem_ball_iff_norm.1 (ball_subset_ball (min_le_left _ _) hz.1))

/-- Directional slope limit for `HasLocalMetricDerivAt` when `V` is a neighborhood of `u`. -/
theorem HasLocalMetricDerivAt.tendsto_slope {g : E → X} {V : Set E} {N : Seminorm ℝ E} {u : E}
    (hV : V ∈ 𝓝 u) (hg : HasLocalMetricDerivAt g V N u) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * dist (g (u + t • v)) (g u)) (𝓝[>] 0) (𝓝 (N v)) :=
  ((hasLocalMetricDerivAt_iff_hasMetricDerivAt_of_mem_nhds hV).1 hg).tendsto_slope v

/-- Uniqueness of the local metric derivative when `V` is a neighborhood of `u`. -/
theorem HasLocalMetricDerivAt.unique {g : E → X} {V : Set E} {N₁ N₂ : Seminorm ℝ E} {u : E}
    (hV : V ∈ 𝓝 u) (h₁ : HasLocalMetricDerivAt g V N₁ u) (h₂ : HasLocalMetricDerivAt g V N₂ u) :
    N₁ = N₂ :=
  ((hasLocalMetricDerivAt_iff_hasMetricDerivAt_of_mem_nhds hV).1 h₁).unique
    ((hasLocalMetricDerivAt_iff_hasMetricDerivAt_of_mem_nhds hV).1 h₂)

private lemma eventually_add_smul_mem {V : Set E} {u : E} (hV : V ∈ 𝓝 u) (v : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, u + t • v ∈ V := by
  have hcont : ContinuousAt (fun t : ℝ ↦ u + t • v) 0 := by fun_prop
  have h0 : u + (0 : ℝ) • v = u := by simp
  exact nhdsWithin_le_nhds (hcont.tendsto.eventually (by rwa [h0]))

/-- Upper seminorm bound on `N` from `LipschitzOnWith K g V` at an interior point `u`. -/
theorem HasLocalMetricDerivAt.le_mul_norm {g : E → X} {V : Set E} {N : Seminorm ℝ E} {u : E}
    {K : ℝ≥0} (hV : V ∈ 𝓝 u) (hlip : LipschitzOnWith K g V)
    (hg : HasLocalMetricDerivAt g V N u) (v : E) : N v ≤ K * ‖v‖ := by
  refine le_of_tendsto (hg.tendsto_slope hV v) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_add_smul_mem hV v] with t (ht : 0 < t) htV
  have hlip_t : dist (g (u + t • v)) (g u) ≤ (K : ℝ) * dist (u + t • v) u :=
    hlip.dist_le_mul (u + t • v) htV u (mem_of_mem_nhds hV)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip_t
  refine (mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.2 ht.le)).trans_eq ?_
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp

/-- Lower norm bound on `N` from `AntilipschitzOnWith K₁ g V` at an interior point `u`. -/
theorem HasLocalMetricDerivAt.norm_le_mul_of_antilipschitzOnWith {g : E → X} {V : Set E}
    {N : Seminorm ℝ E} {u : E} {K₁ : ℝ≥0} (hV : V ∈ 𝓝 u) (hanti : AntilipschitzOnWith K₁ g V)
    (hg : HasLocalMetricDerivAt g V N u) (v : E) : ‖v‖ ≤ (K₁ : ℝ) * N v := by
  have hlim : Tendsto (fun t : ℝ ↦ (K₁ : ℝ) * (t⁻¹ * dist (g (u + t • v)) (g u)))
      (𝓝[>] 0) (𝓝 ((K₁ : ℝ) * N v)) := (hg.tendsto_slope hV v).const_mul (K₁ : ℝ)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, eventually_add_smul_mem hV v] with t (ht : 0 < t) htV
  have hanti_t : dist (u + t • v) u ≤ (K₁ : ℝ) * dist (g (u + t • v)) (g u) :=
    hanti.le_mul_dist htV (mem_of_mem_nhds hV)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hanti_t
  have hmul := mul_le_mul_of_nonneg_left hanti_t (inv_nonneg.2 ht.le)
  refine le_trans ?_ (hmul.trans_eq (by ring))
  rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- Positive definiteness of a local metric derivative of an antilipschitz map on a neighborhood
`V` of `u`. -/
theorem HasLocalMetricDerivAt.posDef_of_antilipschitzOnWith {g : E → X} {V : Set E}
    {N : Seminorm ℝ E} {u : E} {K₁ : ℝ≥0} (hV : V ∈ 𝓝 u) (hanti : AntilipschitzOnWith K₁ g V)
    (hg : HasLocalMetricDerivAt g V N u) : ∀ v : E, N v = 0 → v = 0 := by
  intro v hv
  have hle := hg.norm_le_mul_of_antilipschitzOnWith hV hanti v
  rw [hv, mul_zero] at hle
  exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg v))

/-- Compatibility of `HasLocalMetricDerivAt` with Fréchet differentiation. -/
theorem hasLocalMetricDerivAt_of_hasFDerivAt {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {V : Set E} {A : E →L[ℝ] F} {u : E} (hg : HasFDerivAt g A u)
    (hu : u ∈ V) : HasLocalMetricDerivAt g V ((normSeminorm ℝ F).comp A.toLinearMap) u :=
  hasLocalMetricDerivAt_of_hasMetricDerivAt hg.hasMetricDerivAt hu

end LocalMetricDerivAPI

/-! ### 3. Almost Everywhere Metric Differentiability on Open Bi-Lipschitz Charts -/

section AeLocalMetricDeriv

/-- A Lipschitz map `g` on an open set `V ⊆ EuclideanSpace ℝ (Fin n)` into an arbitrary
pseudometric space `X` (without separability hypotheses) is locally metric differentiable at
`μH[n]`-almost every `u ∈ V`. -/
theorem exists_ae_hasLocalMetricDerivAt_of_lipschitzOnWith {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {g : EuclideanSpace ℝ (Fin n) → X} {K₂ : ℝ≥0} (hg : LipschitzOnWith K₂ g V) :
    ∀ᵐ u ∂μH[(n : ℝ)], u ∈ V →
      ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)), HasLocalMetricDerivAt g V N u := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let I : Set (ℕ × ℕ) := {p | closedBall (d p.1) (1 / (p.2 + 1 : ℝ)) ⊆ V}
  have hcov : V ⊆ ⋃ p : I, ball (d p.1.1) (1 / (p.1.2 + 1 : ℝ)) := by
    intro u huV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV u huV
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 (hd u) (1 / (q + 1 : ℝ)) (by positivity)
    have hsub : closedBall (d k) (1 / (q + 1 : ℝ)) ⊆ V := fun w hw ↦ hball <| by
      rw [mem_ball]
      have hw' : dist w (d k) ≤ 1 / (q + 1 : ℝ) := mem_closedBall.1 hw
      have hk' : dist (d k) u < 1 / (q + 1 : ℝ) := dist_comm u (d k) ▸ hk
      have htri : dist w u ≤ dist w (d k) + dist (d k) u := dist_triangle _ _ _
      linarith
    exact mem_iUnion.2 ⟨⟨(k, q), hsub⟩, mem_ball.2 hk⟩
  have hpatch (p : I) : ∀ᵐ u ∂μH[(n : ℝ)], u ∈ ball (d p.1.1) (1 / (p.1.2 + 1 : ℝ)) →
      ∃ N : Seminorm ℝ E, HasLocalMetricDerivAt g V N u := by
    have hr : (0 : ℝ) < 1 / (p.1.2 + 1 : ℝ) := by positivity
    obtain ⟨G, hG_lip, hG_eq⟩ :=
      exists_lipschitzWith_kuratowski_mcShane_extension hr (hg.mono p.2)
    have hG_ae : (volume : Measure E) {u | ¬ MetricDifferentiableAt G u} = 0 :=
      ae_iff.1 (hG_lip.ae_metricDifferentiableAt volume)
    have hH_ae : μH[(n : ℝ)] {u | ¬ MetricDifferentiableAt G u} = 0 := by
      rw [show (n : ℝ) = (finrank ℝ E : ℝ) by simp [E],
        Measure.hausdorffMeasure_eq_mul_addHaar_normed (volume : Measure E), hG_ae, mul_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hH_ae] with u hu huB
    have hmd : MetricDifferentiableAt G u := by by_contra hnot; exact hu hnot
    have hW : closedBall (d p.1.1) (1 / (p.1.2 + 1 : ℝ)) ∈ 𝓝 u :=
      mem_of_superset (isOpen_ball.mem_nhds huB) ball_subset_closedBall
    exact ⟨metricDeriv G u, hasLocalMetricDerivAt_of_dist_eq_on p.2 hW hG_eq hmd.hasMetricDerivAt⟩
  filter_upwards [ae_all_iff.2 hpatch] with u hu huV
  obtain ⟨p, hp⟩ := mem_iUnion.1 (hcov huV)
  exact hu p hp

/-- A bi-Lipschitz map `g` on an open set `V ⊆ EuclideanSpace ℝ (Fin n)` into an arbitrary
pseudometric space `X` has a positive-definite local metric derivative at `μH[n]`-almost every
`u ∈ V`. -/
theorem exists_ae_hasLocalMetricDerivAt_of_biLipschitzOnWith {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {g : EuclideanSpace ℝ (Fin n) → X} {K₁ K₂ : ℝ≥0} (hg : BiLipschitzOnWith K₁ K₂ g V) :
    ∀ᵐ u ∂μH[(n : ℝ)], u ∈ V →
      ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ v, N v = 0 → v = 0) ∧ HasLocalMetricDerivAt g V N u := by
  filter_upwards [exists_ae_hasLocalMetricDerivAt_of_lipschitzOnWith hV hg.lipschitzOnWith]
    with u hu huV
  obtain ⟨N, hN⟩ := hu huV
  exact ⟨N, hN.posDef_of_antilipschitzOnWith (hV.mem_nhds huV) hg.antilipschitzOnWith, hN⟩

/-- Transfer of almost-everywhere positive-definite local metric differentiability along mutually
inverse bi-Lipschitz chart maps `f : U → V` and `g : V → U`. -/
theorem ae_exists_hasLocalMetricDerivAt_of_biLipschitz_mapsTo {n : ℕ} {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Set X}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {f : X → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → X}
    (hf_maps : MapsTo f U V) (hg_maps : MapsTo g V U)
    (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ v ∈ V, f (g v) = v)
    {K₁ K₂ : ℝ≥0} (hf_bi : BiLipschitzOnWith K₁ K₂ f U) :
    ∀ᵐ x ∂μH[(n : ℝ)], x ∈ U →
      ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ v, N v = 0 → v = 0) ∧ HasLocalMetricDerivAt g V N (f x) := by
  have hg_bi : BiLipschitzOnWith K₂ K₁ g V := by
    rw [biLipschitzOnWith_iff_dist]
    intro u hu v hv
    have hfb := (biLipschitzOnWith_iff_dist.1 hf_bi) (g u) (hg_maps hu) (g v) (hg_maps hv)
    rw [hfg u hu, hfg v hv] at hfb
    exact ⟨hfb.2, hfb.1⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {u | u ∈ V ∧ ¬ ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ v, N v = 0 → v = 0) ∧ HasLocalMetricDerivAt g V N u}
  have hS_null : μH[(n : ℝ)] S = 0 := by
    have hae := ae_iff.1 (exists_ae_hasLocalMetricDerivAt_of_biLipschitzOnWith hV hg_bi)
    refine le_antisymm (le_trans (measure_mono fun u hu ↦ ?_) hae.le) zero_le
    simp only [S, mem_ofPred_eq] at hu ⊢
    exact not_imp.2 hu
  have hgS_null : μH[(n : ℝ)] (g '' S) = 0 := by
    have hsub : S ⊆ V := fun _ hu ↦ hu.1
    have hlip_S : LipschitzOnWith K₁ g S := hg_bi.lipschitzOnWith.mono hsub
    have hle := hlip_S.hausdorffMeasure_image_le (Nat.cast_nonneg n)
    rw [hS_null, mul_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hgS_null
  simp only [mem_ofPred_eq, not_imp] at hx
  refine ⟨f x, ⟨hf_maps hx.1, hx.2⟩, hgf x hx.1⟩

/-- Given a bi-Lipschitz map `f` mapping `U ⊆ X` onto an open set `V ⊆ EuclideanSpace ℝ (Fin n)`,
at `μH[n]`-almost every `x ∈ U` there exist a chart inverse `g` and a positive-definite seminorm `N`
such that `HasLocalMetricDerivAt g V N (f x)`. -/
theorem ae_exists_hasLocalMetricDerivAt_of_biLipschitzOnWith {n : ℕ} {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Set X}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {f : X → EuclideanSpace ℝ (Fin n)} {K₁ K₂ : ℝ≥0}
    (hf_bi : BiLipschitzOnWith K₁ K₂ f U) (hf_img : f '' U = V) :
    ∀ᵐ x ∂μH[(n : ℝ)], x ∈ U →
      ∃ g : EuclideanSpace ℝ (Fin n) → X,
        MapsTo g V U ∧ (∀ y ∈ U, g (f y) = y) ∧ (∀ v ∈ V, f (g v) = v) ∧
        ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)),
          (∀ v, N v = 0 → v = 0) ∧ HasLocalMetricDerivAt g V N (f x) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ae_of_all _ fun _ hx ↦ hx.elim
  let g : EuclideanSpace ℝ (Fin n) → X := fun v ↦
    if hv : v ∈ V then (hf_img.symm.subset hv).choose else x₀
  have hf_maps : MapsTo f U V := hf_img ▸ mapsTo_image f U
  have hg_maps : MapsTo g V U := fun v hv ↦ by
    dsimp [g]; rw [dite_eq_left_of_eq_true (eq_true hv)]
    exact (hf_img.symm.subset hv).choose_spec.1
  have hfg : ∀ v ∈ V, f (g v) = v := fun v hv ↦ by
    dsimp [g]; rw [dite_eq_left_of_eq_true (eq_true hv)]
    exact (hf_img.symm.subset hv).choose_spec.2
  have hgf : ∀ y ∈ U, g (f y) = y := fun y hy ↦
    hf_bi.injOn (hg_maps (hf_maps hy)) hy (hfg (f y) (hf_maps hy))
  filter_upwards [ae_exists_hasLocalMetricDerivAt_of_biLipschitz_mapsTo hV hf_maps hg_maps
    hgf hfg hf_bi] with x hx hxU
  exact ⟨g, hg_maps, hgf, hfg, hx hxU⟩

end AeLocalMetricDeriv

/-! ### 4. Kirchheim's Blow-Up Theorem -/

section KirchheimBlowup

private lemma measurable_borel_of_continuous {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {φ : A → B} (h : Continuous φ) :
    @Measurable A B (borel A) (borel B) φ := by
  let _ : MeasurableSpace A := borel A; have : BorelSpace A := ⟨rfl⟩
  let _ : MeasurableSpace B := borel B; have : BorelSpace B := ⟨rfl⟩
  exact h.measurable

private lemma isEpsIsometry_rescaledMetric_of_bounds {n : ℕ} {X : Type*} [MetricSpace X]
    {U : Set X} {V : Set (EuclideanSpace ℝ (Fin n))} {f : X → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → X}
    (hf_maps : MapsTo f U V) (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ v ∈ V, f (g v) = v)
    {K₂ : ℝ≥0} (hf_lip : LipschitzOnWith K₂ f U)
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hN : ∀ v, N v = 0 → v = 0)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ V)
    {ε rU rV δ cN lam η' : ℝ} (hε0 : 0 < ε) (hrU : 0 < rU)
    (hδ : 0 < δ) (hcN : 0 < cN) (hlam : 0 < lam) (hη' : 0 < η')
    (hballU : ball (g u₀) rU ⊆ U) (hballV : ball u₀ rV ⊆ V)
    (hcN_le : ∀ v : EuclideanSpace ℝ (Fin n), cN * ‖v‖ ≤ N v)
    (hmd : ∀ y ∈ ball u₀ δ ∩ V, ∀ z ∈ ball u₀ δ ∩ V,
      |dist (g y) (g z) - N (y - z)| ≤ η' * (‖y - u₀‖ + ‖z - u₀‖))
    (hη'_1 : η' ≤ cN * ε ^ 2) (hη'_2 : η' ≤ ε ^ 2 / (2 * ((K₂ : ℝ) + 1)))
    (hlam_U : lam / ε < rU)
    (hlam_V1 : ((K₂ : ℝ) + 1) * (lam / ε) < min rV δ)
    (hlam_V2 : lam * cN⁻¹ / ε < min rV δ) :
    @Metric.IsEpsIsometry (Metric.RescaledMetric lam⁻¹ (inv_pos.mpr hlam) X)
      (EuclideanSpace ℝ (Fin n)) _ (N.toNormedAddCommGroup hN).toPseudoMetricSpace
      ε ⟨g u₀⟩ 0 (fun z ↦ lam⁻¹ • (f z.val - u₀)) := by
  let Xlam := Metric.RescaledMetric lam⁻¹ (inv_pos.mpr hlam) X
  let instM : MetricSpace (EuclideanSpace ℝ (Fin n)) := (N.toNormedAddCommGroup hN).toMetricSpace
  let Φ : Xlam → EuclideanSpace ℝ (Fin n) := fun z ↦ lam⁻¹ • (f z.val - u₀)
  have hz_mem_U : ∀ z ∈ closedBall (⟨g u₀⟩ : Xlam) (1 / ε), z.val ∈ ball (g u₀) rU := by
    intro z hz
    rw [mem_closedBall, Metric.RescaledMetric.dist_eq] at hz
    have hle : dist z.val (g u₀) ≤ lam / ε := by
      have hmul := mul_le_mul_of_nonneg_left hz hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_one_div] at hmul
    exact mem_ball.2 (hle.trans_lt hlam_U)
  have hfx₀ : f (g u₀) = u₀ := hfg u₀ hu₀
  have hcont_E : Continuous (fun w : closedBall (⟨g u₀⟩ : Xlam) (1 / ε) ↦
      lam⁻¹ • (f w.1.val - u₀)) := by
    have hcont_val : Continuous (fun w : closedBall (⟨g u₀⟩ : Xlam) (1 / ε) ↦ w.1.val) :=
      (Metric.RescaledMetric.homeomorph lam⁻¹ (inv_pos.mpr hlam) X).continuous.comp
        continuous_subtype_val
    have hcont_U : Continuous (fun w : closedBall (⟨g u₀⟩ : Xlam) (1 / ε) ↦
        (⟨w.1.val, hballU (hz_mem_U w.1 w.2)⟩ : U)) := hcont_val.subtype_mk _
    have hcont_f : Continuous (fun w : closedBall (⟨g u₀⟩ : Xlam) (1 / ε) ↦ f w.1.val) :=
      (continuousOn_iff_continuous_domRestrict.1 hf_lip.continuousOn).comp hcont_U
    exact (hcont_f.sub continuous_const).const_smul lam⁻¹
  have hmeas : @Measurable (closedBall (⟨g u₀⟩ : Xlam) (1 / ε)) (EuclideanSpace ℝ (Fin n))
      (borel _) (@borel (EuclideanSpace ℝ (Fin n)) instM.toUniformSpace.toTopologicalSpace)
      (fun w ↦ Φ w.1) := by
    have hcont_N : @Continuous (closedBall (⟨g u₀⟩ : Xlam) (1 / ε)) (EuclideanSpace ℝ (Fin n)) _
        instM.toUniformSpace.toTopologicalSpace (fun w ↦ Φ w.1) := by
      change @Continuous (closedBall (⟨g u₀⟩ : Xlam) (1 / ε)) (EuclideanSpace ℝ (Fin n)) _
        (N.toNormedAddCommGroup hN).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun w ↦ lam⁻¹ • (f w.1.val - u₀))
      rw [N.topologicalSpace_toNormedAddCommGroup_eq hN]
      exact hcont_E
    exact @measurable_borel_of_continuous _ _ _ instM.toUniformSpace.toTopologicalSpace _ hcont_N
  refine (@Metric.isEpsIsometry_iff Xlam (EuclideanSpace ℝ (Fin n)) _
    instM.toPseudoMetricSpace ε ⟨g u₀⟩ 0 Φ).2 ⟨hε0, hmeas, by simp [Φ, hfx₀], ?_, ?_⟩
  · intro z hz z' hz'
    have hzU : z.val ∈ U := hballU (hz_mem_U z hz)
    have hz'U : z'.val ∈ U := hballU (hz_mem_U z' hz')
    have hyV : f z.val ∈ V := hf_maps hzU
    have hy'V : f z'.val ∈ V := hf_maps hz'U
    have hdist_z : dist z.val (g u₀) ≤ lam / ε := by
      rw [mem_closedBall, Metric.RescaledMetric.dist_eq] at hz
      have hmul := mul_le_mul_of_nonneg_left hz hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_one_div] at hmul
    have hdist_z' : dist z'.val (g u₀) ≤ lam / ε := by
      rw [mem_closedBall, Metric.RescaledMetric.dist_eq] at hz'
      have hmul := mul_le_mul_of_nonneg_left hz' hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_one_div] at hmul
    have hx₀U : g u₀ ∈ U := hballU (mem_ball_self hrU)
    have hy_norm : ‖f z.val - u₀‖ ≤ (K₂ : ℝ) * (lam / ε) := by
      rw [← hfx₀, ← dist_eq_norm]
      exact (hf_lip.dist_le_mul z.val hzU (g u₀) hx₀U).trans
        (mul_le_mul_of_nonneg_left hdist_z K₂.2)
    have hy'_norm : ‖f z'.val - u₀‖ ≤ (K₂ : ℝ) * (lam / ε) := by
      rw [← hfx₀, ← dist_eq_norm]
      exact (hf_lip.dist_le_mul z'.val hz'U (g u₀) hx₀U).trans
        (mul_le_mul_of_nonneg_left hdist_z' K₂.2)
    have hK_lt : (K₂ : ℝ) * (lam / ε) < δ :=
      (mul_le_mul_of_nonneg_right (by linarith : (K₂ : ℝ) ≤ (K₂ : ℝ) + 1)
        (div_nonneg hlam.le hε0.le)).trans_lt (hlam_V1.trans_le (min_le_right _ _))
    have hy_ball : f z.val ∈ ball u₀ δ ∩ V :=
      ⟨mem_ball_iff_norm.2 (hy_norm.trans_lt hK_lt), hyV⟩
    have hy'_ball : f z'.val ∈ ball u₀ δ ∩ V :=
      ⟨mem_ball_iff_norm.2 (hy'_norm.trans_lt hK_lt), hy'V⟩
    have hmd_yy' := hmd (f z.val) hy_ball (f z'.val) hy'_ball
    rw [hgf z.val hzU, hgf z'.val hz'U] at hmd_yy'
    have hdistN : @dist (EuclideanSpace ℝ (Fin n)) instM.toPseudoMetricSpace.toDist
        (Φ z) (Φ z') = lam⁻¹ * N (f z.val - f z'.val) := by
      rw [Seminorm.dist_toNormedAddCommGroup_eq]
      have hsub : Φ z - Φ z' = lam⁻¹ • (f z.val - f z'.val) := by
        dsimp only [Φ]; rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [hsub, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
    rw [hdistN, Metric.RescaledMetric.dist_eq, abs_sub_comm, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hlam)]
    have hsum : ‖f z.val - u₀‖ + ‖f z'.val - u₀‖ ≤ 2 * (K₂ : ℝ) * (lam / ε) := by linarith
    have hstep1 : lam⁻¹ * |dist z.val z'.val - N (f z.val - f z'.val)| ≤
        lam⁻¹ * (η' * (2 * (K₂ : ℝ) * (lam / ε))) :=
      mul_le_mul_of_nonneg_left (hmd_yy'.trans (mul_le_mul_of_nonneg_left hsum hη'.le))
        (inv_nonneg.2 hlam.le)
    have hstep2 : lam⁻¹ * (η' * (2 * (K₂ : ℝ) * (lam / ε))) = η' * (2 * (K₂ : ℝ) / ε) := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp
    have hstep3 : η' * (2 * (K₂ : ℝ) / ε) ≤ η' * (2 * ((K₂ : ℝ) + 1) / ε) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) hε0.le) hη'.le
    have hstep4 : η' * (2 * ((K₂ : ℝ) + 1) / ε) ≤ ε := by
      have hmul := mul_le_mul_of_nonneg_right hη'_2 (by positivity : 0 ≤ 2 * ((K₂ : ℝ) + 1) / ε)
      refine hmul.trans_eq ?_
      have hε_ne : ε ≠ 0 := hε0.ne'
      have hK_ne : (K₂ : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4))
  · intro w hw
    have hw_N : N w ≤ 1 / ε - ε := by
      have hw' :
          @dist (EuclideanSpace ℝ (Fin n)) instM.toPseudoMetricSpace.toDist w 0 ≤ 1 / ε - ε :=
        (@Metric.mem_closedBall (EuclideanSpace ℝ (Fin n)) instM.toPseudoMetricSpace _ _ _).1 hw
      rwa [Seminorm.dist_toNormedAddCommGroup_eq, sub_zero] at hw'
    have hinv_le : 1 / ε - ε ≤ 1 / ε := sub_le_self _ hε0.le
    have hnorm_w : ‖w‖ ≤ cN⁻¹ * (1 / ε) :=
      (le_inv_mul_iff₀ hcN).2 ((hcN_le w).trans (hw_N.trans hinv_le))
    let v : EuclideanSpace ℝ (Fin n) := u₀ + lam • w
    have hv_norm : ‖v - u₀‖ < min rV δ := by
      rw [show v - u₀ = lam • w by simp [v], norm_smul, Real.norm_of_nonneg hlam.le]
      have h1 : lam * ‖w‖ ≤ lam * cN⁻¹ / ε :=
        (mul_le_mul_of_nonneg_left hnorm_w hlam.le).trans_eq (by ring)
      exact h1.trans_lt hlam_V2
    have hv_rV : v ∈ ball u₀ rV := mem_ball_iff_norm.2 (hv_norm.trans_le (min_le_left _ _))
    have hv_V : v ∈ V := hballV hv_rV
    have hv_δV : v ∈ ball u₀ δ ∩ V :=
      ⟨mem_ball_iff_norm.2 (hv_norm.trans_le (min_le_right _ _)), hv_V⟩
    have hu₀_δV : u₀ ∈ ball u₀ δ ∩ V := ⟨mem_ball_self hδ, hu₀⟩
    have hmd_v := hmd v hv_δV u₀ hu₀_δV
    simp only [sub_self, norm_zero, add_zero] at hmd_v
    have hNv : N (v - u₀) = lam * N w := by
      rw [show v - u₀ = lam • w by simp [v], map_smul_eq_mul, Real.norm_of_nonneg hlam.le]
    have hnorm_vu : ‖v - u₀‖ ≤ lam * cN⁻¹ * N w := by
      rw [show v - u₀ = lam • w by simp [v], norm_smul, Real.norm_of_nonneg hlam.le]
      have hw_le : ‖w‖ ≤ cN⁻¹ * N w := (le_inv_mul_iff₀ hcN).2 (hcN_le w)
      exact (mul_le_mul_of_nonneg_left hw_le hlam.le).trans_eq (by ring)
    have hdist_gv : dist (g v) (g u₀) ≤ lam * (1 + η' * cN⁻¹) * N w := by
      have h1 := (abs_le.1 hmd_v).2
      rw [hNv] at h1
      linarith [mul_le_mul_of_nonneg_left hnorm_vu hη'.le]
    have hrad_gv : (⟨g v⟩ : Xlam) ∈ closedBall (⟨g u₀⟩ : Xlam) (1 / ε) := by
      rw [mem_closedBall, Metric.RescaledMetric.dist_eq]
      have h1 : lam⁻¹ * dist (g v) (g u₀) ≤ (1 + η' * cN⁻¹) * N w := by
        have hmul := mul_le_mul_of_nonneg_left hdist_gv (inv_nonneg.2 hlam.le)
        refine hmul.trans_eq ?_
        have hlam_ne : lam ≠ 0 := hlam.ne'
        field_simp
      have hη'_cN : η' * cN⁻¹ ≤ ε ^ 2 :=
        (mul_le_mul_of_nonneg_right hη'_1 (inv_nonneg.2 hcN.le)).trans_eq (by
          rw [mul_comm cN (ε ^ 2), mul_assoc, mul_inv_cancel₀ hcN.ne', mul_one])
      have h2 : (1 + η' * cN⁻¹) * N w ≤ (1 + ε ^ 2) * (1 / ε - ε) :=
        mul_le_mul (by linarith) hw_N (apply_nonneg N w) (by positivity)
      have hid : (1 + ε ^ 2) * (1 / ε - ε) = 1 / ε - ε ^ 3 := by
        have hε_ne : ε ≠ 0 := hε0.ne'
        field_simp; ring
      have h3 : (1 + ε ^ 2) * (1 / ε - ε) ≤ 1 / ε := by
        rw [hid]; linarith [pow_pos hε0 3]
      exact h1.trans (h2.trans h3)
    have hΦ_gv : Φ ⟨g v⟩ = w := by
      dsimp only [Φ]
      rw [hfg v hv_V]
      simp [v, smul_smul, inv_mul_cancel₀ hlam.ne']
    refine mem_iUnion₂.2 ⟨⟨g v⟩, hrad_gv, ?_⟩
    rw [@Metric.mem_closedBall (EuclideanSpace ℝ (Fin n)) instM.toPseudoMetricSpace, hΦ_gv]
    rw [@dist_self (EuclideanSpace ℝ (Fin n)) instM.toPseudoMetricSpace w]
    exact hε0.le

/-- **Kirchheim's blow-up theorem** (continuous-scale filter form): if `f : U → V` and `g : V → U`
are mutually inverse bijections between open sets `U ⊆ X` and `V ⊆ EuclideanSpace ℝ (Fin n)`, `f`
is bi-Lipschitz on `U`, and `g` has a positive-definite local metric derivative `N` on `V` at
`u₀ ∈ V`, then the rescaled pointed spaces `(X, λ⁻¹ • d, g u₀)` converge in pointed
Gromov–Hausdorff distance to `(EuclideanSpace ℝ (Fin n), N, 0)` as `λ → 0⁺`. -/
theorem tendsto_pointedGHDist_rescaledMetric_of_hasLocalMetricDerivAt
    {n : ℕ} {X : Type*} [MetricSpace X]
    {U : Set X} (hU : IsOpen U) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {f : X → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → X}
    (hf_maps : MapsTo f U V) (hg_maps : MapsTo g V U)
    (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ v ∈ V, f (g v) = v)
    {K₁ K₂ : ℝ≥0} (hf_bi : BiLipschitzOnWith K₁ K₂ f U)
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hN : ∀ v, N v = 0 → v = 0)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hg_md : HasLocalMetricDerivAt g V N u₀) :
    Tendsto (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
        (EuclideanSpace ℝ (Fin n)) _ (N.toNormedAddCommGroup hN).toPseudoMetricSpace
        ⟨g u₀⟩ 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε : ℝ := min (η / 3) (1 / 4)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have h2ε : 2 * ε < η := by linarith [min_le_left (η / 3) (1 / 4)]
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.1 hU (g u₀) (hg_maps hg_md.1)
  obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.1 hV u₀ hg_md.1
  obtain ⟨cN, _, hcN, _, hN_bounds⟩ := N.exists_pos_mul_norm_le hN
  let η' : ℝ := min (cN * ε ^ 2) (ε ^ 2 / (2 * ((K₂ : ℝ) + 1)))
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hmd⟩ := hg_md.2 η' hη'
  let lam₀ : ℝ := min (ε * rU) (min (ε * min rV δ / ((K₂ : ℝ) + 1)) (ε * min rV δ * cN))
  have hlam₀ : 0 < lam₀ := lt_min (mul_pos hε0 hrU)
    (lt_min (div_pos (mul_pos hε0 (lt_min hrV hδ)) (by positivity))
      (mul_pos (mul_pos hε0 (lt_min hrV hδ)) hcN))
  rw [Filter.eventually_comap]
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hlam₀) fun c hc lam hlam_eq ↦ ?_
  subst hlam_eq
  have hlam_pos : 0 < lam.1 := lam.2
  have hlam_lt : lam.1 < lam₀ := hc.2
  have hlam_U : lam.1 / ε < rU :=
    (div_lt_iff₀ hε0).2 ((hlam_lt.trans_le (min_le_left _ _)).trans_eq (mul_comm _ _))
  have hlam_V1 : ((K₂ : ℝ) + 1) * (lam.1 / ε) < min rV δ := by
    have h1 : lam.1 < ε * min rV δ / ((K₂ : ℝ) + 1) :=
      hlam_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hK_pos : (0 : ℝ) < (K₂ : ℝ) + 1 := by positivity
    have h2 : ((K₂ : ℝ) + 1) * lam.1 < ε * min rV δ := by
      rwa [mul_comm, ← lt_div_iff₀ hK_pos]
    rw [mul_div_assoc']
    exact (div_lt_iff₀ hε0).2 (h2.trans_eq (mul_comm _ _))
  have hlam_V2 : lam.1 * cN⁻¹ / ε < min rV δ := by
    have h1 : lam.1 < ε * min rV δ * cN :=
      hlam_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [div_lt_iff₀ hε0]
    have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.2 hcN)
    rwa [mul_assoc, mul_inv_cancel₀ hcN.ne', mul_one, mul_comm ε] at h2
  have heps := isEpsIsometry_rescaledMetric_of_bounds hf_maps hgf hfg hf_bi.lipschitzOnWith hN
    hg_md.1 hε0 hrU hδ hcN hlam_pos hη' hballU hballV (fun v ↦ (hN_bounds v).1)
    hmd (min_le_left _ _) (min_le_right _ _) hlam_U hlam_V1 hlam_V2
  have hdist_le : @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
      (EuclideanSpace ℝ (Fin n)) _ (N.toNormedAddCommGroup hN).toPseudoMetricSpace
      ⟨g u₀⟩ 0 ≤ 2 * ε :=
    @Metric.IsEpsIsometry.pointedGHDist_le (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
      (EuclideanSpace ℝ (Fin n)) _ (N.toNormedAddCommGroup hN).toMetricSpace ε ⟨g u₀⟩ 0 _ heps
  have hdist_nn : 0 ≤ @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
      (EuclideanSpace ℝ (Fin n)) _ (N.toNormedAddCommGroup hN).toPseudoMetricSpace
      ⟨g u₀⟩ 0 :=
    @Metric.pointedGHDist_nonneg (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
      (EuclideanSpace ℝ (Fin n)) _ (N.toNormedAddCommGroup hN).toPseudoMetricSpace ⟨g u₀⟩ 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdist_nn]
  exact hdist_le.trans_lt h2ε

/-- **Kirchheim's blow-up theorem** (sequential form): along any sequence `lam k → 0⁺`, the
rescaled pointed metric spaces `(X, (lam k)⁻¹ • d, g u₀)` converge in `pointedGHDist` to
`(EuclideanSpace ℝ (Fin n), N, 0)`. -/
theorem tendsto_pointedGHDist_rescaledMetric_seq_of_hasLocalMetricDerivAt
    {n : ℕ} {X : Type*} [MetricSpace X]
    {U : Set X} (hU : IsOpen U) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {f : X → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → X}
    (hf_maps : MapsTo f U V) (hg_maps : MapsTo g V U)
    (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ v ∈ V, f (g v) = v)
    {K₁ K₂ : ℝ≥0} (hf_bi : BiLipschitzOnWith K₁ K₂ f U)
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hN : ∀ v, N v = 0 → v = 0)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hg_md : HasLocalMetricDerivAt g V N u₀)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hlam_lim : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun k ↦
      @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
        (EuclideanSpace ℝ (Fin n)) _ (N.toNormedAddCommGroup hN).toPseudoMetricSpace
        ⟨g u₀⟩ 0)
      atTop (𝓝 0) := by
  have hcont := tendsto_pointedGHDist_rescaledMetric_of_hasLocalMetricDerivAt hU hV hf_maps hg_maps
    hgf hfg hf_bi hN hg_md
  have hseq : Tendsto (fun k ↦ (⟨lam k, hlam_pos k⟩ : {c : ℝ // 0 < c})) atTop
      (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_lim
      (Eventually.of_forall hlam_pos))
  exact hcont.comp hseq

universe u v

/-- **Almost-everywhere finite-dimensional Banach blow-up and tangent uniqueness** on open
bi-Lipschitz charts: for `μH[n]`-almost every `x ∈ U`, there exists an `n`-dimensional real normed
space `(E, ‖·‖)` (proper and finite-dimensional) such that `(X, λ⁻¹ • d, x) → (E, 0)` in pointed
Gromov–Hausdorff distance as `λ → 0⁺`, and every proper pointed Gromov–Hausdorff limit along a
sequence `λ_k → 0⁺` is pointed isometric to `(E, 0)`. -/
theorem exists_normedSpace_tendsto_pointedGHDist_zero_of_isOpen_biLipschitz
    {n : ℕ} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {K₁ K₂ : ℝ≥0} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf_bi : BiLipschitzOnWith K₁ K₂ f U) (hf_img : f '' U = V) :
    ∀ᵐ x ∂μH[(n : ℝ)], x ∈ U →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
        Module.finrank ℝ E = n ∧ ProperSpace E ∧
        Tendsto (fun lam : {c : ℝ // 0 < c} ↦
          @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X) E _
            inferInstance ⟨x⟩ 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
        (∀ {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
          Tendsto (fun k ↦
            @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
              E _ inferInstance ⟨x⟩ 0)
            atTop (𝓝 0)) ∧
        (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
          (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
          Tendsto (fun k ↦
            @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
              Y _ _ ⟨x⟩ y)
            atTop (𝓝 0) →
          Nonempty {e : E ≃ᵢ Y // e 0 = y}) := by
  filter_upwards [ae_exists_hasLocalMetricDerivAt_of_biLipschitzOnWith hV hf_bi hf_img]
    with x hx hxU
  obtain ⟨g, hg_maps, hgf, hfg, N, hN, hg_md⟩ := hx hxU
  have hf_maps : MapsTo f U V := hf_img ▸ mapsTo_image f U
  have hgx : g (f x) = x := hgf x hxU
  let E := EuclideanSpace ℝ (Fin n)
  let instG : NormedAddCommGroup E := N.toNormedAddCommGroup hN
  let instS : @NormedSpace ℝ E _ instG.toSeminormedAddCommGroup := N.toNormedSpace hN
  let eL : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (EuclideanSpace ℝ (Fin n)) E inferInstance
      instG.toSeminormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      inferInstance instS.toModule :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfin : @Module.finrank ℝ E _ instG.toSeminormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      instS.toModule = n :=
    (LinearEquiv.finrank_eq eL).symm.trans finrank_euclideanSpace_fin
  have hfinite : @Module.Finite ℝ E _
      instG.toSeminormedAddCommGroup.toAddCommGroup.toAddCommMonoid instS.toModule :=
    @Module.Finite.equiv ℝ (EuclideanSpace ℝ (Fin n)) E _ _ _ _ _ _ eL
  have hprop : @ProperSpace E instG.toMetricSpace.toPseudoMetricSpace :=
    @FiniteDimensional.proper ℝ _ E instG instS _ hfinite
  have hcont := tendsto_pointedGHDist_rescaledMetric_of_hasLocalMetricDerivAt hU hV hf_maps hg_maps
    hgf hfg hf_bi hN hg_md
  rw [hgx] at hcont
  refine ⟨E, instG, instS, hfin, hprop, hcont, ?_, ?_⟩
  · intro lam hlam_pos hlam_lim
    have hseq := tendsto_pointedGHDist_rescaledMetric_seq_of_hasLocalMetricDerivAt hU hV hf_maps
      hg_maps hgf hfg hf_bi hN hg_md hlam_pos hlam_lim
    rwa [hgx] at hseq
  · intro Y _ _ y lam hlam_pos hlam_lim hY_lim
    have hseq := tendsto_pointedGHDist_rescaledMetric_seq_of_hasLocalMetricDerivAt hU hV hf_maps
      hg_maps hgf hfg hf_bi hN hg_md hlam_pos hlam_lim
    rw [hgx] at hseq
    have htri : ∀ k : ℕ, @Metric.pointedGHDist E Y instG.toPseudoMetricSpace _ 0 y ≤
        @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
          E _ instG.toPseudoMetricSpace ⟨x⟩ 0 +
        @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
          Y _ _ ⟨x⟩ y := fun k ↦ by
      have h1 := @Metric.pointedGHDist_triangle E
        (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X) Y
        instG.toMetricSpace _ _ 0 ⟨x⟩ y
      rwa [@Metric.pointedGHDist_comm E
        (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
        instG.toPseudoMetricSpace _ 0 ⟨x⟩] at h1
    have hsum : Tendsto (fun k ↦
        @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
          E _ instG.toPseudoMetricSpace ⟨x⟩ 0 +
        @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
          Y _ _ ⟨x⟩ y) atTop (𝓝 0) := by
      simpa using hseq.add hY_lim
    have hle0 : @Metric.pointedGHDist E Y instG.toPseudoMetricSpace _ 0 y ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall htri)
    have h0 : @Metric.pointedGHDist E Y instG.toPseudoMetricSpace _ 0 y = 0 :=
      le_antisymm hle0 (@Metric.pointedGHDist_nonneg E Y instG.toPseudoMetricSpace _ 0 y)
    exact (@Metric.pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv E Y
      instG.toMetricSpace hprop _ _ 0 y).1 h0

end KirchheimBlowup

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private lemma dist_euclideanFinOne_eq {u v : EuclideanSpace ℝ (Fin 1)} :
    dist u v = |u 0 - v 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs, PiLp.sub_apply]

private lemma norm_piLpFour_finTwo_apply (v : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
    ‖v‖ = ((|v 0| ^ (4 : ℝ) + |v 1| ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)) := by
  have hp : (0 : ℝ) < (4 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.norm_eq_sum hp]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private lemma tendsto_pointedGHDist_congr_right {X Y₁ Y₂ : Type*} [MetricSpace X]
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] {x₀ : X} {y₁ : Y₁} {y₂ : Y₂}
    (e : Y₁ ≃ Y₂) (he_dist : ∀ u v, dist (e u) (e v) = dist u v) (he : e y₁ = y₂)
    (h : Tendsto (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
        Y₁ _ _ ⟨x₀⟩ y₁) (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) :
    Tendsto (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
        Y₂ _ _ ⟨x₀⟩ y₂) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  let eIso : Y₁ ≃ᵢ Y₂ := { toEquiv := e, isometry_toFun := Isometry.of_dist_eq he_dist }
  have hcongr : (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
        Y₂ _ _ ⟨x₀⟩ y₂) =
      (fun lam : {c : ℝ // 0 < c} ↦
        @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
          Y₁ _ _ ⟨x₀⟩ y₁) := by
    ext lam
    have heq := @Metric.pointedGHDist_congr
      (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
      (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X) Y₁ Y₂ _ _ _ _
      (IsometryEquiv.refl _) eIso ⟨x₀⟩ y₁
    have hrefl : (IsometryEquiv.refl
        (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)) ⟨x₀⟩ = ⟨x₀⟩ := rfl
    have heIso : eIso y₁ = y₂ := he
    rwa [hrefl, heIso] at heq
  rwa [hcongr]

private lemma tendsto_pointedGHDist_euclideanFinOne_to_scaledReal
    {X : Type*} [MetricSpace X] {x₀ : X}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin 1))} (hN : ∀ v, N v = 0 → v = 0)
    (hN_eq : ∀ v : EuclideanSpace ℝ (Fin 1), N v = 2 * |v 0|)
    {Nreal : Seminorm ℝ ℝ} (hNreal : ∀ t, Nreal t = 0 → t = 0)
    (hNreal_eq : ∀ t : ℝ, Nreal t = 2 * |t|)
    (hlim : Tendsto (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
        (EuclideanSpace ℝ (Fin 1)) _ (N.toNormedAddCommGroup hN).toPseudoMetricSpace
        ⟨x₀⟩ 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) :
    Tendsto (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X) ℝ _
        (Nreal.toNormedAddCommGroup hNreal).toPseudoMetricSpace ⟨x₀⟩ 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ ℝ :=
    { toFun := fun u ↦ u 0
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      left_inv := fun u ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  have he0 : e 0 = 0 := by change (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0; simp
  refine @tendsto_pointedGHDist_congr_right X (EuclideanSpace ℝ (Fin 1)) ℝ _
    (N.toNormedAddCommGroup hN).toPseudoMetricSpace
    (Nreal.toNormedAddCommGroup hNreal).toPseudoMetricSpace x₀ 0 0 e (fun u v ↦ ?_) he0 hlim
  rw [Seminorm.dist_toNormedAddCommGroup_eq, Seminorm.dist_toNormedAddCommGroup_eq,
    hNreal_eq, hN_eq]
  change 2 * |u 0 - v 0| = 2 * |(u - v) 0|
  rw [PiLp.sub_apply]

namespace KirchheimPiLpFour

/-- Canonical `Fact ((1 : ℝ≥0∞) ≤ 4)` scoped to `Metric.KirchheimPiLpFour`, enabling normed/metric
instances on `PiLp 4` in this section without registering a global `Fact` instance. -/
scoped instance instFactOneLeFourENNReal : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

end KirchheimPiLpFour

section PiLpFourWitness

open scoped Metric.KirchheimPiLpFour

private noncomputable def piLpFourEquivEuclidean :
    PiLp 4 (fun _ : Fin 2 ↦ ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 4 ℝ (fun _ : Fin 2 ↦ ℝ)).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm

private lemma piLpFourEquivEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    piLpFourEquivEuclidean.symm v = WithLp.toLp 4 v.ofLp := by
  ext i; simp [piLpFourEquivEuclidean, PiLp.coe_continuousLinearEquiv]

private lemma piLpFourEquivEuclidean_apply (x : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
    piLpFourEquivEuclidean x = WithLp.toLp 2 x.ofLp := by
  ext i; simp [piLpFourEquivEuclidean, PiLp.coe_continuousLinearEquiv]

private noncomputable def piLpFourSymmCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] PiLp 4 (fun _ : Fin 2 ↦ ℝ) :=
  (piLpFourEquivEuclidean.symm :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] PiLp 4 (fun _ : Fin 2 ↦ ℝ))

private noncomputable def piLpFourSeminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (normSeminorm ℝ (PiLp 4 (fun _ : Fin 2 ↦ ℝ))).comp piLpFourSymmCLM.toLinearMap

private lemma piLpFourSeminorm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    piLpFourSeminorm v = ‖WithLp.toLp 4 v.ofLp‖ := by
  change ‖piLpFourEquivEuclidean.symm v‖ = ‖WithLp.toLp 4 v.ofLp‖
  rw [piLpFourEquivEuclidean_symm_apply]

private lemma piLpFourSeminorm_posDef (v : EuclideanSpace ℝ (Fin 2))
    (hv : piLpFourSeminorm v = 0) : v = 0 := by
  have hnorm : ‖piLpFourEquivEuclidean.symm v‖ = 0 := by simpa [piLpFourSeminorm,
    piLpFourSymmCLM] using hv
  have h0 : piLpFourEquivEuclidean.symm v = 0 := norm_eq_zero.1 hnorm
  simpa using congrArg piLpFourEquivEuclidean h0

private lemma piLpFourSeminorm_ne_euclidean :
    piLpFourSeminorm ≠ normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) := by
  intro heq
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hval := congrArg (fun S : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) ↦ S w ^ 4) heq
  have hL : piLpFourSeminorm w ^ 4 = 2 := by
    rw [piLpFourSeminorm_apply, norm_piLpFour_finTwo_apply]
    have h2 : (|(WithLp.toLp 4 w.ofLp) 0| ^ (4 : ℝ) +
        |(WithLp.toLp 4 w.ofLp) 1| ^ (4 : ℝ)) = (2 : ℝ) := by
      simp [w]; norm_num
    rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hR : (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) w) ^ 4 = 4 := by
    rw [coe_normSeminorm]
    have hsq : ‖w‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w]
    calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hsq]
      _ = 4 := by norm_num
  rw [hL, hR] at hval
  norm_num at hval

private lemma piLpFour_hasLocalMetricDerivAt (x₀ : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
    HasLocalMetricDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 4 v.ofLp)
      univ piLpFourSeminorm (WithLp.toLp 2 x₀.ofLp) := by
  have hg_md : HasLocalMetricDerivAt piLpFourSymmCLM univ piLpFourSeminorm
      (piLpFourEquivEuclidean x₀) :=
    hasLocalMetricDerivAt_of_hasFDerivAt piLpFourSymmCLM.hasFDerivAt (mem_univ _)
  have he_symm_fn : (piLpFourSymmCLM :
      EuclideanSpace ℝ (Fin 2) → PiLp 4 (fun _ : Fin 2 ↦ ℝ)) =
      fun v ↦ WithLp.toLp 4 v.ofLp := funext piLpFourEquivEuclidean_symm_apply
  rwa [← he_symm_fn, ← piLpFourEquivEuclidean_apply]

private lemma piLpFour_blowup_tendsto_seminorm (x₀ : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
    Tendsto (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2)
        (PiLp 4 (fun _ : Fin 2 ↦ ℝ))) (EuclideanSpace ℝ (Fin 2)) _
        (piLpFourSeminorm.toNormedAddCommGroup piLpFourSeminorm_posDef).toPseudoMetricSpace
        ⟨x₀⟩ 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have hlip : LipschitzWith 2 (piLpFourEquivEuclidean :
      PiLp 4 (fun _ : Fin 2 ↦ ℝ) → EuclideanSpace ℝ (Fin 2)) := by
    have hcomp : LipschitzWith ((Fintype.card (Fin 2) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * 1)
        ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘
          (WithLp.ofLp : PiLp 4 (fun _ : Fin 2 ↦ ℝ) → Fin 2 → ℝ)) :=
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (PiLp.lipschitzWith_ofLp 4 (fun _ : Fin 2 ↦ ℝ))
    have hfn : (piLpFourEquivEuclidean :
        PiLp 4 (fun _ : Fin 2 ↦ ℝ) → EuclideanSpace ℝ (Fin 2)) =
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘
          (WithLp.ofLp : PiLp 4 (fun _ : Fin 2 ↦ ℝ) → Fin 2 → ℝ) :=
      funext piLpFourEquivEuclidean_apply
    rw [hfn]
    refine hcomp.weaken ?_
    rw [Fintype.card_fin, mul_one, ← NNReal.coe_le_coe]
    push_cast
    have h24 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [h24, ← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (zero_le_two)]
  have hanti : AntilipschitzOnWith 2 (piLpFourEquivEuclidean :
      PiLp 4 (fun _ : Fin 2 ↦ ℝ) → EuclideanSpace ℝ (Fin 2)) univ := by
    have hcomp : AntilipschitzWith ((Fintype.card (Fin 2) : ℝ≥0) ^ (1 / (4 : ℝ≥0∞)).toReal * 1)
        ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘
          (WithLp.ofLp : PiLp 4 (fun _ : Fin 2 ↦ ℝ) → Fin 2 → ℝ)) :=
      (PiLp.antilipschitzWith_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (PiLp.antilipschitzWith_ofLp 4 (fun _ : Fin 2 ↦ ℝ))
    have hfn : (piLpFourEquivEuclidean :
        PiLp 4 (fun _ : Fin 2 ↦ ℝ) → EuclideanSpace ℝ (Fin 2)) =
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘
          (WithLp.ofLp : PiLp 4 (fun _ : Fin 2 ↦ ℝ) → Fin 2 → ℝ) :=
      funext piLpFourEquivEuclidean_apply
    rw [hfn]
    refine hcomp.antilipschitzOnWith.mono_const ?_
    rw [Fintype.card_fin, mul_one, ← NNReal.coe_le_coe]
    push_cast
    have h14 : (1 / (4 : ℝ≥0∞)).toReal = 1 / 4 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [h14]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one 2)
  have hf_bi : BiLipschitzOnWith 2 2 (piLpFourEquivEuclidean :
      PiLp 4 (fun _ : Fin 2 ↦ ℝ) → EuclideanSpace ℝ (Fin 2)) univ :=
    ⟨hanti, hlip.lipschitzOnWith⟩
  have hg_md : HasLocalMetricDerivAt piLpFourSymmCLM univ piLpFourSeminorm
      (piLpFourEquivEuclidean x₀) :=
    hasLocalMetricDerivAt_of_hasFDerivAt piLpFourSymmCLM.hasFDerivAt (mem_univ _)
  have hgf : ∀ x ∈ (univ : Set (PiLp 4 (fun _ : Fin 2 ↦ ℝ))),
      piLpFourSymmCLM (piLpFourEquivEuclidean x) = x := fun x _ ↦
    piLpFourEquivEuclidean.symm_apply_apply x
  have hfg : ∀ v ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      piLpFourEquivEuclidean (piLpFourSymmCLM v) = v := fun v _ ↦
    piLpFourEquivEuclidean.apply_symm_apply v
  have hlim := tendsto_pointedGHDist_rescaledMetric_of_hasLocalMetricDerivAt isOpen_univ isOpen_univ
    (mapsTo_univ _ _) (mapsTo_univ _ _) hgf hfg hf_bi piLpFourSeminorm_posDef hg_md
  exact hlim.congr fun lam ↦ congrArg (fun z : PiLp 4 (fun _ : Fin 2 ↦ ℝ) ↦
    @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2)
      (PiLp 4 (fun _ : Fin 2 ↦ ℝ))) (EuclideanSpace ℝ (Fin 2)) _
      (piLpFourSeminorm.toNormedAddCommGroup piLpFourSeminorm_posDef).toPseudoMetricSpace
      ⟨z⟩ 0) (piLpFourEquivEuclidean.symm_apply_apply x₀)

/-- **Non-Euclidean normed blow-up witness**: on `X = PiLp 4 (fun _ : Fin 2 ↦ ℝ)`, the
identity chart on `Set.univ` realizes `HasLocalMetricDerivAt` with a positive-definite
non-Euclidean `ℓ⁴`-norm seminorm `N` (`N v = ‖WithLp.toLp 4 v.ofLp‖`), and the rescaled pointed
spaces `(X, λ⁻¹ • d, x₀)` converge in pointed Gromov–Hausdorff distance to `(X, 0)` itself as
`λ → 0⁺`. -/
theorem tendsto_pointedGHDist_rescaledMetric_piLpFour (x₀ : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
    (∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ v, N v = 0 → v = 0) ∧
      N ≠ normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ v, N v = ‖WithLp.toLp 4 v.ofLp‖) ∧
      HasLocalMetricDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 4 v.ofLp)
        univ N (WithLp.toLp 2 x₀.ofLp)) ∧
    Tendsto (fun lam : {c : ℝ // 0 < c} ↦
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2)
        (PiLp 4 (fun _ : Fin 2 ↦ ℝ))) (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) _ _ ⟨x₀⟩ 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  refine ⟨⟨piLpFourSeminorm, piLpFourSeminorm_posDef, piLpFourSeminorm_ne_euclidean,
    piLpFourSeminorm_apply, piLpFour_hasLocalMetricDerivAt x₀⟩,
    @tendsto_pointedGHDist_congr_right
      (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) (EuclideanSpace ℝ (Fin 2)) (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) _
      (piLpFourSeminorm.toNormedAddCommGroup piLpFourSeminorm_posDef).toPseudoMetricSpace _
      x₀ 0 0 piLpFourEquivEuclidean.symm.toEquiv (fun u v ↦ ?_)
      (map_zero piLpFourEquivEuclidean.symm) (piLpFour_blowup_tendsto_seminorm x₀)⟩
  change dist (piLpFourEquivEuclidean.symm u) (piLpFourEquivEuclidean.symm v) =
    @dist (EuclideanSpace ℝ (Fin 2))
      (piLpFourSeminorm.toNormedAddCommGroup piLpFourSeminorm_posDef).toPseudoMetricSpace.toDist
      u v
  rw [Seminorm.dist_toNormedAddCommGroup_eq, dist_eq_norm, ← map_sub]
  simp [piLpFourSeminorm, piLpFourSymmCLM]

end PiLpFourWitness

/-- **Global `2`-scaled witness on `ℝ`**: via the bi-Lipschitz chart `g(u) = 2 * u 0` (inverse to
`x ↦ 2⁻¹ * x`), the blow-up of `(ℝ, |·|)` at any `x₀ : ℝ` converges in pointed Gromov–Hausdorff
distance to `(ℝ, 2 * |·|)`. -/
theorem tendsto_pointedGHDist_rescaledMetric_mulTwo (x₀ : ℝ) :
    let Nreal : Seminorm ℝ ℝ := (normSeminorm ℝ ℝ).comp ((2 : ℝ) • LinearMap.id)
    ∃ hNreal : (∀ t, Nreal t = 0 → t = 0),
      (∀ t, Nreal t = 2 * |t|) ∧
      Tendsto (fun lam : {c : ℝ // 0 < c} ↦
        @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) ℝ) ℝ _
          (Nreal.toNormedAddCommGroup hNreal).toPseudoMetricSpace ⟨x₀⟩ 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  intro Nreal
  have hNreal_eq : ∀ t : ℝ, Nreal t = 2 * |t| := fun t ↦ by simp [Nreal]
  have hNreal : ∀ t, Nreal t = 0 → t = 0 := fun t ht ↦ by
    rw [hNreal_eq] at ht
    exact abs_eq_zero.1 (by linarith : |t| = 0)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ ↦ (2 : ℝ)⁻¹ * x)
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ 2 * u 0
  have hgf : ∀ x ∈ (univ : Set ℝ), g (f x) = x := fun x _ ↦ by simp [f, g]
  have hfg : ∀ u ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), f (g u) = u := fun u _ ↦ by
    ext i; fin_cases i; simp [f, g]
  have hf_bi : BiLipschitzOnWith 2 2⁻¹ f univ := by
    rw [biLipschitzOnWith_iff_dist]
    intro x _ y _
    have hdist : dist (f x) (f y) = (2 : ℝ)⁻¹ * dist x y := by
      rw [dist_euclideanFinOne_eq, Real.dist_eq]
      simp only [f, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    rw [hdist]
    have hd : 0 ≤ dist x y := dist_nonneg
    simp only [NNReal.coe_ofNat, NNReal.coe_inv]
    exact ⟨by linarith, by linarith⟩
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 : ℝ) • PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := (normSeminorm ℝ ℝ).comp A.toLinearMap
  have hN_eq : ∀ v : EuclideanSpace ℝ (Fin 1), N v = 2 * |v 0| := fun v ↦ by
    simp [N, A]
  have hN : ∀ v, N v = 0 → v = 0 := fun v hv ↦ by
    rw [hN_eq] at hv
    have hv0 : v 0 = 0 := abs_eq_zero.1 (by linarith : |v 0| = 0)
    ext i; fin_cases i; exact hv0
  have hg_hasFDeriv : HasFDerivAt g A (f x₀) := by
    have hlin : g = (A : EuclideanSpace ℝ (Fin 1) → ℝ) := by ext u; simp [g, A]
    rw [hlin]
    exact A.hasFDerivAt
  have hg_md : HasLocalMetricDerivAt g univ N (f x₀) :=
    hasLocalMetricDerivAt_of_hasFDerivAt hg_hasFDeriv (mem_univ _)
  have hlim := tendsto_pointedGHDist_rescaledMetric_of_hasLocalMetricDerivAt isOpen_univ isOpen_univ
    (mapsTo_univ _ _) (mapsTo_univ _ _) hgf hfg hf_bi hN hg_md
  rw [hgf x₀ (mem_univ _)] at hlim
  exact ⟨hNreal, hNreal_eq,
    tendsto_pointedGHDist_euclideanFinOne_to_scaledReal hN hN_eq hNreal hNreal_eq hlim⟩

/-- **Local cubic-perturbed bi-Lipschitz witness on `ℝ`**: the nonlinear local chart
`g(u) = 2 * u 0 + (u 0) ^ 3` maps `V = ball 0 1` bi-Lipschitzly onto `U = ball 0 3` with
`HasLocalMetricDerivAt g V (2 * |·|) 0`, and the blow-up of `(ℝ, |·|)` at `0` converges in
pointed Gromov–Hausdorff distance to `(ℝ, 2 * |·|)`. -/
theorem tendsto_pointedGHDist_rescaledMetric_cubicPerturbed :
    let Nreal : Seminorm ℝ ℝ := (normSeminorm ℝ ℝ).comp ((2 : ℝ) • LinearMap.id)
    let V : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ 2 * u 0 + (u 0) ^ 3
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 : ℝ) • PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := (normSeminorm ℝ ℝ).comp A.toLinearMap
    HasLocalMetricDerivAt g V N 0 ∧
    ∃ hNreal : (∀ t, Nreal t = 0 → t = 0),
      (∀ t, Nreal t = 2 * |t|) ∧
      Tendsto (fun lam : {c : ℝ // 0 < c} ↦
        @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) ℝ) ℝ _
          (Nreal.toNormedAddCommGroup hNreal).toPseudoMetricSpace ⟨0⟩ 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  classical
  intro Nreal V g A N
  let φ : ℝ → ℝ := fun t ↦ 2 * t + t ^ 3
  have hφ_sub (a b : ℝ) : φ a - φ b = (a - b) * (2 + a ^ 2 + a * b + b ^ 2) := by
    dsimp [φ]; ring
  have hφ_factor_ge (a b : ℝ) : 2 ≤ 2 + a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
  have hφ_factor_le {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
      2 + a ^ 2 + a * b + b ^ 2 ≤ 5 := by
    have h1 := abs_lt.1 ha
    have h2 := abs_lt.1 hb
    nlinarith
  have hφ_strict : StrictMono φ := fun a b hab ↦ by
    have hsub := hφ_sub b a
    have hpos : 0 < (b - a) * (2 + b ^ 2 + b * a + a ^ 2) :=
      mul_pos (sub_pos.2 hab) (by linarith [hφ_factor_ge b a])
    linarith
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  let U : Set ℝ := ball 0 3
  have hφ_img : ∀ y ∈ U, ∃ t ∈ Ioo (-1 : ℝ) 1, φ t = y := fun y hy ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
    have hIVT : Ioo (φ (-1)) (φ 1) ⊆ φ '' Ioo (-1) 1 :=
      intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hφ_cont.continuousOn
    have hy' : y ∈ Ioo (φ (-1)) (φ 1) := by
      have hm : φ (-1) = -3 := by dsimp [φ]; norm_num
      have hp : φ 1 = 3 := by dsimp [φ]; norm_num
      rw [hm, hp]; exact hy
    exact hIVT hy'
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦
    if hy : y ∈ U then WithLp.toLp 2 (fun _ ↦ (hφ_img y hy).choose) else 0
  have hf_maps : MapsTo f U V := fun y hy ↦ by
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hy), mem_ball, dist_euclideanFinOne_eq, PiLp.zero_apply,
      sub_zero, PiLp.toLp_apply]
    exact abs_lt.2 (hφ_img y hy).choose_spec.1
  have hg_maps : MapsTo g V U := fun u hu ↦ by
    rw [mem_ball, dist_euclideanFinOne_eq, PiLp.zero_apply, sub_zero] at hu
    rw [mem_ball, Real.dist_eq, sub_zero]
    change |φ (u 0)| < 3
    rw [show φ (u 0) = u 0 * (2 + (u 0) ^ 2) by dsimp [φ]; ring, abs_mul]
    have hpos : 0 ≤ 2 + (u 0) ^ 2 := by positivity
    rw [abs_of_nonneg hpos]
    have hsq : (u 0) ^ 2 < 1 := by nlinarith [abs_lt.1 hu]
    nlinarith [abs_nonneg (u 0)]
  have hfg : ∀ v ∈ V, f (g v) = v := fun v hv ↦ by
    have hvU : g v ∈ U := hg_maps hv
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hvU)]
    have h_eq : φ (hφ_img (g v) hvU).choose = φ (v 0) := (hφ_img (g v) hvU).choose_spec.2
    have h0 : (hφ_img (g v) hvU).choose = v 0 := hφ_strict.injective h_eq
    ext i; fin_cases i; exact h0
  have hgf : ∀ y ∈ U, g (f y) = y := fun y hy ↦ by
    dsimp only [f, g]
    rw [dite_eq_left_of_eq_true (eq_true hy), PiLp.toLp_apply]
    exact (hφ_img y hy).choose_spec.2
  have hf_bi : BiLipschitzOnWith 5 2⁻¹ f U := by
    rw [biLipschitzOnWith_iff_dist]
    intro x hx y hy
    have hfx_V : f x ∈ V := hf_maps hx
    have hfy_V : f y ∈ V := hf_maps hy
    rw [mem_ball, dist_euclideanFinOne_eq, PiLp.zero_apply, sub_zero] at hfx_V hfy_V
    have hdiff : dist x y = |φ (f x 0) - φ (f y 0)| := by
      rw [Real.dist_eq, show φ (f x 0) = g (f x) from rfl,
        show φ (f y 0) = g (f y) from rfl, hgf x hx, hgf y hy]
    rw [hdiff, hφ_sub, abs_mul, dist_euclideanFinOne_eq]
    have hf_ge := hφ_factor_ge (f x 0) (f y 0)
    have hf_le := hφ_factor_le hfx_V hfy_V
    have hfac_nn : 0 ≤ 2 + (f x 0) ^ 2 + (f x 0) * (f y 0) + (f y 0) ^ 2 := by linarith
    rw [abs_of_nonneg hfac_nn]
    simp only [NNReal.coe_ofNat, NNReal.coe_inv]
    exact ⟨by nlinarith [abs_nonneg (f x 0 - f y 0)], by nlinarith [abs_nonneg (f x 0 - f y 0)]⟩
  have hg_hasFDeriv : HasFDerivAt g A 0 := by
    have hφ_d : HasDerivAt φ 2 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℝ)
      have h12 := h1.add h2
      change HasDerivAt (fun t : ℝ ↦ 2 * t + t ^ 3) (2 + 0) 0 at h12
      simpa [φ] using h12
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hp0 : p0 0 = 0 := map_zero p0
    have hφ_d0 : HasDerivAt φ 2 (p0 0) := by rwa [hp0]
    have hcomp : HasFDerivAt (fun u ↦ φ (p0 u)) ((2 : ℝ) • p0) 0 :=
      hφ_d0.comp_hasFDerivAt 0 p0.hasFDerivAt
    exact hcomp
  have hg_md : HasLocalMetricDerivAt g V N 0 :=
    hasLocalMetricDerivAt_of_hasFDerivAt hg_hasFDeriv (mem_ball_self zero_lt_one)
  have hNreal_eq : ∀ t : ℝ, Nreal t = 2 * |t| := fun t ↦ by simp [Nreal]
  have hNreal : ∀ t, Nreal t = 0 → t = 0 := fun t ht ↦ by
    rw [hNreal_eq] at ht
    exact abs_eq_zero.1 (by linarith : |t| = 0)
  have hN_eq : ∀ v : EuclideanSpace ℝ (Fin 1), N v = 2 * |v 0| := fun v ↦ by simp [N, A]
  have hN : ∀ v, N v = 0 → v = 0 := fun v hv ↦ by
    rw [hN_eq] at hv
    have hv0 : v 0 = 0 := abs_eq_zero.1 (by linarith : |v 0| = 0)
    ext i; fin_cases i; exact hv0
  have hlim := tendsto_pointedGHDist_rescaledMetric_of_hasLocalMetricDerivAt isOpen_ball isOpen_ball
    hf_maps hg_maps hgf hfg hf_bi hN hg_md
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hlim
  exact ⟨hg_md, hNreal, hNreal_eq,
    tendsto_pointedGHDist_euclideanFinOne_to_scaledReal hN hN_eq hNreal hNreal_eq hlim⟩

end Witnesses

end Metric
