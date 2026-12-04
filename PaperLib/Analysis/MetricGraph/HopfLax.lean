module

public import PaperLib.Analysis.MetricGraph.Gluing
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Hopf–Lax Semigroup and Vertex-Clamping Retraction on Metric Multigraphs

Develops the metric Hopf–Lax evolution semigroup and the vertex-clamping retraction on metric
multigraphs:

1. **Metric Hopf–Lax semigroup (`MetricGraph.graphHopfLax`)**: for an arbitrary metric multigraph
   `G : MetricGraph V BEdge Ray` (`[Fact G.IsPreconnected]`), real exponent `r`, initial potential
   `g : G.Point → ℝ`, and time `s : ℝ`,
   `graphHopfLax G r g s x := ⨅ y : G.Point, (g y + dist x y ^ r / s ^ (r - 1))`, with
   definitional API (`graphHopfLax_def`), upper bound `graphHopfLax_le_self`, Kantorovich dual
   lower bound `le_graphHopfLax_target`, discrete Hamilton–Jacobi subsolution inequality
   `graphHopfLax_subsolution`, time antitonicity `graphHopfLax_antitone_time`, joint continuity on
   `(0, ∞) × G.Point` (`continuousOn_graphHopfLax`), and composition continuity
   `continuous_graphHopfLax_comp` on connected compact rayless graphs.
2. **Vertex-clamping retraction (`MetricGraph.clampCoord`, `MetricGraph.vertexClamp`)**: for a
   rayless metric multigraph `G : MetricGraph V BEdge Empty`, clamps each bounded-edge coordinate
   on `[0, L]` onto `[0, L]` collapsing `ε`-collars around `0` and `L` (`clampCoord`), inducing
   the vertex-fixing Lipschitz retraction `vertexClamp G ε : G.Point → G.Point` with
   displacement bound `dist_vertexClamp_self_le` and global continuity `continuous_vertexClamp`.
3. **Positive and negative witnesses on `segmentGraph 1 zero_lt_one`**: exact evaluation
   `segmentGraph_graphHopfLax_witness` for `r = 2`, `g x = dist x (.vertex false)` at
   `x = .vertex true`, `s = 1`, explicit fixed-endpoint and contraction witness
   `segmentGraph_vertexClamp_witness`, and sharpness/failure witnesses
   `segmentGraph_hopfLax_zero_exp_not_le_self`, `segmentGraph_hopfLax_zero_time_not_antitone`,
   and `segmentGraph_vertexClamp_not_continuous`.

## Main declarations

- `MetricGraph.graphHopfLax`, `MetricGraph.graphHopfLax_def`, `MetricGraph.graphHopfLax_le_self`,
  `MetricGraph.le_graphHopfLax_target`, `MetricGraph.graphHopfLax_subsolution`,
  `MetricGraph.graphHopfLax_antitone_time`, `MetricGraph.continuousOn_graphHopfLax`,
  `MetricGraph.continuous_graphHopfLax_comp`
- `MetricGraph.clampCoord`, `MetricGraph.clampCoord_def`, `MetricGraph.clampCoord_of_le`,
  `MetricGraph.clampCoord_of_ge`, `MetricGraph.abs_clampCoord_sub_le`,
  `MetricGraph.abs_clampCoord_sub_self_le`
- `MetricGraph.vertexClamp`, `MetricGraph.vertexClamp_def`, `MetricGraph.vertexClamp_vertex`,
  `MetricGraph.vertexClamp_edgeMap`, `MetricGraph.dist_vertexClamp_edgeMap_le`,
  `MetricGraph.dist_vertexClamp_self_le`, `MetricGraph.continuous_vertexClamp`
- `MetricGraph.segmentGraph_graphHopfLax_witness`, `MetricGraph.segmentGraph_vertexClamp_witness`,
  `MetricGraph.segmentGraph_hopfLax_zero_exp_not_le_self`,
  `MetricGraph.segmentGraph_hopfLax_zero_time_not_antitone`,
  `MetricGraph.segmentGraph_vertexClamp_not_continuous`
-/

@[expose] public section

namespace MetricGraph

open Set Filter Topology

/-! ### 1. Metric Hopf–Lax Semigroup -/

section GraphHopfLax
variable {V BEdge Ray : Type*}

/-- Metric Hopf–Lax semigroup $H_s g(x) = \inf_y (g(y) + d(x,y)^r / s^{r-1})$ on `G.Point`. -/
noncomputable def graphHopfLax (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (r : ℝ) (g : G.Point → ℝ) (s : ℝ) (x : G.Point) : ℝ :=
  ⨅ y : G.Point, (g y + dist x y ^ r / s ^ (r - 1))

/-- Definitional unfolding of `MetricGraph.graphHopfLax`. -/
lemma graphHopfLax_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (r : ℝ) (g : G.Point → ℝ) (s : ℝ) (x : G.Point) :
    graphHopfLax G r g s x = ⨅ y : G.Point, (g y + dist x y ^ r / s ^ (r - 1)) := rfl

private lemma graphHopfLax_bddBelow (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (r : ℝ) {s : ℝ} (hs : 0 < s) {g : G.Point → ℝ} {M : ℝ} (hg : ∀ y, M ≤ g y) (x : G.Point) :
    BddBelow (range fun y : G.Point ↦ g y + dist x y ^ r / s ^ (r - 1)) :=
  ⟨M, by
    rintro _ ⟨y, rfl⟩
    linarith [hg y, div_nonneg (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) r)
      (Real.rpow_nonneg hs.le (r - 1))]⟩

/-- Upper bound `graphHopfLax G r g s x ≤ g x` for all `r > 0` and `s > 0`. -/
theorem graphHopfLax_le_self (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {g : G.Point → ℝ} {M : ℝ} (hg : ∀ y, M ≤ g y)
    (x : G.Point) : graphHopfLax G r g s x ≤ g x :=
  (ciInf_le (graphHopfLax_bddBelow G r hs hg x) x).trans_eq (by simp [Real.zero_rpow hr.ne'])

/-- Terminal-time lower bound from dual feasibility `φ x + ψ y ≤ dist x y ^ r`. -/
theorem le_graphHopfLax_target (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {r T : ℝ} (hT : 0 < T) {φ ψ : G.Point → ℝ} (hfeas : ∀ x y, φ x + ψ y ≤ dist x y ^ r)
    (y : G.Point) :
    ψ y / T ^ (r - 1) ≤ graphHopfLax G r (fun x ↦ -φ x / T ^ (r - 1)) T y := by
  have _ : Nonempty G.Point := ⟨y⟩
  exact le_ciInf fun x ↦ by
    rw [← add_div, div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hT _), dist_comm]
    linarith [hfeas x y]

/-- Discrete Hamilton–Jacobi subsolution inequality for `graphHopfLax` (`1 ≤ r`, `s, h > 0`). -/
theorem graphHopfLax_subsolution (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {r s h : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hh : 0 < h) {g : G.Point → ℝ} {M : ℝ}
    (hg : ∀ y, M ≤ g y) (x x' : G.Point) :
    graphHopfLax G r g (s + h) x' - graphHopfLax G r g s x ≤ dist x' x ^ r / h ^ (r - 1) := by
  have _ : Nonempty G.Point := ⟨x⟩
  have hsh : 0 < s + h := add_pos hs hh
  have hrew : ∀ u t : ℝ, 0 ≤ u → 0 < t → t * (u / t) ^ r = u ^ r / t ^ (r - 1) :=
    fun u t hu ht ↦ by
      rw [Real.div_rpow hu ht.le, Real.rpow_sub ht, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos ht r).ne', ht.ne']
  rw [graphHopfLax_def G r g (s + h) x', graphHopfLax_def G r g s x, sub_le_iff_le_add]
  have hle : (⨅ y : G.Point, (g y + dist x' y ^ r / (s + h) ^ (r - 1))) -
      dist x' x ^ r / h ^ (r - 1) ≤ ⨅ y : G.Point, (g y + dist x y ^ r / s ^ (r - 1)) := by
    refine le_ciInf fun y ↦ ?_
    rw [sub_le_iff_le_add]
    have h1 := ciInf_le (graphHopfLax_bddBelow G r hsh hg x') y
    have hconv := (convexOn_rpow hr).2 (div_nonneg (dist_nonneg (x := x) (y := y)) hs.le)
      (div_nonneg (dist_nonneg (x := x') (y := x)) hh.le) (div_nonneg hs.le hsh.le)
      (div_nonneg hh.le hsh.le) (by field_simp [hsh.ne'])
    rw [show (s / (s + h)) • (dist x y / s) + (h / (s + h)) • (dist x' x / h) =
        (dist x y + dist x' x) / (s + h) by
      simp only [smul_eq_mul]; field_simp [hs.ne', hh.ne', hsh.ne']] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hsh.le
    simp only [smul_eq_mul, mul_add] at hmul
    rw [hrew _ _ (add_nonneg dist_nonneg dist_nonneg) hsh, ← mul_assoc, mul_div_cancel₀ _ hsh.ne',
      ← mul_assoc, mul_div_cancel₀ _ hsh.ne', hrew _ _ dist_nonneg hs, hrew _ _ dist_nonneg hh]
      at hmul
    have htri : dist x' y ^ r / (s + h) ^ (r - 1) ≤
        (dist x y + dist x' x) ^ r / (s + h) ^ (r - 1) := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg ((dist_triangle x' x y).trans_eq (add_comm _ _)) (by linarith))
      (Real.rpow_nonneg hsh.le _)
    linarith
  linarith

/-- `graphHopfLax` is antitone in time `s > 0`. -/
theorem graphHopfLax_antitone_time (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {r s h : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hh : 0 ≤ h) {g : G.Point → ℝ} {M : ℝ}
    (hg : ∀ y, M ≤ g y) (x : G.Point) :
    graphHopfLax G r g (s + h) x ≤ graphHopfLax G r g s x := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp
  · have := graphHopfLax_subsolution G hr hs hpos hg x x
    rw [dist_self, Real.zero_rpow (by linarith : r ≠ 0), zero_div] at this
    linarith

private lemma graphHopfLax_pointwise_bound (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (r : ℝ) {s s₀ : ℝ} (hs : 0 < s) (hs₀ : 0 < s₀) {g : G.Point → ℝ} {M : ℝ}
    (hg : ∀ y, M ≤ g y) (x x₀ : G.Point) {δ : ℝ}
    (hC : ∀ y : G.Point, |(g y + dist x y ^ r / s ^ (r - 1)) -
      (g y + dist x₀ y ^ r / s₀ ^ (r - 1))| ≤ δ) :
    |graphHopfLax G r g s x - graphHopfLax G r g s₀ x₀| ≤ δ := by
  have _ : Nonempty G.Point := ⟨x⟩
  rw [graphHopfLax_def G r g s x, graphHopfLax_def G r g s₀ x₀, abs_le]
  have hb1 := graphHopfLax_bddBelow G r hs hg x
  have hb0 := graphHopfLax_bddBelow G r hs₀ hg x₀
  refine ⟨?_, ?_⟩
  · have hle1 : (⨅ z, (g z + dist x₀ z ^ r / s₀ ^ (r - 1))) - δ ≤
        ⨅ y, (g y + dist x y ^ r / s ^ (r - 1)) :=
      le_ciInf fun y ↦ by
        have hy0 := ciInf_le hb0 y
        have hcy := (abs_le.mp (hC y)).1
        linarith
    linarith
  · have hle0 : (⨅ z, (g z + dist x z ^ r / s ^ (r - 1))) - δ ≤
        ⨅ y, (g y + dist x₀ y ^ r / s₀ ^ (r - 1)) :=
      le_ciInf fun y ↦ by
        have hy1 := ciInf_le hb1 y
        have hcy := (abs_le.mp (hC y)).2
        linarith
    linarith

private lemma graphHopfLax_integrand_continuousOn (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] {r : ℝ} (hr : 1 ≤ r) {g : G.Point → ℝ} (hg : Continuous g)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ContinuousOn (fun q : (ℝ × G.Point) × G.Point ↦
      g q.2 + dist q.1.2 q.2 ^ r / q.1.1 ^ (r - 1))
      ((Set.Icc (s₀ / 2) (s₀ + 1) ×ˢ Set.univ) ×ˢ Set.univ) := by
  have h1 : Continuous (fun q : (ℝ × G.Point) × G.Point ↦ dist q.1.2 q.2 ^ r) :=
    (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).rpow_const
      fun _ ↦ Or.inr (by linarith)
  have h2 : ContinuousOn (fun q : (ℝ × G.Point) × G.Point ↦ q.1.1 ^ (r - 1))
      ((Set.Icc (s₀ / 2) (s₀ + 1) ×ˢ Set.univ) ×ˢ Set.univ) :=
    (continuous_fst.comp continuous_fst).continuousOn.rpow_const fun q hq ↦
      Or.inl (by change q.1.1 ≠ 0; linarith [hq.1.1.1, hs₀])
  exact (hg.comp continuous_snd).continuousOn.add
    (h1.continuousOn.div h2 fun q hq ↦
      (Real.rpow_pos_of_pos (by linarith [hq.1.1.1, hs₀]) _).ne')

private lemma graphHopfLax_pointwise_oscillation (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] {r : ℝ} (hr : 1 ≤ r) {g : G.Point → ℝ} (hg : Continuous g)
    [CompactSpace G.Point] (s₀ : ℝ) (hs₀ : 0 < s₀) (x₀ : G.Point) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s > 0, ∀ x : G.Point, dist (s, x) (s₀, x₀) < δ →
      ∀ y : G.Point, |(g y + dist x y ^ r / s ^ (r - 1)) -
        (g y + dist x₀ y ^ r / s₀ ^ (r - 1))| ≤ ε / 2 := by
  have hF := graphHopfLax_integrand_continuousOn G hr hg hs₀
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc.prod isCompact_univ).prod isCompact_univ).uniformContinuousOn_of_continuous hF)
    (ε / 2) (half_pos hε)
  refine ⟨min η (min (s₀ / 2) 1), lt_min hη_pos (lt_min (half_pos hs₀) zero_lt_one),
    fun s hs x hdist y ↦ le_of_lt ?_⟩
  have hds : |s - s₀| < min (s₀ / 2) 1 := (Real.dist_eq s s₀ ▸ le_max_left (dist s s₀)
    (dist x x₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have hs_mem : ((s, x), y) ∈ (Set.Icc (s₀ / 2) (s₀ + 1) ×ˢ Set.univ) ×ˢ Set.univ :=
    ⟨⟨⟨by linarith [(abs_lt.mp hds).1, min_le_left (s₀ / 2) 1],
      by linarith [(abs_lt.mp hds).2, min_le_right (s₀ / 2) 1]⟩, mem_univ _⟩, mem_univ _⟩
  have hs0_mem : ((s₀, x₀), y) ∈ (Set.Icc (s₀ / 2) (s₀ + 1) ×ˢ Set.univ) ×ˢ Set.univ :=
    ⟨⟨⟨by linarith [hs₀], by linarith⟩, mem_univ _⟩, mem_univ _⟩
  have hxy_dist : dist ((s, x), y) ((s₀, x₀), y) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hdist.trans_le (min_le_left _ _)
  simpa [Real.dist_eq] using hη ((s, x), y) hs_mem ((s₀, x₀), y) hs0_mem hxy_dist

/-- Joint continuity of `(s, x) ↦ graphHopfLax G r g s x` on `(0, ∞) × G.Point`. -/
theorem continuousOn_graphHopfLax [Finite BEdge] [IsEmpty Ray] (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] {r : ℝ} (hr : 1 ≤ r) {g : G.Point → ℝ} (hg : Continuous g) :
    ContinuousOn (fun q : ℝ × G.Point ↦ graphHopfLax G r g q.1 q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let _ : Fact G.IsCompactGraph := ⟨G.isCompactGraph_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  let _ : CompactSpace G.Point := G.compactSpace_of_isCompactGraph
  obtain ⟨M, hM⟩ := (isCompact_univ.image hg).bddBelow
  have hg_lb : ∀ y : G.Point, M ≤ g y := fun y ↦ hM ⟨y, mem_univ _, rfl⟩
  rw [Metric.continuousOn_iff]
  rintro ⟨s₀, x₀⟩ ⟨hs₀, -⟩ ε hε
  obtain ⟨δ, hδ, hosc⟩ := graphHopfLax_pointwise_oscillation G hr hg s₀ hs₀ x₀ ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨s, x⟩ ⟨hs, -⟩ hdist
  rw [Real.dist_eq]
  exact (graphHopfLax_pointwise_bound G r hs hs₀ hg_lb x x₀ (hosc s hs x hdist)).trans_lt
    (half_lt_self hε)

/-- Continuity of `graphHopfLax G r g` composed with continuous positive time and space maps. -/
theorem continuous_graphHopfLax_comp [Finite BEdge] [IsEmpty Ray] (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] {r : ℝ} (hr : 1 ≤ r) {g : G.Point → ℝ} (hg : Continuous g)
    {α : Type*} [TopologicalSpace α] {s : α → ℝ} {x : α → G.Point} (hs : Continuous s)
    (hx : Continuous x) (hs_pos : ∀ a, 0 < s a) :
    Continuous (fun a ↦ graphHopfLax G r g (s a) (x a)) := by
  let _ : Fact G.IsCompactGraph := ⟨G.isCompactGraph_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  let _ : CompactSpace G.Point := G.compactSpace_of_isCompactGraph
  obtain ⟨M, hM⟩ := (isCompact_univ.image hg).bddBelow
  have hg_lb : ∀ y : G.Point, M ≤ g y := fun y ↦ hM ⟨y, mem_univ _, rfl⟩
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := graphHopfLax_pointwise_oscillation G hr hg (s a₀) (hs_pos a₀) (x a₀) ε hε
  have hmem : ∀ᶠ a in 𝓝 a₀, dist (s a, x a) (s a₀, x a₀) < δ :=
    (hs.prodMk hx).continuousAt.tendsto (Metric.ball_mem_nhds (s a₀, x a₀) hδ)
  filter_upwards [hmem] with a ha
  rw [Real.dist_eq]
  exact (graphHopfLax_pointwise_bound G r (hs_pos a) (hs_pos a₀) hg_lb (x a) (x a₀)
    (hosc (s a) (hs_pos a) (x a) ha)).trans_lt (half_lt_self hε)

end GraphHopfLax

/-! ### 2. Vertex-Clamping Retraction -/

section VertexClamp
variable {V BEdge : Type*}

/-- Edge coordinate clamping map on `[0, L]` collapsing `ε`-collars at `0` and `L`. -/
noncomputable def clampCoord (L ε x : ℝ) : ℝ :=
  max 0 (min L (L * ((x - ε) / (L - 2 * ε))))

/-- Definitional unfolding of `MetricGraph.clampCoord`. -/
lemma clampCoord_def (L ε x : ℝ) :
    clampCoord L ε x = max 0 (min L (L * ((x - ε) / (L - 2 * ε)))) := rfl

/-- On the lower `ε`-collar `x ≤ ε`, `clampCoord L ε x` vanishes. -/
lemma clampCoord_of_le {L ε x : ℝ} (hL : 0 < L) (hε : 2 * ε < L) (hx : x ≤ ε) :
    clampCoord L ε x = 0 := by
  have h1 : L * ((x - ε) / (L - 2 * ε)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [clampCoord_def, min_eq_right (h1.trans hL.le), max_eq_left h1]

/-- On the upper `ε`-collar `L - ε ≤ x`, `clampCoord L ε x` equals `L`. -/
lemma clampCoord_of_ge {L ε x : ℝ} (hL : 0 < L) (hε : 2 * ε < L) (hx : L - ε ≤ x) :
    clampCoord L ε x = L := by
  have h1 : 1 ≤ (x - ε) / (L - 2 * ε) := (one_le_div (by linarith)).mpr (by linarith)
  rw [clampCoord_def, min_eq_left (by nlinarith : L ≤ L * ((x - ε) / (L - 2 * ε))),
    max_eq_right hL.le]

/-- Uniform Lipschitz bound for `clampCoord L ε` across edges of length `L ≥ ℓ₀ > 2 * ε`. -/
theorem abs_clampCoord_sub_le {L ℓ₀ ε x y : ℝ} (hℓ₀ : 0 < ℓ₀) (hL : ℓ₀ ≤ L) (hε0 : 0 ≤ ε)
    (hε : 2 * ε < ℓ₀) :
    |clampCoord L ε x - clampCoord L ε y| ≤ (ℓ₀ / (ℓ₀ - 2 * ε)) * |x - y| := by
  have hdenL : 0 < L - 2 * ε := by linarith
  have h1 : |clampCoord L ε x - clampCoord L ε y| ≤
      |L * ((x - ε) / (L - 2 * ε)) - L * ((y - ε) / (L - 2 * ε))| := by
    rw [clampCoord_def, clampCoord_def]
    exact (abs_max_sub_max_le_max 0 _ 0 _).trans (by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      exact (abs_min_sub_min_le_max L _ L _).trans (by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]))
  rw [show L * ((x - ε) / (L - 2 * ε)) - L * ((y - ε) / (L - 2 * ε)) =
      (L / (L - 2 * ε)) * (x - y) by ring, abs_mul, abs_of_pos (div_pos (by linarith) hdenL)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ hdenL (by linarith)).mpr (by nlinarith)) (abs_nonneg _))

/-- Displacement bound `|clampCoord L ε x - x| ≤ ε` for all `x ∈ [0, L]`. -/
theorem abs_clampCoord_sub_self_le {L ε x : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε < L)
    (hx : x ∈ Set.Icc 0 L) : |clampCoord L ε x - x| ≤ ε := by
  have hden : 0 < L - 2 * ε := by linarith
  rcases le_total x ε with h1 | h1
  · rw [clampCoord_of_le (by linarith) hε h1, zero_sub, abs_neg, abs_of_nonneg hx.1]; exact h1
  · rcases le_total (L - ε) x with h2 | h2
    · rw [clampCoord_of_ge (by linarith) hε h2, abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith
    · have hmid : L * ((x - ε) / (L - 2 * ε)) ∈ Set.Icc 0 L :=
        ⟨mul_nonneg (by linarith) (div_nonneg (by linarith) hden.le),
          by rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith⟩
      have halg : L * ((x - ε) / (L - 2 * ε)) - x = ε * (2 * x - L) / (L - 2 * ε) := by
        rw [eq_div_iff hden.ne', sub_mul, mul_div_assoc', div_mul_cancel₀ _ hden.ne']; ring
      have habs : |2 * x - L| ≤ L - 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [clampCoord_def, min_eq_right hmid.2, max_eq_right hmid.1, halg, abs_div, abs_mul,
        abs_of_nonneg hε0, abs_of_pos hden, div_le_iff₀ hden]; nlinarith

/-- Vertex-clamping retraction on `G.Point` collapsing `ε`-collars onto vertices. -/
noncomputable def vertexClamp (G : MetricGraph V BEdge Empty) (ε : ℝ) : G.Point → G.Point
  | .vertex v => .vertex v
  | .edge e s => G.edgeMap e (clampCoord (G.edgeLen e) ε s.1)
  | .ray r _ => r.elim

/-- Definitional unfolding of `MetricGraph.vertexClamp`. -/
lemma vertexClamp_def (G : MetricGraph V BEdge Empty) (ε : ℝ) (p : G.Point) :
    vertexClamp G ε p = match p with
      | .vertex v => .vertex v
      | .edge e s => G.edgeMap e (clampCoord (G.edgeLen e) ε s.1)
      | .ray r _ => r.elim := by
  cases p <;> rfl

/-- `vertexClamp G ε` fixes every vertex `.vertex v`. -/
@[simp, grind =] lemma vertexClamp_vertex (G : MetricGraph V BEdge Empty) (ε : ℝ) (v : V) :
    vertexClamp G ε (.vertex v) = .vertex v := rfl

/-- `vertexClamp G ε` commutes with `G.edgeMap e` via `clampCoord (G.edgeLen e) ε`. -/
lemma vertexClamp_edgeMap (G : MetricGraph V BEdge Empty) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ e, 2 * ε < G.edgeLen e) (e : BEdge) (x : ℝ) :
    vertexClamp G ε (G.edgeMap e x) = G.edgeMap e (clampCoord (G.edgeLen e) ε x) := by
  by_cases h0 : x ≤ 0
  · rw [G.edgeMap_of_le_zero e h0, vertexClamp_vertex,
      clampCoord_of_le (G.edgeLen_pos e) (hε e) (h0.trans hε0), G.edgeMap_zero]
  · by_cases hL : G.edgeLen e ≤ x
    · rw [G.edgeMap_of_ge_edgeLen e hL, vertexClamp_vertex,
        clampCoord_of_ge (G.edgeLen_pos e) (hε e) (by linarith), G.edgeMap_edgeLen]
    · rw [G.edgeMap_of_mem_Ioo e ⟨not_le.mp h0, not_le.mp hL⟩]; rfl

/-- Edgewise Lipschitz distance bound for `vertexClamp G ε` along `G.edgeMap e`. -/
theorem dist_vertexClamp_edgeMap_le (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    {ℓ₀ ε : ℝ} (hℓ₀ : 0 < ℓ₀) (hL : ∀ e, ℓ₀ ≤ G.edgeLen e) (hε0 : 0 ≤ ε) (hε : 2 * ε < ℓ₀)
    (e : BEdge) (x y : ℝ) :
    dist (vertexClamp G ε (G.edgeMap e x)) (vertexClamp G ε (G.edgeMap e y)) ≤
      (ℓ₀ / (ℓ₀ - 2 * ε)) * |x - y| := by
  rw [vertexClamp_edgeMap G hε0 (fun e' ↦ lt_of_lt_of_le hε (hL e')) e x,
    vertexClamp_edgeMap G hε0 (fun e' ↦ lt_of_lt_of_le hε (hL e')) e y]
  exact (G.dist_edgeMap_le e _ _).trans
    ((abs_sub_comm _ _).trans_le (abs_clampCoord_sub_le hℓ₀ (hL e) hε0 hε))

/-- Uniform displacement bound `dist (vertexClamp G ε p) p ≤ ε` on `G.Point`. -/
theorem dist_vertexClamp_self_le (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    {ℓ₀ ε : ℝ} (hL : ∀ e, ℓ₀ ≤ G.edgeLen e) (hε0 : 0 ≤ ε) (hε : 2 * ε < ℓ₀) (p : G.Point) :
    dist (vertexClamp G ε p) p ≤ ε := by
  cases p with
  | vertex v => simp [vertexClamp_vertex, hε0]
  | edge e s =>
    have hvc : vertexClamp G ε (.edge e s) = G.edgeMap e (clampCoord (G.edgeLen e) ε s.1) := rfl
    have hsI : (s : ℝ) ∈ Set.Icc 0 (G.edgeLen e) := ⟨s.2.1.le, s.2.2.le⟩
    rw [hvc, ← G.edgeMap_coe_Ioo e s]
    exact (G.dist_edgeMap_le e (clampCoord (G.edgeLen e) ε s.1) s.1).trans
      ((abs_sub_comm _ _).trans_le
        (abs_clampCoord_sub_self_le hε0 (lt_of_lt_of_le hε (hL e)) hsI))
  | ray r _ => exact r.elim

/-- Continuity of the vertex-clamping retraction `vertexClamp G ε`. -/
theorem continuous_vertexClamp (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    {ℓ₀ ε : ℝ} (hℓ₀ : 0 < ℓ₀) (hL : ∀ e, ℓ₀ ≤ G.edgeLen e) (hε0 : 0 ≤ ε) (hε : 2 * ε < ℓ₀) :
    Continuous (vertexClamp G ε) := by
  let lam : ℝ := ℓ₀ / (ℓ₀ - 2 * ε)
  have hlam : 0 < lam := div_pos hℓ₀ (by linarith)
  have hwalk : ∀ {x y : G.Point} (p : G.SegWalk x y),
      dist (vertexClamp G ε x) (vertexClamp G ε y) ≤ lam * p.length := fun p ↦ by
    induction p with
    | nil _ => simp
    | edgeSeg e s t _ _ q ih =>
      rw [MetricGraph.SegWalk.length_edgeSeg, mul_add]
      exact (dist_triangle _ _ _).trans (add_le_add
        (by rw [abs_sub_comm]; exact dist_vertexClamp_edgeMap_le G hℓ₀ hL hε0 hε e s t) ih)
    | raySeg r => exact r.elim
  exact (LipschitzWith.of_dist_le_mul (K := (⟨lam, hlam.le⟩ : NNReal)) fun x y ↦ by
    change dist (vertexClamp G ε x) (vertexClamp G ε y) ≤ lam * dist x y
    rw [← div_le_iff₀' hlam, G.le_dist_iff_segWalk]
    exact fun p ↦ (div_le_iff₀' hlam).mpr (hwalk p)).continuous

end VertexClamp

/-! ### 3. Positive and Negative Witnesses on `segmentGraph 1 zero_lt_one` -/

section Witnesses

/-- Positive Hopf–Lax witness on the unit segment graph `G := segmentGraph 1 zero_lt_one`: for
`r = 2`, `g x = dist x (.vertex false)`, and `s = 1`, the value at `x = .vertex true` equals
`3 / 4` (attained at the midpoint `1 / 2`). -/
theorem segmentGraph_graphHopfLax_witness :
    let G := segmentGraph 1 zero_lt_one
    graphHopfLax G 2 (fun y ↦ dist y (.vertex false)) 1 (.vertex true) = 3 / 4 := by
  intro G
  rw [graphHopfLax_def]
  have h0 : (G.edgeMap () 0 : G.Point) = .vertex false := G.edgeMap_zero ()
  have h1 : (G.edgeMap () 1 : G.Point) = .vertex true := G.edgeMap_edgeLen ()
  refine le_antisymm ?_ (le_ciInf fun y ↦ ?_)
  · have hbdd : BddBelow (range fun y : G.Point ↦
        dist y (.vertex false) + dist (Point.vertex true : G.Point) y ^ (2 : ℝ) /
          (1 : ℝ) ^ (2 - 1 : ℝ)) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩
    refine (ciInf_le hbdd (G.edgeMap () (1 / 2))).trans_eq ?_
    have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hm0 : dist (G.edgeMap () (1 / 2)) (.vertex false) = 1 / 2 := by
      rw [← h0, dist_segmentGraph_edgeMap_eq_abs_sub 1 zero_lt_one hm ⟨le_rfl, zero_le_one⟩]
      norm_num
    have hm1 : dist (Point.vertex true : G.Point) (G.edgeMap () (1 / 2)) = 1 / 2 := by
      rw [← h1, dist_segmentGraph_edgeMap_eq_abs_sub 1 zero_lt_one ⟨zero_le_one, le_rfl⟩ hm]
      norm_num
    rw [hm0, hm1]
    norm_num
  · set t := segmentCoord 1 zero_lt_one y
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := segmentCoord_mem_Icc 1 zero_lt_one y
    have hy : y = G.edgeMap () t := (segmentGraph_edgeMap_segmentCoord 1 zero_lt_one y).symm
    have hd0 : dist y (.vertex false) = t := by
      rw [hy, ← h0, dist_segmentGraph_edgeMap_eq_abs_sub 1 zero_lt_one ht ⟨le_rfl, zero_le_one⟩,
        zero_sub, abs_neg, abs_of_nonneg ht.1]
    have hd1 : dist (Point.vertex true : G.Point) y = 1 - t := by
      rw [hy, ← h1, dist_segmentGraph_edgeMap_eq_abs_sub 1 zero_lt_one ⟨zero_le_one, le_rfl⟩ ht,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hd0, hd1, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [sq_nonneg (t - 1 / 2)]

/-- Positive vertex-clamping witness on `G := segmentGraph 1 zero_lt_one`: for any `0 ≤ ε < 1 / 2`,
`vertexClamp G ε` fixes both vertices, collapses the interior `ε`-collars to the corresponding
endpoints, satisfies the global displacement bound `dist (vertexClamp G ε p) p ≤ ε`, and is
continuous. -/
theorem segmentGraph_vertexClamp_witness {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε < 1) :
    let G := segmentGraph 1 zero_lt_one
    vertexClamp G ε (.vertex false) = .vertex false ∧
    vertexClamp G ε (.vertex true) = .vertex true ∧
    (∀ t ≤ ε, vertexClamp G ε (G.edgeMap () t) = .vertex false) ∧
    (∀ t ≥ 1 - ε, vertexClamp G ε (G.edgeMap () t) = .vertex true) ∧
    (∀ p : G.Point, dist (vertexClamp G ε p) p ≤ ε) ∧
    Continuous (vertexClamp G ε) := by
  intro G
  have hL : ∀ e : PUnit.{1}, (1 : ℝ) ≤ G.edgeLen e := fun _ ↦ le_rfl
  refine ⟨vertexClamp_vertex G ε false, vertexClamp_vertex G ε true, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun p ↦ dist_vertexClamp_self_le G hL hε0 hε p,
    continuous_vertexClamp G zero_lt_one hL hε0 hε⟩
  · rw [vertexClamp_edgeMap G hε0 (fun _ ↦ by simpa [G] using hε) () t,
      clampCoord_of_le (G.edgeLen_pos ()) (by simpa [G] using hε) ht]
    simp [G]
  · rw [vertexClamp_edgeMap G hε0 (fun _ ↦ by simpa [G] using hε) () t,
      clampCoord_of_ge (G.edgeLen_pos ()) (by simpa [G] using hε) (by simpa [G] using ht)]
    exact G.edgeMap_edgeLen ()

/-- Negative sharpness witness: when the exponent is `r = 0`, the upper bound
`graphHopfLax G 0 g 1 x ≤ g x` fails on `G := segmentGraph 1 zero_lt_one` for `g = 0` at
`x = .vertex true` (since `0 ^ 0 = 1` makes the Hopf–Lax infimum equal `1 > 0`). -/
theorem segmentGraph_hopfLax_zero_exp_not_le_self :
    let G := segmentGraph 1 zero_lt_one
    ¬ (graphHopfLax G 0 (fun _ ↦ 0) 1 (.vertex true) ≤ (0 : ℝ)) := by
  intro G
  rw [graphHopfLax_def]
  have hconst : (fun y : G.Point ↦ (0 : ℝ) + dist (Point.vertex true : G.Point) y ^ (0 : ℝ) /
      (1 : ℝ) ^ ((0 : ℝ) - 1)) = fun _ ↦ (1 : ℝ) := by
    ext y; simp
  rw [hconst, ciInf_const]
  norm_num

/-- Negative sharpness witness: at `s = 0` (`r = 2`, `g y = dist y (.vertex false)`), time
antitonicity `graphHopfLax G 2 g (0 + 1) (.vertex true) ≤ graphHopfLax G 2 g 0 (.vertex true)`
fails on `G := segmentGraph 1 zero_lt_one` (`3 / 4 > 0`). -/
theorem segmentGraph_hopfLax_zero_time_not_antitone :
    let G := segmentGraph 1 zero_lt_one
    let g : G.Point → ℝ := fun y ↦ dist y (.vertex false)
    ¬ (graphHopfLax G 2 g (0 + 1) (.vertex true) ≤ graphHopfLax G 2 g 0 (.vertex true)) := by
  intro G g
  have h1 : graphHopfLax G 2 g (0 + 1) (.vertex true) = 3 / 4 := by
    simpa [zero_add] using segmentGraph_graphHopfLax_witness
  have h0 : graphHopfLax G 2 g 0 (.vertex true) = 0 := by
    rw [graphHopfLax_def]
    have hsimp : (fun y : G.Point ↦ g y + dist (Point.vertex true : G.Point) y ^ (2 : ℝ) /
        (0 : ℝ) ^ ((2 : ℝ) - 1)) = g := by
      ext y
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_zero, add_zero]
    rw [hsimp]
    refine le_antisymm ?_ (le_ciInf fun y ↦ dist_nonneg (x := y) (y := .vertex false))
    exact (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg (x := y) (y := .vertex false)⟩
      (.vertex false)).trans_eq (dist_self _)
  rw [h1, h0]
  norm_num

/-- Negative sharpness witness: at the critical collar width `ε = 1 / 2` (`2 * ε = 1`),
`vertexClamp (segmentGraph 1 zero_lt_one) (1 / 2)` maps every interior point to `.vertex false`
while fixing `.vertex true`, hence fails to be continuous. -/
theorem segmentGraph_vertexClamp_not_continuous :
    let G := segmentGraph 1 zero_lt_one
    ¬ Continuous (vertexClamp G (1 / 2)) := by
  intro G hcont
  have hlim : Filter.Tendsto (fun n : ℕ ↦ G.edgeMap () (1 - 1 / ((n : ℝ) + 2)))
      Filter.atTop (𝓝 (.vertex true)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have h2 : G.edgeMap () 1 = .vertex true := G.edgeMap_edgeLen ()
    exact h2 ▸ (G.continuous_edgeMap ()).continuousAt.tendsto.comp h1
  have hcomp : Filter.Tendsto
      (fun n : ℕ ↦ vertexClamp G (1 / 2) (G.edgeMap () (1 - 1 / ((n : ℝ) + 2))))
      Filter.atTop (𝓝 (vertexClamp G (1 / 2) (.vertex true))) :=
    hcont.continuousAt.tendsto.comp hlim
  have hev : ∀ n : ℕ, vertexClamp G (1 / 2) (G.edgeMap () (1 - 1 / ((n : ℝ) + 2))) =
    .vertex false :=
    fun n ↦ by
      have hn : 1 - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
        have h0 : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos
        exact ⟨by linarith, by linarith⟩
      rw [G.edgeMap_of_mem_Ioo () hn, vertexClamp_def]
      simp [G, clampCoord_def, G.edgeMap_zero]
  simp only [hev, vertexClamp_vertex] at hcomp
  have hfalse : (Point.vertex false : G.Point) = .vertex true :=
    tendsto_nhds_unique tendsto_const_nhds hcomp
  cases hfalse

end Witnesses

end MetricGraph
