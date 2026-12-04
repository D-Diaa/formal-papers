module

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import PaperLib.Topology.MetricSpace.QuasiIsometry

/-!
# Approximate Isometries and Quantitative Gromov–Hausdorff Bounds

This module bridges $(1, \varepsilon)$-quasi-isometries (`Metric.IsQuasiIsometry 1 ε`) and rough
isometric embeddings (`Metric.IsRoughIsometricEmbedding`) from
`PaperLib.Topology.MetricSpace.QuasiIsometry` with metric correspondences and the
Gromov–Hausdorff distance from `PaperLib.Geometry.Metric.GromovHausdorff.Correspondence`.

## Main declarations

- `GromovHausdorff.isQuasiIsometry_one_iff`: characterization of $\varepsilon$-isometries
  `Metric.IsQuasiIsometry 1 ε f` via pairwise distortion $\le \varepsilon$ and
  $\varepsilon$-quasi-density.
- `GromovHausdorff.approxGraph`, `GromovHausdorff.isMetricCorrespondence_approxGraph`,
  `GromovHausdorff.abs_dist_sub_le_of_mem_approxGraph`,
  `GromovHausdorff.correspondenceEDistortion_approxGraph_le`,
  `GromovHausdorff.correspondenceDistortion_approxGraph_le`: the $\eta$-thickened graph of a map
  $f : X \to Y$, its correspondence property, and its distortion bound $\delta + 2\eta$.
- `GromovHausdorff.isRoughIsometricEmbedding_of_lipschitzWith_one`,
  `GromovHausdorff.exists_isQuasiIsometry_of_isMetricCorrespondence`,
  `GromovHausdorff.abs_diam_sub_le_of_isQuasiIsometry`: general pseudometric bridges from
  $1$-Lipschitz maps with additive lower bounds, metric correspondences to $\varepsilon$-isometries,
  and diameter stability under $\varepsilon$-isometries.
- `GromovHausdorff.ghDist_le_half_add_of_isRoughIsometricEmbedding`,
  `GromovHausdorff.ghDist_le_three_halves_mul_of_isQuasiIsometry`,
  `GromovHausdorff.ghDist_le_two_mul_of_isQuasiIsometry`,
  `GromovHausdorff.ghDist_le_half_of_surjective_isRoughIsometricEmbedding`,
  `GromovHausdorff.ghDist_le_of_lipschitzWith_one_and_lower_bound`,
  `GromovHausdorff.ghDist_le_half_of_surjective_lipschitzWith_one`: quantitative upper bounds on
  `GromovHausdorff.ghDist` for nonempty compact metric spaces.
- `GromovHausdorff.exists_isQuasiIsometry_of_ghDist_lt`,
  `GromovHausdorff.tendsto_ghDist_zero_of_isQuasiIsometry`,
  `GromovHausdorff.tendsto_ghDist_zero_iff_exists_isQuasiIsometry`: converse extraction of
  $(2r)$-isometries from `ghDist X Y < r` and characterization of Gromov–Hausdorff convergence.
- `GromovHausdorff.isQuasiIsometry_Icc_inclusion`,
  `GromovHausdorff.ghDist_Icc_le_three_halves_mul`, `GromovHausdorff.ghDist_Icc_le_half`,
  `GromovHausdorff.not_exists_isQuasiIsometry_Icc_one_three`: nontrivial positive and negative
  witnesses on compact real intervals.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace GromovHausdorff

/-! ### Approximate Graphs, Rough Isometries, and Diameter Stability -/

section ApproxGraph

variable {X Y : Type*}

/-- Characterization of $\varepsilon$-isometries `Metric.IsQuasiIsometry 1 ε f` on pseudometric
spaces as maps with $0 \le \varepsilon$, pairwise distance distortion at most $\varepsilon$, and
$\varepsilon$-dense range. -/
theorem isQuasiIsometry_one_iff [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ} {f : X → Y} :
    Metric.IsQuasiIsometry 1 ε f ↔
      0 ≤ ε ∧ (∀ x x' : X, |dist (f x) (f x') - dist x x'| ≤ ε) ∧
        (∀ y : Y, ∃ x : X, dist (f x) y ≤ ε) := by
  rw [Metric.isQuasiIsometry_iff, ← Metric.isRoughIsometricEmbedding_iff,
    Metric.isRoughIsometricEmbedding_iff_abs, and_assoc]

/-- The $\eta$-thickened graph of a map $f : X \to Y$ into a pseudometric space, consisting of all
pairs $(x, y) \in X \times Y$ with $\mathrm{dist}(f(x), y) \le \eta$. -/
def approxGraph [PseudoMetricSpace Y] (η : ℝ) (f : X → Y) : Set (X × Y) :=
  {p | dist (f p.1) p.2 ≤ η}

/-- Definitional formula for `GromovHausdorff.approxGraph`. -/
lemma approxGraph_def [PseudoMetricSpace Y] (η : ℝ) (f : X → Y) :
    approxGraph η f = {p : X × Y | dist (f p.1) p.2 ≤ η} :=
  rfl

/-- Membership characterization for `GromovHausdorff.approxGraph`. -/
@[simp, grind =]
lemma mem_approxGraph_iff [PseudoMetricSpace Y] {η : ℝ} {f : X → Y} {p : X × Y} :
    p ∈ approxGraph η f ↔ dist (f p.1) p.2 ≤ η :=
  Iff.rfl

/-- Monotonicity of `GromovHausdorff.approxGraph` in the thickness parameter $\eta$. -/
lemma approxGraph_mono [PseudoMetricSpace Y] {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (f : X → Y) :
    approxGraph η₁ f ⊆ approxGraph η₂ f :=
  fun _ hp ↦ (mem_approxGraph_iff.1 hp).trans hη

/-- If $0 \le \eta$ and the range of $f : X \to Y$ is $\eta$-dense in $Y$, then the $\eta$-thickened
graph `GromovHausdorff.approxGraph η f` is a metric correspondence between $X$ and $Y$. -/
theorem isMetricCorrespondence_approxGraph [PseudoMetricSpace Y] {η : ℝ} {f : X → Y} (hη : 0 ≤ η)
    (hdense : ∀ y : Y, ∃ x : X, dist (f x) y ≤ η) :
    IsMetricCorrespondence (approxGraph η f) := by
  refine isMetricCorrespondence_iff.2 ⟨fun x ↦ ⟨f x, ?_⟩, fun y ↦ ?_⟩
  · rw [mem_approxGraph_iff, dist_self]
    exact hη
  · obtain ⟨x, hx⟩ := hdense y
    exact ⟨x, mem_approxGraph_iff.2 hx⟩

/-- Pointwise distortion bound on the $\eta$-thickened graph of a $\delta$-rough isometric
embedding $f : X \to Y$: any two pairs $p, q \in \mathrm{approxGraph}(\eta, f)$ satisfy
$|\mathrm{dist}(p_1, q_1) - \mathrm{dist}(p_2, q_2)| \le \delta + 2\eta$. -/
theorem abs_dist_sub_le_of_mem_approxGraph [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ η : ℝ}
    {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding δ f) {p q : X × Y}
    (hp : p ∈ approxGraph η f) (hq : q ∈ approxGraph η f) :
    |dist p.1 q.1 - dist p.2 q.2| ≤ δ + 2 * η := by
  have hdist := abs_sub_le_iff.1 ((Metric.isRoughIsometricEmbedding_iff_abs.1 hf).2 p.1 q.1)
  have hp' : dist (f p.1) p.2 ≤ η := mem_approxGraph_iff.1 hp
  have hq' : dist (f q.1) q.2 ≤ η := mem_approxGraph_iff.1 hq
  have htri1 := dist_triangle4 (f p.1) p.2 q.2 (f q.1)
  have htri2 := dist_triangle4 p.2 (f p.1) (f q.1) q.2
  rw [dist_comm q.2 (f q.1)] at htri1
  rw [dist_comm p.2 (f p.1)] at htri2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Extended distortion bound for the $\eta$-thickened graph of a $\delta$-rough isometric
embedding: $\mathrm{dis}(\mathrm{approxGraph}(\eta, f)) \le \mathrm{ofReal}(\delta + 2\eta)$. -/
theorem correspondenceEDistortion_approxGraph_le [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {δ η : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding δ f) :
    correspondenceEDistortion (approxGraph η f) ≤ ENNReal.ofReal (δ + 2 * η) := by
  rw [correspondenceEDistortion_def]
  refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_dist_sub_le_of_mem_approxGraph hf hp hq)

/-- Real distortion bound for the $\eta$-thickened graph of a $\delta$-rough isometric embedding
with $0 \le \eta$: $\mathrm{dis}(\mathrm{approxGraph}(\eta, f)) \le \delta + 2\eta$. -/
theorem correspondenceDistortion_approxGraph_le [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {δ η : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding δ f) (hη : 0 ≤ η) :
    correspondenceDistortion (approxGraph η f) ≤ δ + 2 * η := by
  have hnonneg : 0 ≤ δ + 2 * η := by linarith [hf.nonneg]
  rw [correspondenceDistortion_def]
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (correspondenceEDistortion_approxGraph_le (η := η) hf)

/-- A $1$-Lipschitz map $f : X \to Y$ satisfying $\mathrm{dist}(x, x') \le \mathrm{dist}(f(x),
f(x')) + \delta$ with $0 \le \delta$ is a $\delta$-rough isometric embedding. -/
theorem isRoughIsometricEmbedding_of_lipschitzWith_one [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {δ : ℝ} {f : X → Y} (hlip : LipschitzWith 1 f) (hδ : 0 ≤ δ)
    (hlo : ∀ x x' : X, dist x x' ≤ dist (f x) (f x') + δ) :
    Metric.IsRoughIsometricEmbedding δ f := by
  refine Metric.isRoughIsometricEmbedding_iff_abs.2 ⟨hδ, fun x x' ↦ ?_⟩
  have hhi : dist (f x) (f x') ≤ dist x x' := by
    simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul x x'
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith [hlo x x']⟩

/-- Extracting an $\varepsilon$-isometry from any metric correspondence whose pairwise distortion is
at most $\varepsilon \ge 0$. -/
theorem exists_isQuasiIsometry_of_isMetricCorrespondence [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} (hR : IsMetricCorrespondence R) {ε : ℝ} (hε : 0 ≤ ε)
    (hdis : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ ε) :
    ∃ f : X → Y, Metric.IsQuasiIsometry 1 ε f := by
  classical
  have hR' := isMetricCorrespondence_iff.1 hR
  let f : X → Y := fun x ↦ Classical.choose (hR'.1 x)
  have hf_mem : ∀ x : X, (x, f x) ∈ R := fun x ↦ Classical.choose_spec (hR'.1 x)
  refine ⟨f, isQuasiIsometry_one_iff.2 ⟨hε, fun x x' ↦ ?_, fun y ↦ ?_⟩⟩
  · rw [abs_sub_comm]
    exact hdis (x, f x) (hf_mem x) (x', f x') (hf_mem x')
  · obtain ⟨x, hxy⟩ := hR'.2 y
    refine ⟨x, ?_⟩
    have h := hdis (x, f x) (hf_mem x) (x, y) hxy
    simpa only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using h

/-- Diameter stability under $\varepsilon$-isometries on bounded pseudometric spaces: if
$f : X \to Y$ is a $(1, \varepsilon)$-quasi-isometry and $X$ is bounded, then
$|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le 3\varepsilon$. -/
theorem abs_diam_sub_le_of_isQuasiIsometry [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [BoundedSpace X] {ε : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometry 1 ε f) :
    |diam (univ : Set X) - diam (univ : Set Y)| ≤ 3 * ε := by
  have : BoundedSpace Y := hf.boundedSpace_iff.1 inferInstance
  have hX : Bornology.IsBounded (univ : Set X) := Bornology.isBounded_univ.2 inferInstance
  have hY : Bornology.IsBounded (univ : Set Y) := Bornology.isBounded_univ.2 inferInstance
  obtain ⟨hε, hdist, hdense⟩ := isQuasiIsometry_one_iff.1 hf
  have hXY : diam (univ : Set X) ≤ diam (univ : Set Y) + 3 * ε := by
    refine diam_le_of_forall_dist_le (by linarith [diam_nonneg (s := (univ : Set Y))])
      fun x _ x' _ ↦ ?_
    have hd := (abs_sub_le_iff.1 (hdist x x')).2
    have hfy := dist_le_diam_of_mem hY (mem_univ (f x)) (mem_univ (f x'))
    linarith
  have hYX : diam (univ : Set Y) ≤ diam (univ : Set X) + 3 * ε := by
    refine diam_le_of_forall_dist_le (by linarith [diam_nonneg (s := (univ : Set X))])
      fun y _ y' _ ↦ ?_
    obtain ⟨x, hx⟩ := hdense y
    obtain ⟨x', hx'⟩ := hdense y'
    have hd := (abs_sub_le_iff.1 (hdist x x')).1
    have hfx := dist_le_diam_of_mem hX (mem_univ x) (mem_univ x')
    have htri := dist_triangle4 y (f x) (f x') y'
    rw [dist_comm y (f x)] at htri
    linarith
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end ApproxGraph

/-! ### Quantitative Gromov–Hausdorff Bounds and Convergence -/

section QuantitativeGH

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Quantitative upper bound on the Gromov–Hausdorff distance from a $\delta$-rough isometric
embedding with $\eta$-dense range: $d_{\mathrm{GH}}(X, Y) \le \delta / 2 + \eta$. -/
theorem ghDist_le_half_add_of_isRoughIsometricEmbedding {δ η : ℝ} {f : X → Y}
    (hf : Metric.IsRoughIsometricEmbedding δ f) (hdense : ∀ y : Y, ∃ x : X, dist (f x) y ≤ η) :
    ghDist X Y ≤ δ / 2 + η := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨x₀, hx₀⟩ := hdense y₀
  have hη : 0 ≤ η := dist_nonneg.trans hx₀
  refine ghDist_le_of_isMetricCorrespondence (isMetricCorrespondence_approxGraph hη hdense)
    fun p hp q hq ↦ ?_
  linarith [abs_dist_sub_le_of_mem_approxGraph hf hp hq]

/-- Quantitative Gromov–Hausdorff bound from an $\varepsilon$-isometry: if
`Metric.IsQuasiIsometry 1 ε f`, then $d_{\mathrm{GH}}(X, Y) \le \frac{3}{2} \varepsilon$. -/
theorem ghDist_le_three_halves_mul_of_isQuasiIsometry {ε : ℝ} {f : X → Y}
    (hf : Metric.IsQuasiIsometry 1 ε f) :
    ghDist X Y ≤ (3 / 2) * ε := by
  have h := ghDist_le_half_add_of_isRoughIsometricEmbedding
    (Metric.isRoughIsometricEmbedding_iff.2 hf.isQuasiIsometricEmbedding) hf.exists_dist_le
  linarith

/-- Coarse quantitative Gromov–Hausdorff bound from an $\varepsilon$-isometry: if
`Metric.IsQuasiIsometry 1 ε f`, then $d_{\mathrm{GH}}(X, Y) \le 2\varepsilon$. -/
theorem ghDist_le_two_mul_of_isQuasiIsometry {ε : ℝ} {f : X → Y}
    (hf : Metric.IsQuasiIsometry 1 ε f) :
    ghDist X Y ≤ 2 * ε := by
  linarith [ghDist_le_three_halves_mul_of_isQuasiIsometry hf, hf.isQuasiIsometricEmbedding.nonneg]

/-- Quantitative Gromov–Hausdorff bound from a surjective $\delta$-rough isometric embedding:
$d_{\mathrm{GH}}(X, Y) \le \delta / 2$. -/
theorem ghDist_le_half_of_surjective_isRoughIsometricEmbedding {δ : ℝ} {f : X → Y}
    (hsurj : Function.Surjective f) (hf : Metric.IsRoughIsometricEmbedding δ f) :
    ghDist X Y ≤ δ / 2 := by
  have hdense : ∀ y : Y, ∃ x : X, dist (f x) y ≤ 0 := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, by simp⟩
  simpa only [add_zero] using ghDist_le_half_add_of_isRoughIsometricEmbedding hf hdense

/-- Quantitative Gromov–Hausdorff bound from a $1$-Lipschitz map with additive lower distance bound
$\delta$ and $\eta$-dense range: $d_{\mathrm{GH}}(X, Y) \le \delta / 2 + \eta$. -/
theorem ghDist_le_of_lipschitzWith_one_and_lower_bound {δ η : ℝ} {f : X → Y}
    (hlip : LipschitzWith 1 f) (hlo : ∀ x x' : X, dist x x' ≤ dist (f x) (f x') + δ)
    (hdense : ∀ y : Y, ∃ x : X, dist (f x) y ≤ η) :
    ghDist X Y ≤ δ / 2 + η := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hδ : 0 ≤ δ := by simpa only [dist_self, zero_add] using hlo x₀ x₀
  exact ghDist_le_half_add_of_isRoughIsometricEmbedding
    (isRoughIsometricEmbedding_of_lipschitzWith_one hlip hδ hlo) hdense

/-- Quantitative Gromov–Hausdorff bound from a surjective $1$-Lipschitz map with additive lower
distance bound $\delta$: $d_{\mathrm{GH}}(X, Y) \le \delta / 2$. -/
theorem ghDist_le_half_of_surjective_lipschitzWith_one {δ : ℝ} {f : X → Y}
    (hsurj : Function.Surjective f) (hlip : LipschitzWith 1 f)
    (hlo : ∀ x x' : X, dist x x' ≤ dist (f x) (f x') + δ) :
    ghDist X Y ≤ δ / 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hδ : 0 ≤ δ := by simpa only [dist_self, zero_add] using hlo x₀ x₀
  exact ghDist_le_half_of_surjective_isRoughIsometricEmbedding hsurj
    (isRoughIsometricEmbedding_of_lipschitzWith_one hlip hδ hlo)

/-- Converse extraction of an approximate isometry: if $d_{\mathrm{GH}}(X, Y) < r$, then there
exists a $(2r)$-isometry $f : X \to Y$. -/
theorem exists_isQuasiIsometry_of_ghDist_lt {r : ℝ} (hr : ghDist X Y < r) :
    ∃ f : X → Y, Metric.IsQuasiIsometry 1 (2 * r) f := by
  have hgh_nn : 0 ≤ ghDist X Y := hausdorffDist_optimal (X := X) (Y := Y) ▸ hausdorffDist_nonneg
  have hr_pos : 0 < r := hgh_nn.trans_lt hr
  set S := correspondenceDistortion '' {R : Set (X × Y) | IsMetricCorrespondence R}
  have hS_ne : S.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hsInf_lt : sInf S < 2 * r := by
    have hgh := ghDist_eq_half_sInf_correspondenceDistortion (X := X) (Y := Y)
    linarith
  obtain ⟨_, ⟨R, hR, rfl⟩, hRlt⟩ := exists_lt_of_csInf_lt hS_ne hsInf_lt
  exact exists_isQuasiIsometry_of_isMetricCorrespondence hR (by positivity) fun p hp q hq ↦
    (abs_dist_sub_le_correspondenceDistortion (correspondenceEDistortion_ne_top R) hp hq).trans
      hRlt.le

end QuantitativeGH

section Convergence

/-- Quantitative Gromov–Hausdorff convergence criterion: if $\varepsilon_i \to 0$ along a filter $l$
and eventually there exist $\varepsilon_i$-isometries $X_i \to Y$, then
$d_{\mathrm{GH}}(X_i, Y) \to 0$ along $l$. -/
theorem tendsto_ghDist_zero_of_isQuasiIsometry {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0))
    (hf : ∀ᶠ i in l, ∃ f : X i → Y, Metric.IsQuasiIsometry 1 (ε i) f) :
    Tendsto (fun i ↦ ghDist (X i) Y) l (𝓝 0) := by
  refine squeeze_zero'
    (Eventually.of_forall fun i ↦ hausdorffDist_optimal (X := X i) (Y := Y) ▸ hausdorffDist_nonneg)
    (hf.mono fun i ⟨f, hfi⟩ ↦ ghDist_le_three_halves_mul_of_isQuasiIsometry hfi) ?_
  simpa only [mul_zero] using hε.const_mul (3 / 2 : ℝ)

/-- Characterization of Gromov–Hausdorff convergence $d_{\mathrm{GH}}(X_i, Y) \to 0$ along a filter
$l$ by eventual existence of $\varepsilon$-isometries $X_i \to Y$ for every $\varepsilon > 0$. -/
theorem tendsto_ghDist_zero_iff_exists_isQuasiIsometry {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    Tendsto (fun i ↦ ghDist (X i) Y) l (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ i in l, ∃ f : X i → Y, Metric.IsQuasiIsometry 1 ε f := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (gt_mem_nhds (half_pos hε))] with i hi
    simpa only [mul_div_cancel₀ ε two_ne_zero] using exists_isQuasiIsometry_of_ghDist_lt hi
  · intro h
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [h (r / 2) (half_pos hr)] with i ⟨f, hfi⟩
    have hnn : 0 ≤ ghDist (X i) Y :=
      hausdorffDist_optimal (X := X i) (Y := Y) ▸ hausdorffDist_nonneg
    have hle := ghDist_le_three_halves_mul_of_isQuasiIsometry hfi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith

end Convergence

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma diam_univ_Icc_zero {b : ℝ} (hb : 0 ≤ b) :
    diam (univ : Set (Icc (0 : ℝ) b)) = b := by
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le hb fun x _ y _ ↦ ?_
    change |(x : ℝ) - y| ≤ b
    exact abs_le.2 ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  · let p₀ : Icc (0 : ℝ) b := ⟨0, le_rfl, hb⟩
    let p₁ : Icc (0 : ℝ) b := ⟨b, hb, le_rfl⟩
    have hle := dist_le_diam_of_mem (isCompact_univ (X := Icc (0 : ℝ) b)).isBounded
      (mem_univ p₀) (mem_univ p₁)
    have hd : dist p₀ p₁ = b := by
      change |(0 : ℝ) - b| = b
      rw [zero_sub, abs_neg, abs_of_nonneg hb]
    rwa [hd] at hle

/-- Positive nontrivial witness: for every $\varepsilon \ge 0$, the canonical inclusion
$[0, 1] \hookrightarrow [0, 1 + \varepsilon]$ is an $\varepsilon$-isometry. -/
theorem isQuasiIsometry_Icc_inclusion {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.IsQuasiIsometry 1 ε
      (fun x : Icc (0 : ℝ) 1 ↦ (⟨x.1, x.2.1, by linarith [x.2.2]⟩ : Icc (0 : ℝ) (1 + ε))) := by
  refine isQuasiIsometry_one_iff.2 ⟨hε, fun x x' ↦ ?_, fun y ↦ ?_⟩
  · have hd : dist (⟨x.1, x.2.1, by linarith [x.2.2]⟩ : Icc (0 : ℝ) (1 + ε))
        ⟨x'.1, x'.2.1, by linarith [x'.2.2]⟩ = dist x x' := rfl
    rw [hd, sub_self, abs_zero]
    exact hε
  · by_cases hy : (y : ℝ) ≤ 1
    · refine ⟨⟨y.1, y.2.1, hy⟩, ?_⟩
      have hd : dist (⟨y.1, y.2.1, by linarith [hy]⟩ : Icc (0 : ℝ) (1 + ε)) y = 0 := by
        change |(y : ℝ) - y| = 0
        rw [sub_self, abs_zero]
      rw [hd]
      exact hε
    · push Not at hy
      refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
      change |(1 : ℝ) - y| ≤ ε
      rw [abs_of_nonpos (by linarith), neg_sub]
      linarith [y.2.2]

/-- Positive nontrivial witness: applying
`GromovHausdorff.ghDist_le_three_halves_mul_of_isQuasiIsometry` to the inclusion
$[0, 1] \hookrightarrow [0, 1 + \varepsilon]$ yields
$d_{\mathrm{GH}}([0, 1], [0, 1 + \varepsilon]) \le \frac{3}{2} \varepsilon$. -/
theorem ghDist_Icc_le_three_halves_mul {ε : ℝ} (hε : 0 ≤ ε) [Nonempty (Icc (0 : ℝ) (1 + ε))] :
    ghDist (Icc (0 : ℝ) 1) (Icc (0 : ℝ) (1 + ε)) ≤ (3 / 2) * ε :=
  ghDist_le_three_halves_mul_of_isQuasiIsometry (isQuasiIsometry_Icc_inclusion hε)

/-- Sharp positive witness on compact intervals: the surjective linear rescaling
$x \mapsto (1 + \varepsilon) x$ from $[0, 1]$ onto $[0, 1 + \varepsilon]$ yields
$d_{\mathrm{GH}}([0, 1], [0, 1 + \varepsilon]) \le \varepsilon / 2$. -/
theorem ghDist_Icc_le_half {ε : ℝ} (hε : 0 ≤ ε) [Nonempty (Icc (0 : ℝ) (1 + ε))] :
    ghDist (Icc (0 : ℝ) 1) (Icc (0 : ℝ) (1 + ε)) ≤ ε / 2 := by
  let g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) (1 + ε) :=
    fun x ↦ ⟨(1 + ε) * x.1, mul_nonneg (by linarith) x.2.1,
      by nlinarith [x.2.2]⟩
  have hsurj : Function.Surjective g := fun y ↦ by
    have hpos : 0 < 1 + ε := by linarith
    refine ⟨⟨y.1 / (1 + ε), div_nonneg y.2.1 hpos.le,
      (div_le_one hpos).2 y.2.2⟩, Subtype.ext ?_⟩
    exact mul_div_cancel₀ y.1 hpos.ne'
  have hrough : Metric.IsRoughIsometricEmbedding ε g := by
    refine Metric.isRoughIsometricEmbedding_iff_abs.2 ⟨hε, fun x x' ↦ ?_⟩
    have hd : dist (g x) (g x') = (1 + ε) * dist x x' := by
      change |(1 + ε) * (x : ℝ) - (1 + ε) * x'| = (1 + ε) * |(x : ℝ) - x'|
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    have hx_le : dist x x' ≤ 1 := by
      change |(x : ℝ) - x'| ≤ 1
      exact abs_le.2 ⟨by linarith [x.2.1, x'.2.2], by linarith [x.2.2, x'.2.1]⟩
    rw [hd]
    have hsub : (1 + ε) * dist x x' - dist x x' = ε * dist x x' := by ring
    rw [hsub, abs_of_nonneg (mul_nonneg hε dist_nonneg)]
    nlinarith
  exact ghDist_le_half_of_surjective_isRoughIsometricEmbedding hsurj hrough

/-- Negative sharpness witness: no map $[0, 1] \to [0, 3]$ is a $(1/2)$-isometry, since
$|\mathrm{diam}([0, 1]) - \mathrm{diam}([0, 3])| = 2 > 3/2$. -/
theorem not_exists_isQuasiIsometry_Icc_one_three :
    ¬ ∃ f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 3, Metric.IsQuasiIsometry 1 (1 / 2) f := by
  rintro ⟨f, hf⟩
  have h := abs_diam_sub_le_of_isQuasiIsometry hf
  rw [diam_univ_Icc_zero zero_le_one, diam_univ_Icc_zero (by norm_num : (0 : ℝ) ≤ 3)] at h
  norm_num at h

end Witnesses

end GromovHausdorff

end
