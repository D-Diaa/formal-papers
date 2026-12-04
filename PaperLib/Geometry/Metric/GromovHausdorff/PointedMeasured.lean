module

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Topology.MetricSpace.Length

/-!
# Pointed Measured Gromov–Hausdorff Convergence

This module develops $\varepsilon$-pointed Gromov–Hausdorff approximations, the pointed
Gromov–Hausdorff distance `PaperLib.GromovHausdorff.pghDist`, quantitative comparison bounds, and
pointed measured Gromov–Hausdorff convergence (`PaperLib.GromovHausdorff.TendstoPointedMGH`),
all proved under standard Lean axioms.

## Main declarations

- `PaperLib.GromovHausdorff.IsEpsPointedGHApprox`, `PaperLib.GromovHausdorff.pghDist`,
  `PaperLib.GromovHausdorff.tendsto_pghDist_zero_iff_tendstoPointedGH`: $\varepsilon$-pointed GH
  approximations, pointed GH distance, and equivalence with `GromovHausdorff.TendstoPointedGH`.
- `PaperLib.GromovHausdorff.pghDist_le_of_surjective_dist_bound`,
  `PaperLib.GromovHausdorff.pghDist_le_of_dense_subset`,
  `PaperLib.GromovHausdorff.pghDist_le_of_biLipschitz_on_ball`,
  `PaperLib.GromovHausdorff.pghDist_subset_ball_euclidean_le`: quantitative bounds on `pghDist`.
- `PaperLib.GromovHausdorff.TendstoPointedMGH`,
  `PaperLib.GromovHausdorff.TendstoPointedMGH.tendstoPointedGH`,
  `PaperLib.GromovHausdorff.tendstoPointedMGH_of_isEpsPointedGHApprox`,
  `PaperLib.GromovHausdorff.tendstoPointedMGH_iff_isEpsPointedGHApprox`,
  `PaperLib.GromovHausdorff.tendsto_finiteMeasure_map_iff_forall_integral`,
  `PaperLib.GromovHausdorff.tendstoPointedMGH_of_measurable_density`,
  `PaperLib.GromovHausdorff.tendstoPointedMGH_const`,
  `PaperLib.GromovHausdorff.tendstoPointedMGH_const_pair`,
  `PaperLib.GromovHausdorff.not_tendstoPointedMGH_two_smul_volume`: pointed measured GH
  convergence, $\varepsilon$-pointed GH bridges, weak finite-measure bridge, Euclidean
  measurable-density convergence theorem, and witnesses.
-/

public section

open Filter GromovHausdorff MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.GromovHausdorff

section EpsPointedGH

/-- A map $f : X \to Y$ is an $\varepsilon$-pointed Gromov–Hausdorff approximation from $(X, p)$ to
$(Y, q)$ if $\varepsilon > 0$, $f(p) = q$, $B_Y(q, \varepsilon^{-1})$ lies within $\varepsilon$ of
$f(B_X(p, \varepsilon^{-1}))$, and pairwise distances on $B_X(p, \varepsilon^{-1})$ change by less
than $\varepsilon$. -/
def IsEpsPointedGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (p : X) (q : Y) (f : X → Y) : Prop :=
  0 < ε ∧ f p = q ∧ (∀ y ∈ ball q ε⁻¹, ∃ x ∈ ball p ε⁻¹, dist (f x) y < ε) ∧
    (∀ x₁ ∈ ball p ε⁻¹, ∀ x₂ ∈ ball p ε⁻¹, |dist x₁ x₂ - dist (f x₁) (f x₂)| < ε)

lemma isEpsPointedGHApprox_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (p : X) (q : Y) (f : X → Y) :
    IsEpsPointedGHApprox ε p q f = (0 < ε ∧ f p = q ∧
      (∀ y ∈ ball q ε⁻¹, ∃ x ∈ ball p ε⁻¹, dist (f x) y < ε) ∧
      (∀ x₁ ∈ ball p ε⁻¹, ∀ x₂ ∈ ball p ε⁻¹, |dist x₁ x₂ - dist (f x₁) (f x₂)| < ε)) := by rfl

@[grind =]
lemma isEpsPointedGHApprox_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {p : X} {q : Y} {f : X → Y} :
    IsEpsPointedGHApprox ε p q f ↔ 0 < ε ∧ f p = q ∧
      (∀ y ∈ ball q ε⁻¹, ∃ x ∈ ball p ε⁻¹, dist (f x) y < ε) ∧
      (∀ x₁ ∈ ball p ε⁻¹, ∀ x₂ ∈ ball p ε⁻¹, |dist x₁ x₂ - dist (f x₁) (f x₂)| < ε) := Iff.rfl

/-- For every $\varepsilon > 0$, the identity map is an $\varepsilon$-pointed GH approximation. -/
lemma isEpsPointedGHApprox_id {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) (p : X) :
    IsEpsPointedGHApprox ε p p id :=
  ⟨hε, rfl, fun y hy ↦ ⟨y, hy, by simpa using hε⟩, fun _ _ _ _ ↦ by simpa using hε⟩

/-- When $\varepsilon > 0$ and $2 \varepsilon^{-1} \le \varepsilon$, the constant map to $q$ is an
$\varepsilon$-pointed GH approximation. -/
lemma isEpsPointedGHApprox_const {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} (hε : 0 < ε) (h2 : 2 * ε⁻¹ ≤ ε) (p : X) (q : Y) :
    IsEpsPointedGHApprox ε p q (fun _ ↦ q) :=
  ⟨hε, rfl, fun _ hy ↦
      ⟨p, mem_ball_self (inv_pos.2 hε), by rw [dist_comm]; linarith [mem_ball.1 hy]⟩,
    fun x₁ hx₁ x₂ hx₂ ↦ by
      simp only [dist_self, sub_zero, abs_of_nonneg dist_nonneg]
      exact (dist_triangle_right x₁ x₂ p).trans_lt (by linarith [mem_ball.1 hx₁, mem_ball.1 hx₂])⟩

/-- Monotonicity of `IsEpsPointedGHApprox` for $\varepsilon \le \varepsilon'$ when
$B_X(p, \varepsilon^{-1}) \subseteq B_X(p, (\varepsilon')^{-1})$. -/
lemma IsEpsPointedGHApprox.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε ε' : ℝ} {p : X} {q : Y} {f : X → Y}
    (hf : IsEpsPointedGHApprox ε p q f) (hε : ε ≤ ε') (hball : ball p ε⁻¹ ⊆ ball p (ε')⁻¹) :
    IsEpsPointedGHApprox ε' p q f := by
  have hinv : (ε')⁻¹ ≤ ε⁻¹ := inv_anti₀ hf.1 hε
  refine ⟨hf.1.trans_le hε, hf.2.1, fun y hy ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦
    (hf.2.2.2 x₁ (ball_subset_ball hinv hx₁) x₂ (ball_subset_ball hinv hx₂)).trans_le hε⟩
  obtain ⟨x, hx, hxy⟩ := hf.2.2.1 y (ball_subset_ball hinv hy)
  exact ⟨x, hball hx, hxy.trans_le hε⟩

/-- Composition of $\varepsilon_1$- and $\varepsilon_2$-pointed GH approximations on spaces of
radius strictly below $(\varepsilon_1 + 2\varepsilon_2)^{-1}$. -/
lemma IsEpsPointedGHApprox.comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {ε₁ ε₂ : ℝ} {p : X} {q : Y} {r : Z} {f : X → Y} {g : Y → Z}
    (hf : IsEpsPointedGHApprox ε₁ p q f) (hg : IsEpsPointedGHApprox ε₂ q r g)
    (hX : ∀ x : X, dist x p < (ε₁ + 2 * ε₂)⁻¹) (hY : ∀ y : Y, dist y q < (ε₁ + 2 * ε₂)⁻¹) :
    IsEpsPointedGHApprox (ε₁ + 2 * ε₂) p r (g ∘ f) := by
  have hinv1 : (ε₁ + 2 * ε₂)⁻¹ ≤ ε₁⁻¹ := inv_anti₀ hf.1 (by linarith [hg.1])
  have hinv2 : (ε₁ + 2 * ε₂)⁻¹ ≤ ε₂⁻¹ := inv_anti₀ hg.1 (by linarith [hf.1, hg.1])
  refine ⟨by linarith [hf.1, hg.1], by simp [hf.2.1, hg.2.1], fun z hz ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · obtain ⟨y, hy, hyz⟩ := hg.2.2.1 z (ball_subset_ball hinv2 hz)
    obtain ⟨x, _, hxy⟩ := hf.2.2.1 y (ball_subset_ball hinv1 (mem_ball.2 (hY y)))
    have hgf := abs_lt.1 (hg.2.2.2 (f x) (ball_subset_ball hinv2 (mem_ball.2 (hY (f x)))) y hy)
    exact ⟨x, mem_ball.2 (hX x), (dist_triangle (g (f x)) (g y) z).trans_lt (by linarith)⟩
  · have hdf := abs_lt.1 (hf.2.2.2 x₁ (ball_subset_ball hinv1 hx₁) x₂ (ball_subset_ball hinv1 hx₂))
    have hdg := abs_lt.1 (hg.2.2.2 (f x₁) (ball_subset_ball hinv2 (mem_ball.2 (hY (f x₁))))
      (f x₂) (ball_subset_ball hinv2 (mem_ball.2 (hY (f x₂)))))
    dsimp only [Function.comp_apply]; exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Every $\delta$-pointed GH approximation with $2\delta \le \varepsilon$ and $R < \delta^{-1}$
is an $(R, \varepsilon)$-pointed GH approximation. -/
lemma IsEpsPointedGHApprox.isPointedGHApprox {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R ε δ : ℝ} {p : X} {q : Y} {f : X → Y}
    (hf : IsEpsPointedGHApprox δ p q f) (hδ : 2 * δ ≤ ε) (hRδ : R < δ⁻¹) :
    IsPointedGHApprox R ε p q f := by
  refine isPointedGHApprox_iff.2 ⟨hf.2.1, fun x hx x' hx' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [abs_sub_comm]
    exact (hf.2.2.2 x (mem_ball.2 ((mem_closedBall.1 hx).trans_lt hRδ))
      x' (mem_ball.2 ((mem_closedBall.1 hx').trans_lt hRδ))).trans_le (by linarith [hf.1])
  · obtain ⟨x, hx, hxy⟩ :=
      hf.2.2.1 y (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith [hf.1])))
    have hxp := abs_lt.1 (hf.2.2.2 x hx p (mem_ball_self (inv_pos.2 hf.1)))
    rw [hf.2.1] at hxp
    exact ⟨x, mem_closedBall.2 (by linarith [dist_triangle (f x) y q, mem_closedBall.1 hy]),
      hxy.trans_le (by linarith [hf.1])⟩

/-- Pointed Gromov–Hausdorff distance between pointed pseudometric spaces $(X, p)$ and $(Y, q)$. -/
noncomputable def pghDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∃ f : X → Y, IsEpsPointedGHApprox ε p q f}

lemma pghDist_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p : X) (q : Y) :
    pghDist p q = sInf {ε : ℝ | 0 < ε ∧ ∃ f : X → Y, IsEpsPointedGHApprox ε p q f} := by rfl

private lemma pghDist_set_nonempty {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) : {ε : ℝ | 0 < ε ∧ ∃ f : X → Y, IsEpsPointedGHApprox ε p q f}.Nonempty :=
  ⟨2, by norm_num, ⟨fun _ ↦ q, isEpsPointedGHApprox_const (by norm_num) (by norm_num) p q⟩⟩

/-- Upper bound on `pghDist` from any $\varepsilon$-pointed GH approximation. -/
lemma pghDist_le_of_isEpsPointedGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {p : X} {q : Y} {f : X → Y} (hf : IsEpsPointedGHApprox ε p q f) : pghDist p q ≤ ε :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hf.1, f, hf⟩

/-- Extraction of an $\varepsilon$-pointed GH approximation with $\varepsilon < r$ from
`pghDist p q < r`. -/
lemma exists_isEpsPointedGHApprox_of_pghDist_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {p : X} {q : Y} {r : ℝ} (hr : pghDist p q < r) :
    ∃ ε < r, ∃ f : X → Y, IsEpsPointedGHApprox ε p q f :=
  let ⟨ε, ⟨_, f, hf⟩, hεr⟩ := exists_lt_of_csInf_lt (pghDist_set_nonempty p q) hr
  ⟨ε, hεr, f, hf⟩

/-- Nonnegativity of `pghDist`. -/
lemma pghDist_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p : X) (q : Y) :
    0 ≤ pghDist p q :=
  le_csInf (pghDist_set_nonempty p q) fun _ h ↦ h.1.le

/-- Universal upper bound $d_{\mathrm{pGH}}((X, p), (Y, q)) \le \sqrt{2}$. -/
lemma pghDist_le_sqrt_two {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) : pghDist p q ≤ √2 :=
  le_of_forall_pos_le_add fun δ hδ ↦ by
    have hε : 0 < √2 + δ := by linarith [Real.sqrt_nonneg 2]
    refine pghDist_le_of_isEpsPointedGHApprox (isEpsPointedGHApprox_const hε ?_ p q)
    rw [← div_eq_mul_inv, div_le_iff₀ hε]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

@[simp, grind =]
lemma pghDist_self {X : Type*} [PseudoMetricSpace X] (p : X) : pghDist p p = 0 :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    simpa using pghDist_le_of_isEpsPointedGHApprox (isEpsPointedGHApprox_id hε p))
    (pghDist_nonneg p p)

private lemma pghDist_bounds_of_forall_gt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, B < ε → D < ε⁻¹ → ∃ f : X → Y, IsEpsPointedGHApprox ε p q f) :
    (D * B < 1 → pghDist p q ≤ B) ∧ pghDist p q ≤ max 1 (2 * D) * B := by
  have hsmall : D * B < 1 → pghDist p q ≤ B := fun hlt ↦ le_of_forall_pos_le_add fun η hη ↦ by
    rcases hD.eq_or_lt with rfl | hD_pos
    · obtain ⟨f, hf⟩ := h (B + η) (by linarith) (inv_pos.2 (by linarith))
      exact pghDist_le_of_isEpsPointedGHApprox hf
    · have hB_lt : B < D⁻¹ := lt_of_mul_lt_mul_left (by rwa [mul_inv_cancel₀ hD_pos.ne']) hD_pos.le
      let η' := min η ((D⁻¹ - B) / 2)
      have hη' : 0 < η' := lt_min hη (by linarith)
      obtain ⟨f, hf⟩ := h (B + η') (by linarith)
        ((lt_inv_comm₀ hD_pos (by linarith)).2 (by linarith [min_le_right η ((D⁻¹ - B) / 2)]))
      exact (pghDist_le_of_isEpsPointedGHApprox hf).trans
        (by linarith [min_le_left η ((D⁻¹ - B) / 2)])
  refine ⟨hsmall, ?_⟩
  by_cases hlt : D * B < 1
  · exact (hsmall hlt).trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 * D)) hB)
  · push Not at hlt
    have hrt2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact (pghDist_le_sqrt_two p q).trans ((by linarith : √2 ≤ (2 * D) * B).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))

/-- Direct composition bound for `pghDist` from explicit approximations. -/
lemma pghDist_le_add_of_isEpsPointedGHApprox {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {ε₁ ε₂ : ℝ} {p : X} {q : Y} {r : Z}
    {f : X → Y} {g : Y → Z} (hf : IsEpsPointedGHApprox ε₁ p q f)
    (hg : IsEpsPointedGHApprox ε₂ q r g)
    (hX : ∀ x : X, dist x p < (ε₁ + 2 * ε₂)⁻¹) (hY : ∀ y : Y, dist y q < (ε₁ + 2 * ε₂)⁻¹) :
    pghDist p r ≤ ε₁ + 2 * ε₂ :=
  pghDist_le_of_isEpsPointedGHApprox (hf.comp hg hX hY)

/-- Approximate triangle inequality for `pghDist` on spaces of radius at most $D$. -/
theorem pghDist_triangle_le_of_bounded {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {p : X} {q : Y} {r : Z} {D : ℝ} (hD : 0 ≤ D)
    (hX : ∀ x : X, dist x p ≤ D) (hY : ∀ y : Y, dist y q ≤ D) :
    (D * (pghDist p q + 2 * pghDist q r) < 1 → pghDist p r ≤ pghDist p q + 2 * pghDist q r) ∧
      pghDist p r ≤ max 1 (2 * D) * (pghDist p q + 2 * pghDist q r) := by
  refine pghDist_bounds_of_forall_gt hD
    (by linarith [pghDist_nonneg p q, pghDist_nonneg q r]) fun ε hB hDε ↦ ?_
  set δ := (ε - (pghDist p q + 2 * pghDist q r)) / 3 with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  obtain ⟨ε₁, hε₁, f, hf⟩ := exists_isEpsPointedGHApprox_of_pghDist_lt
    (lt_add_of_pos_right (pghDist p q) hδ)
  obtain ⟨ε₂, hε₂, g, hg⟩ := exists_isEpsPointedGHApprox_of_pghDist_lt
    (lt_add_of_pos_right (pghDist q r) hδ)
  have hle : ε₁ + 2 * ε₂ ≤ ε := by linarith [hδ_def]
  have hinv : ε⁻¹ ≤ (ε₁ + 2 * ε₂)⁻¹ := inv_anti₀ (by linarith [hf.1, hg.1]) hle
  exact ⟨g ∘ f, (hf.comp hg (fun x ↦ (hX x).trans_lt (hDε.trans_le hinv))
    (fun y ↦ (hY y).trans_lt (hDε.trans_le hinv))).mono hle
      fun x _ ↦ mem_ball.2 ((hX x).trans_lt hDε)⟩

/-- Convergence `pghDist (p i) q → 0` unconditionally implies `TendstoPointedGH X p q`. -/
theorem tendstoPointedGH_of_tendsto_pghDist_zero.{u, v} {X : ℕ → Type u}
    [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i} {Y : Type v} [PseudoMetricSpace Y] {q : Y}
    (h : Tendsto (fun i ↦ pghDist (p i) q) atTop (𝓝 0)) : TendstoPointedGH X p q := by
  rw [tendstoPointedGH_iff]; intro R hR ε hε
  filter_upwards [h.eventually (gt_mem_nhds (lt_min (half_pos hε)
    (inv_pos.2 (by linarith : 0 < R + 1))))] with i hi
  obtain ⟨δ', hδ', f, hf⟩ := exists_isEpsPointedGHApprox_of_pghDist_lt hi
  have hR1 := (lt_inv_comm₀ (by linarith : 0 < R + 1) hf.1).2 (hδ'.trans_le (min_le_right _ _))
  exact ⟨f, hf.isPointedGHApprox (by linarith [hδ'.trans_le (min_le_left _ _)]) (by linarith)⟩

private lemma exists_dist_eq_of_isLengthSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsLengthSpace X] (p x : X) {r η : ℝ} (hr0 : 0 ≤ r) (hrx : r ≤ dist p x) (hη : 0 < η) :
    ∃ z : X, dist z p = r ∧ r + dist x z < dist p x + η := by
  obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
    (lt_add_of_pos_right (dist p x) hη)
  obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc (f := fun t ↦ dist p (γ t)) zero_le_one
    (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn))
    (by simpa [hγ.source, hγ.target] using And.intro hr0 hrx)
  have hg1 : IsGreatest (Icc (0 : ℝ) t) t := ⟨⟨ht.1, le_rfl⟩, fun _ h ↦ h.2⟩
  have hl2 : IsLeast (Icc t 1) t := ⟨⟨le_rfl, ht.2⟩, fun _ h ↦ h.1⟩
  have hunion : eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) = eVariationOn γ (Icc 0 1) := by
    rw [← eVariationOn.union γ hg1 hl2, Icc_union_Icc_eq_Icc ht.1 ht.2]
  have hpart : ENNReal.ofReal (dist p (γ t) + dist (γ t) x) < ENNReal.ofReal (dist p x + η) := by
    conv_lhs => rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist,
      ← hγ.source, ← hγ.target]
    exact (add_le_add (eVariationOn.edist_le γ (s := Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩)
      (eVariationOn.edist_le γ (s := Icc t 1) ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩)).trans_lt
      (hunion.symm ▸ hlen)
  have hsum := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hpart
  have hrt' : dist p (γ t) = r := hrt
  exact ⟨γ t, by rwa [dist_comm], by rw [dist_comm x]; linarith⟩

private lemma exists_delta_isEpsPointedGHApprox_of_isPointedGHApprox.{u, v}
    {Y : Type v} [PseudoMetricSpace Y] [ProperSpace Y] (q : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {X : Type u} [PseudoMetricSpace X] {p : X} {g : X → Y},
      IsPointedGHApprox ε⁻¹ δ p q g → IsEpsPointedGHApprox ε p q g := by
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall q ε⁻¹).totallyBounded.subset ball_subset_closedBall) (ε / 2)
    (half_pos hε)
  obtain ⟨w₀, hw₀, _⟩ := mem_iUnion₂.1 (hF_cov (mem_ball_self (inv_pos.2 hε)))
  have hTF_ne : hF_fin.toFinset.Nonempty := ⟨w₀, hF_fin.mem_toFinset.2 hw₀⟩
  set ρ := hF_fin.toFinset.sup' hTF_ne fun w ↦ dist w q
  have hρ_lt : ρ < ε⁻¹ := (Finset.sup'_lt_iff hTF_ne).2 fun w hw ↦
    mem_ball.1 (hF_sub (hF_fin.mem_toFinset.1 hw))
  set η := ε⁻¹ - ρ with hη_def
  set δ := min (ε / 4) (η / 3)
  refine ⟨δ, lt_min (by positivity) (by linarith [hη_def]), ?_⟩
  intro X inst p g hg
  have hgu := isPointedGHApprox_iff.1 hg
  refine ⟨hε, hgu.1, fun y hy ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · obtain ⟨w, hwF, hyw⟩ := mem_iUnion₂.1 (hF_cov hy)
    have hw_le := Finset.le_sup' (fun z ↦ dist z q) (hF_fin.mem_toFinset.2 hwF)
    obtain ⟨x, hx_cb, hgxw⟩ := hgu.2.2 w
      (mem_closedBall.2 (by linarith [min_le_right (ε / 4) (η / 3), hη_def]))
    have hxp := abs_lt.1 (hgu.2.1 x hx_cb p (mem_closedBall_self (inv_nonneg.2 hε.le)))
    rw [hgu.1] at hxp
    have hwy : dist w y < ε / 2 := by rw [dist_comm]; exact mem_ball.1 hyw
    exact ⟨x, mem_ball.2 (by linarith [dist_triangle (g x) w q, min_le_right (ε / 4) (η / 3),
      hη_def]), by linarith [dist_triangle (g x) w y, min_le_left (ε / 4) (η / 3)]⟩
  · rw [abs_sub_comm]
    exact (hgu.2.1 x₁ (ball_subset_closedBall hx₁) x₂ (ball_subset_closedBall hx₂)).trans_le
      (by linarith [min_le_left (ε / 4) (η / 3)])

/-- Equivalence between `pghDist (p i) q → 0` and `TendstoPointedGH X p q` when $Y$ is proper. -/
theorem tendsto_pghDist_zero_iff_tendstoPointedGH.{u, v} {X : ℕ → Type u}
    [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i} {Y : Type v} [PseudoMetricSpace Y]
    [ProperSpace Y] {q : Y} :
    Tendsto (fun i ↦ pghDist (p i) q) atTop (𝓝 0) ↔ TendstoPointedGH X p q := by
  refine ⟨tendstoPointedGH_of_tendsto_pghDist_zero, fun h ↦ Metric.tendsto_nhds.2 fun r hr ↦ ?_⟩
  set ε := r / 2 with hε_def
  have hε : 0 < ε := half_pos hr
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_delta_isEpsPointedGHApprox_of_isPointedGHApprox.{u, v} q hε
  filter_upwards [tendstoPointedGH_iff.1 h ε⁻¹ (inv_pos.2 hε) δ hδ] with i ⟨g, hg⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pghDist_nonneg (p i) q)]
  exact (pghDist_le_of_isEpsPointedGHApprox (hδ_spec hg)).trans_lt (by linarith [hε_def])

/-- Quantitative upper bound on `pghDist p q` for a surjective map $f : X \to Y$ with $f(p) = q$
and pairwise distortion at most $\delta \ge 0$ on a space of radius at most $D$ around $p$. -/
theorem pghDist_le_of_surjective_dist_bound {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {p : X} {q : Y} {D δ : ℝ} {f : X → Y}
    (hsurj : Function.Surjective f) (hpq : f p = q) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hbdd : ∀ x : X, dist x p ≤ D)
    (hdist : ∀ x₁ x₂ : X, |dist (f x₁) (f x₂) - dist x₁ x₂| ≤ δ) :
    (D * δ < 1 → pghDist p q ≤ δ) ∧ pghDist p q ≤ max 1 (2 * D) * δ :=
  pghDist_bounds_of_forall_gt hD hδ fun ε hδ_lt hD_lt ↦
    ⟨f, by linarith, hpq, fun y _ ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, mem_ball.2 ((hbdd x).trans_lt hD_lt), by rw [dist_self]; linarith⟩,
    fun x₁ _ x₂ _ ↦ by rw [abs_sub_comm]; exact (hdist x₁ x₂).trans_lt hδ_lt⟩

/-- Quantitative upper bound on `pghDist` for a $\delta$-dense subset $S \subseteq T$ of radius at
most $D$ around $q$. -/
theorem pghDist_le_of_dense_subset {X : Type*} [PseudoMetricSpace X]
    {S T : Set X} (hST : S ⊆ T) {q : X} (hq : q ∈ S) {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hbdd : ∀ s ∈ S, dist s q ≤ D) (hdense : ∀ t ∈ T, ∃ s ∈ S, dist t s ≤ δ) :
    (D * δ < 1 → pghDist (⟨q, hq⟩ : S) (⟨q, hST hq⟩ : T) ≤ δ) ∧
      pghDist (⟨q, hq⟩ : S) (⟨q, hST hq⟩ : T) ≤ max 1 (2 * D) * δ :=
  pghDist_bounds_of_forall_gt hD hδ fun ε hδ_lt hD_lt ↦
    ⟨Set.inclusion hST, by linarith, rfl, fun t _ ↦ by
      obtain ⟨s, hs, hts⟩ := hdense t.1 t.2
      refine ⟨⟨s, hs⟩, mem_ball.2 ((hbdd s hs).trans_lt hD_lt), ?_⟩
      change dist s t.1 < ε; rw [dist_comm]; exact hts.trans_lt hδ_lt,
    fun x₁ _ x₂ _ ↦ by
      change |dist x₁.1 x₂.1 - dist x₁.1 x₂.1| < ε; rw [sub_self, abs_zero]; linarith⟩

private lemma exists_mem_closedBall_dist_le_of_isLengthSpace {Y : Type*} [PseudoMetricSpace Y]
    [TauCeti.IsLengthSpace Y] (q y : Y) {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hy : dist y q ≤ R + β) : ∃ y' ∈ closedBall q R, dist y y' ≤ 2 * β := by
  by_cases hyR : dist y q ≤ R
  · exact ⟨y, mem_closedBall.2 hyR, by rw [dist_self]; positivity⟩
  · push Not at hyR
    obtain ⟨y', hy'q, hsum⟩ := exists_dist_eq_of_isLengthSpace q y hR.le
      (by rw [dist_comm]; exact hyR.le) (by linarith : 0 < β)
    rw [dist_comm q y] at hsum; exact ⟨y', mem_closedBall.2 hy'q.le, by linarith⟩

/-- Quantitative upper bound on `pghDist` between closed balls of radius $D > 0$ under a surjective
$(1 \pm \alpha)$-bi-Lipschitz map $f : X \to Y$ into a length space $Y$ ($0 \le \alpha < 1$). -/
theorem pghDist_le_of_biLipschitz_on_ball {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [TauCeti.IsLengthSpace Y] {p : X} {q : Y} {D α : ℝ} {f : X → Y}
    (hsurj : Function.Surjective f) (hpq : f p = q) (hD : 0 < D) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlo : ∀ x₁ x₂ : X, (1 - α) * dist x₁ x₂ ≤ dist (f x₁) (f x₂))
    (hhi : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ (1 + α) * dist x₁ x₂) :
    (6 * α * D ^ 2 < 1 →
      pghDist (⟨p, mem_closedBall_self hD.le⟩ : closedBall p D)
        (⟨q, mem_closedBall_self hD.le⟩ : closedBall q D) ≤ 6 * α * D) ∧
    pghDist (⟨p, mem_closedBall_self hD.le⟩ : closedBall p D)
      (⟨q, mem_closedBall_self hD.le⟩ : closedBall q D) ≤ max 1 (2 * D) * (6 * α * D) := by
  classical
  have hret : ∀ x : closedBall p D, ∃ y' ∈ closedBall q D, dist (f x.1) y' ≤ 2 * (α * D) := fun x ↦
    exists_mem_closedBall_dist_le_of_isLengthSpace q (f x.1) hD (mul_nonneg hα0 hD.le)
      (by have h1 := hhi x.1 p; rw [hpq] at h1; nlinarith [mem_closedBall.1 x.2])
  let g : closedBall p D → closedBall q D := fun x ↦
    if hfx : f x.1 ∈ closedBall q D then ⟨f x.1, hfx⟩
    else ⟨(hret x).choose, (hret x).choose_spec.1⟩
  have hg_p : g ⟨p, mem_closedBall_self hD.le⟩ = ⟨q, mem_closedBall_self hD.le⟩ := by
    have hq_mem : f p ∈ closedBall q D := hpq ▸ mem_closedBall_self hD.le
    dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hq_mem)]; exact Subtype.ext hpq
  have hg_err : ∀ x : closedBall p D, dist (g x).1 (f x.1) ≤ 2 * α * D := fun x ↦ by
    dsimp only [g]; split_ifs
    · rw [dist_self]; positivity
    · rw [dist_comm]; linarith [(hret x).choose_spec.2]
  have hg_dist : ∀ x₁ x₂ : closedBall p D, |dist x₁ x₂ - dist (g x₁) (g x₂)| ≤ 6 * α * D := by
    intro x₁ x₂
    have hx12 : dist x₁.1 x₂.1 ≤ 2 * D := by
      linarith [dist_triangle_right x₁.1 x₂.1 p, mem_closedBall.1 x₁.2, mem_closedBall.1 x₂.2]
    have he1 := hg_err x₁; have he2 := hg_err x₂
    have he1' : dist (f x₁.1) (g x₁).1 ≤ 2 * α * D := by rwa [dist_comm]
    have he2' : dist (f x₂.1) (g x₂).1 ≤ 2 * α * D := by rwa [dist_comm]
    have htri1 := dist_triangle4 (g x₁).1 (f x₁.1) (f x₂.1) (g x₂).1
    have htri2 := dist_triangle4 (f x₁.1) (g x₁).1 (g x₂).1 (f x₂.1)
    change |dist x₁.1 x₂.1 - dist (g x₁).1 (g x₂).1| ≤ 6 * α * D
    exact abs_le.2 ⟨by nlinarith [hlo x₁.1 x₂.1, hhi x₁.1 x₂.1],
      by nlinarith [hlo x₁.1 x₂.1, hhi x₁.1 x₂.1]⟩
  have hg_dense : ∀ y : closedBall q D, ∃ x : closedBall p D, dist (g x) y ≤ 2 * α * D := fun y ↦ by
    obtain ⟨y₀, hy₀_cb, hyy₀⟩ := exists_mem_closedBall_dist_le_of_isLengthSpace q y.1
      (mul_pos (sub_pos.2 hα1) hD) (mul_nonneg hα0 hD.le) (by linarith [mem_closedBall.1 y.2])
    obtain ⟨x, rfl⟩ := hsurj y₀
    have hxp : dist x p ≤ D := by
      have h1 := hlo x p; rw [hpq] at h1
      exact le_of_mul_le_mul_left (h1.trans (mem_closedBall.1 hy₀_cb)) (sub_pos.2 hα1)
    have hfx_cb : f x ∈ closedBall q D := closedBall_subset_closedBall (by nlinarith) hy₀_cb
    refine ⟨⟨x, mem_closedBall.2 hxp⟩, ?_⟩
    change dist (g ⟨x, mem_closedBall.2 hxp⟩).1 y.1 ≤ 2 * α * D
    dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hfx_cb), dist_comm]; linarith
  have hb := pghDist_bounds_of_forall_gt hD.le (by positivity : 0 ≤ 6 * α * D)
    (p := (⟨p, mem_closedBall_self hD.le⟩ : closedBall p D))
    (q := (⟨q, mem_closedBall_self hD.le⟩ : closedBall q D))
    fun ε hB hD_lt ↦ ⟨g, lt_of_le_of_lt (by positivity) hB, hg_p, fun y _ ↦ by
      obtain ⟨x, hxy⟩ := hg_dense y
      exact ⟨x, mem_ball.2 ((mem_closedBall.1 x.2).trans_lt hD_lt), hxy.trans_lt (by nlinarith)⟩,
    fun x₁ _ x₂ _ ↦ (hg_dist x₁ x₂).trans_lt hB⟩
  exact ⟨fun hlt ↦ hb.1 (by linarith [show D * (6 * α * D) = 6 * α * D ^ 2 by ring]), hb.2⟩

/-- Radial density in Euclidean balls under a small-complement volume bound. -/
theorem exists_mem_inter_ball_dist_lt_of_volume_compl_lt {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Y)
    {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ)
    (hvol : volume Yᶜ < volume (ball (0 : EuclideanSpace ℝ (Fin n)) μ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball q D) :
    ∃ y ∈ Y ∩ ball q D, dist x y < 2 * μ := by
  by_cases hlt : dist x q < μ
  · exact ⟨q, ⟨hq, mem_ball_self hD⟩, hlt.trans (by linarith)⟩
  · push Not at hlt
    set r := dist x q with hr_def
    have hr_pos : 0 < r := hμ.trans_le hlt
    let z : EuclideanSpace ℝ (Fin n) := q + ((r - μ) / r) • (x - q)
    have hzq : dist z q = r - μ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.2 hlt) hr_pos.le), ← dist_eq_norm, ← hr_def]
      exact div_mul_cancel₀ (r - μ) hr_pos.ne'
    have hxz : dist x z = μ := by
      have hsub : x - z = (μ / r) • (x - q) := by
        dsimp only [z]
        have hcoef : (1 : ℝ) - (r - μ) / r = μ / r := by field_simp; ring
        calc
          x - (q + ((r - μ) / r) • (x - q))
            = (1 : ℝ) • (x - q) - ((r - μ) / r) • (x - q) := by rw [one_smul, sub_add_eq_sub_sub]
          _ = ((1 : ℝ) - (r - μ) / r) • (x - q) := (sub_smul _ _ _).symm
          _ = (μ / r) • (x - q) := by rw [hcoef]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hμ.le hr_pos.le), ← dist_eq_norm, ← hr_def]
      exact div_mul_cancel₀ μ hr_pos.ne'
    have hne : (ball z μ ∩ Y).Nonempty := by
      by_contra hempty
      have hm := measure_mono (μ := volume) (subset_compl_iff_disjoint_right.2
        (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hempty)))
      rw [Measure.addHaar_ball_center volume z μ] at hm; exact hvol.not_ge hm
    obtain ⟨y, hyz, hyY⟩ := hne
    have hyz' : dist y z < μ := mem_ball.1 hyz
    have hyD : y ∈ ball q D := mem_ball.2
      ((dist_triangle y z q).trans_lt (by linarith [mem_ball.1 hx, hr_def]))
    have hzy : dist z y < μ := by rwa [dist_comm]
    exact ⟨y, ⟨hyY, hyD⟩, (dist_triangle x z y).trans_lt (by linarith)⟩

/-- Quantitative pointed GH comparison for Euclidean balls with small complement volume. -/
theorem pghDist_subset_ball_euclidean_le {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Y) {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ)
    (hvol : volume Yᶜ < volume (ball (0 : EuclideanSpace ℝ (Fin n)) μ)) :
    pghDist (⟨q, hq, mem_ball_self hD⟩ : ↑(Y ∩ ball q D))
      (⟨0, mem_ball_self hD⟩ : ball (0 : EuclideanSpace ℝ (Fin n)) D) ≤ 2 * μ := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε := 2 * μ + η with hε_def
  have hε : 0 < ε := by positivity
  let f : ↑(Y ∩ ball q D) → ball (0 : EuclideanSpace ℝ (Fin n)) D := fun y ↦
    ⟨y.1 - q, by rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact mem_ball.1 y.2.2⟩
  refine pghDist_le_of_isEpsPointedGHApprox (f := f)
    ⟨hε, Subtype.ext (sub_self q), fun w hw ↦ ?_, fun y₁ _ y₂ _ ↦ ?_⟩
  · have hx_mem : w.1 + q ∈ ball q (min D ε⁻¹) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
      exact lt_min (mem_ball.1 w.2) (mem_ball.1 hw)
    obtain ⟨y, ⟨hyY, hy_min⟩, hxy⟩ :=
      exists_mem_inter_ball_dist_lt_of_volume_compl_lt hq (lt_min hD (inv_pos.2 hε)) hμ hvol hx_mem
    refine ⟨⟨y, hyY, ball_subset_ball (min_le_left _ _) hy_min⟩,
      mem_ball.2 ((mem_ball.1 hy_min).trans_le (min_le_right _ _)), ?_⟩
    change dist (y - q) w.1 < ε
    have heq : dist (y - q) w.1 = dist (w.1 + q) y := by
      rw [dist_eq_norm, dist_eq_norm, ← neg_sub w.1 (y - q), norm_neg]; congr 1; abel
    rw [heq]; exact hxy.trans (by linarith [hε_def])
  · change |dist y₁.1 y₂.1 - dist (y₁.1 - q) (y₂.1 - q)| < ε
    rw [dist_sub_right, sub_self, abs_zero]; exact hε

end EpsPointedGH

section PointedMGH

/-- Pointed measured Gromov–Hausdorff convergence of pointed metric measure spaces. -/
def TendstoPointedMGH (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (p : ∀ i, X i)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) (q : Y) : Prop :=
  ∃ f : ∀ i, X i → Y, (∀ i, Measurable (f i)) ∧
    (∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop, IsPointedGHApprox R ε (p i) q (f i)) ∧
    (∀ᵐ D ∂volume.restrict (Ioi (0 : ℝ)), (∀ᶠ i in atTop, μ i (ball (p i) D) ≠ ⊤) ∧
      ν (ball q D) ≠ ⊤ ∧ ∀ φ : Y →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ x in ball (p i) D, φ (f i x) ∂μ i) atTop (𝓝 (∫ y in ball q D, φ y ∂ν)))

lemma tendstoPointedMGH_def.{u, v} (X : ℕ → Type u) [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (p : ∀ i, X i)
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] (ν : Measure Y) (q : Y) :
    TendstoPointedMGH X μ p ν q = (∃ f : ∀ i, X i → Y, (∀ i, Measurable (f i)) ∧
      (∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop, IsPointedGHApprox R ε (p i) q (f i)) ∧
      (∀ᵐ D ∂volume.restrict (Ioi (0 : ℝ)), (∀ᶠ i in atTop, μ i (ball (p i) D) ≠ ⊤) ∧
        ν (ball q D) ≠ ⊤ ∧ ∀ φ : Y →ᵇ ℝ, Tendsto (fun i ↦ ∫ x in ball (p i) D, φ (f i x) ∂μ i)
          atTop (𝓝 (∫ y in ball q D, φ y ∂ν)))) := by rfl

@[grind =]
lemma tendstoPointedMGH_iff.{u, v} {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {p : ∀ i, X i}
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y} {q : Y} :
    TendstoPointedMGH X μ p ν q ↔ ∃ f : ∀ i, X i → Y, (∀ i, Measurable (f i)) ∧
      (∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop, IsPointedGHApprox R ε (p i) q (f i)) ∧
      (∀ᵐ D ∂volume.restrict (Ioi (0 : ℝ)), (∀ᶠ i in atTop, μ i (ball (p i) D) ≠ ⊤) ∧
        ν (ball q D) ≠ ⊤ ∧ ∀ φ : Y →ᵇ ℝ, Tendsto (fun i ↦ ∫ x in ball (p i) D, φ (f i x) ∂μ i)
          atTop (𝓝 (∫ y in ball q D, φ y ∂ν))) := Iff.rfl

/-- Forgetting measures recovers `GromovHausdorff.TendstoPointedGH`. -/
lemma TendstoPointedMGH.tendstoPointedGH.{u, v} {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {p : ∀ i, X i}
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y]
    {ν : Measure Y} {q : Y} (h : TendstoPointedMGH X μ p ν q) : TendstoPointedGH X p q := by
  obtain ⟨f, _, hf_approx, _⟩ := h
  exact tendstoPointedGH_iff.2 fun R hR ε hε ↦ (hf_approx R hR ε hε).mono fun i hi ↦ ⟨f i, hi⟩

/-- Eventual $\varepsilon$-pointed GH approximations with weak ball-measure convergence imply
`TendstoPointedMGH`. -/
lemma tendstoPointedMGH_of_isEpsPointedGHApprox.{u, v} {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {p : ∀ i, X i}
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y} {q : Y}
    {f : ∀ i, X i → Y} (hf_meas : ∀ i, Measurable (f i))
    (hf_approx : ∀ ε > 0, ∀ᶠ i in atTop, IsEpsPointedGHApprox ε (p i) q (f i))
    (hmeas : ∀ᵐ D ∂volume.restrict (Ioi (0 : ℝ)), (∀ᶠ i in atTop, μ i (ball (p i) D) ≠ ⊤) ∧
      ν (ball q D) ≠ ⊤ ∧ ∀ φ : Y →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ x in ball (p i) D, φ (f i x) ∂μ i) atTop
          (𝓝 (∫ y in ball q D, φ y ∂ν))) :
    TendstoPointedMGH X μ p ν q := by
  refine ⟨f, hf_meas, fun R hR ε hε ↦ ?_, hmeas⟩
  let δ := min (ε / 2) (R + 1)⁻¹
  have hδ : 0 < δ := lt_min (half_pos hε) (inv_pos.2 (by linarith))
  have h2δ : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (R + 1)⁻¹]
  have hRδ : R < δ⁻¹ :=
    (lt_inv_comm₀ hR hδ).2 ((min_le_right _ _).trans_lt (inv_strictAnti₀ hR (by linarith)))
  exact (hf_approx δ hδ).mono fun _ hi ↦ hi.isPointedGHApprox h2δ hRδ

/-- When $Y$ is proper, `TendstoPointedMGH` is equivalent to having a sequence of measurable
$\varepsilon$-pointed GH approximations satisfying weak ball-measure convergence. -/
theorem tendstoPointedMGH_iff_isEpsPointedGHApprox.{u, v} {X : ℕ → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {p : ∀ i, X i}
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] [ProperSpace Y]
    {ν : Measure Y} {q : Y} :
    TendstoPointedMGH X μ p ν q ↔
      ∃ f : ∀ i, X i → Y, (∀ i, Measurable (f i)) ∧
        (∀ ε > 0, ∀ᶠ i in atTop, IsEpsPointedGHApprox ε (p i) q (f i)) ∧
        (∀ᵐ D ∂volume.restrict (Ioi (0 : ℝ)), (∀ᶠ i in atTop, μ i (ball (p i) D) ≠ ⊤) ∧
          ν (ball q D) ≠ ⊤ ∧ ∀ φ : Y →ᵇ ℝ,
            Tendsto (fun i ↦ ∫ x in ball (p i) D, φ (f i x) ∂μ i) atTop
              (𝓝 (∫ y in ball q D, φ y ∂ν))) := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf_meas, hf_approx, hmeas⟩ ↦
    tendstoPointedMGH_of_isEpsPointedGHApprox hf_meas hf_approx hmeas⟩
  obtain ⟨f, hf_meas, hf_approx, hmeas⟩ := h
  refine ⟨f, hf_meas, fun ε hε ↦ ?_, hmeas⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_delta_isEpsPointedGHApprox_of_isPointedGHApprox.{u, v} q hε
  exact (hf_approx ε⁻¹ (inv_pos.2 hε) δ hδ).mono fun _ hi ↦ hδ_spec hi

/-- Bridge between weak convergence of pushforward restricted `FiniteMeasure`s and convergence of
integrals of bounded continuous functions. -/
theorem tendsto_finiteMeasure_map_iff_forall_integral {ι : Type*} {F : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ∀ i, Measure (X i)} {s : ∀ i, Set (X i)} (hμ : ∀ i, μ i (s i) ≠ ⊤)
    {ν : Measure Y} {t : Set Y} (hν : ν t ≠ ⊤) {f : ∀ i, X i → Y} (hf : ∀ i, Measurable (f i)) :
    Tendsto (fun i ↦ FiniteMeasure.map
        (show FiniteMeasure (X i) from ⟨(μ i).restrict (s i), isFiniteMeasure_restrict.2 (hμ i)⟩)
        (f i))
      F (𝓝 (show FiniteMeasure Y from ⟨ν.restrict t, isFiniteMeasure_restrict.2 hν⟩)) ↔
      ∀ φ : Y →ᵇ ℝ, Tendsto (fun i ↦ ∫ x in s i, φ (f i x) ∂μ i) F (𝓝 (∫ y in t, φ y ∂ν)) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.trans (forall_congr' fun φ ↦ ?_)
  have h_eq : ∀ i, ∫ y, φ y ∂((FiniteMeasure.map
      (show FiniteMeasure (X i) from ⟨(μ i).restrict (s i), isFiniteMeasure_restrict.2 (hμ i)⟩)
      (f i) : FiniteMeasure Y) : Measure Y) = ∫ x in s i, φ (f i x) ∂μ i := fun i ↦
    integral_map (hf i).aemeasurable φ.continuous.aestronglyMeasurable
  simp_rw [h_eq]; rfl

/-- Eventual open-ball $\varepsilon$-pointed GH approximations imply `TendstoPointedGH`. -/
theorem tendstoPointedGH_of_ball_isEpsPointedGHApprox.{u, v} {X : ℕ → Type u}
    [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i} {Y : Type v} [PseudoMetricSpace Y] {q : Y}
    {f : ∀ i, X i → Y}
    (hf : ∀ (D : ℝ) (hD : 0 < D) (ε : ℝ) (hε : 0 < ε), ∀ᶠ i in atTop,
      ∃ g : ball (p i) D → ball q (D + ε), (∀ x : ball (p i) D, (g x : Y) = f i x.1) ∧
        IsEpsPointedGHApprox ε ⟨p i, mem_ball_self hD⟩ ⟨q, mem_ball_self (add_pos hD hε)⟩ g) :
    TendstoPointedGH X p q := by
  rw [tendstoPointedGH_iff]; intro R hR ε hε
  let D := R + 1; have hD : 0 < D := by linarith
  let δ := min (min (ε / 2) 1) (D + 2)⁻¹
  have hδ : 0 < δ := lt_min (lt_min (half_pos hε) zero_lt_one) (inv_pos.2 (by linarith))
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_half : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hD2_lt : D + 1 < δ⁻¹ := (lt_inv_comm₀ (by linarith) hδ).2
    ((min_le_right _ _).trans_lt (inv_strictAnti₀ (by linarith) (by linarith)))
  filter_upwards [hf D hD δ hδ] with i ⟨g, hg_eq, hg⟩
  have hfp : f i (p i) = q := by have := congrArg Subtype.val hg.2.1; rwa [hg_eq] at this
  refine ⟨f i, isPointedGHApprox_iff.2 ⟨hfp, fun x hx x' hx' ↦ ?_, fun y hy ↦ ?_⟩⟩
  · have hxD : x ∈ ball (p i) D := mem_ball.2 ((mem_closedBall.1 hx).trans_lt (by linarith))
    have hx'D : x' ∈ ball (p i) D := mem_ball.2 ((mem_closedBall.1 hx').trans_lt (by linarith))
    have hd := hg.2.2.2 ⟨x, hxD⟩ (mem_ball.2 ((mem_closedBall.1 hx).trans_lt (by linarith)))
      ⟨x', hx'D⟩ (mem_ball.2 ((mem_closedBall.1 hx').trans_lt (by linarith)))
    change |dist x x' - dist (g ⟨x, hxD⟩).1 (g ⟨x', hx'D⟩).1| < δ at hd
    rw [hg_eq, hg_eq, abs_sub_comm] at hd; exact hd.trans_le (by linarith)
  · have hyD : y ∈ ball q (D + δ) := mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))
    obtain ⟨x, hxB, hxy⟩ :=
      hg.2.2.1 ⟨y, hyD⟩ (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
    have hxp :=
      (abs_lt.1 (hg.2.2.2 x hxB ⟨p i, mem_ball_self hD⟩ (mem_ball_self (inv_pos.2 hδ)))).2
    change dist x.1 (p i) - dist (g x).1 (g ⟨p i, mem_ball_self hD⟩).1 < δ at hxp
    rw [hg_eq, hg.2.1] at hxp; dsimp only at hxp
    change dist (g x).1 y < δ at hxy; rw [hg_eq] at hxy
    exact ⟨x.1, mem_closedBall.2 (by linarith [dist_triangle (f i x.1) y q, mem_closedBall.1 hy]),
      hxy.trans_le (by linarith)⟩

private lemma integral_sdiff_le_of_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) {M : ℝ} (hM : 0 ≤ M) (hψ_le : ∀ y, ψ y ≤ M)
    {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T) (hTfin : μ T ≠ ⊤) :
    (∫ y in T, ψ y ∂μ) - (∫ y in S, ψ y ∂μ) ≤ M * ((μ T).toReal - (μ S).toReal) := by
  have h_int_eq : ∀ U : Set E, ∫ y in U, ψ y ∂μ = (∫⁻ y in U, ENNReal.ofReal (ψ y) ∂μ).toReal :=
    fun _ ↦ integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hψ_nn)
      hψ_cont.aestronglyMeasurable
  have h_lint_fin : ∀ {U : Set E}, μ U ≠ ⊤ → ∫⁻ y in U, ENNReal.ofReal (ψ y) ∂μ ≠ ⊤ :=
    fun {U} hU ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M)) hU)
      ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hψ_le y)).trans
        (setLIntegral_const U _).le)
  have hSfin : μ S ≠ ⊤ := ne_top_of_le_ne_top hTfin (measure_mono hST)
  have h_dfin : μ (T \ S) ≠ ⊤ := ne_top_of_le_ne_top hTfin (measure_mono sdiff_subset)
  have hunion : T = S ∪ (T \ S) := (union_sdiff_cancel hST).symm
  have h_dlint :
      ∫⁻ y in T \ S, ENNReal.ofReal (ψ y) ∂μ ≤ ENNReal.ofReal M * μ (T \ S) :=
    (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hψ_le y)).trans (setLIntegral_const _ _).le
  rw [h_int_eq T, h_int_eq S, show ∫⁻ y in T, ENNReal.ofReal (ψ y) ∂μ =
      (∫⁻ y in S, ENNReal.ofReal (ψ y) ∂μ) + ∫⁻ y in T \ S, ENNReal.ofReal (ψ y) ∂μ by
      conv_lhs => rw [hunion]; exact lintegral_union (hT.diff hS) disjoint_sdiff_self_right,
    ENNReal.toReal_add (h_lint_fin hSfin) (h_lint_fin h_dfin), add_sub_cancel_left,
    show μ T = μ S + μ (T \ S) by
      conv_lhs => rw [hunion]; exact measure_union disjoint_sdiff_self_right (hT.diff hS),
    ENNReal.toReal_add hSfin h_dfin, add_sub_cancel_left]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_dfin) h_dlint
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htr

private lemma integral_ball_bounds_of_density {n : ℕ}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : X}
    {f : X → EuclideanSpace ℝ (Fin n)} (hf_meas : Measurable f)
    {Y : Set (EuclideanSpace ℝ (Fin n))} (hYfin : volume Yᶜ ≠ ⊤)
    {α : ℝ} (hα_lt : |α| < 1 / 2)
    (hmb : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ENNReal.ofReal (1 - α) * volume (A ∩ Y) ≤ μ (f ⁻¹' A) ∧
      μ (f ⁻¹' A) ≤ ENNReal.ofReal (1 + α) * volume (A ∩ Y))
    {D δ : ℝ} (hlo_sub : f ⁻¹' ball 0 (D - δ) ⊆ ball p D)
    (hhi_sub : ball p D ⊆ f ⁻¹' ball 0 (D + δ))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) {M : ℝ} (hM : 0 ≤ M) (hψ_le : ∀ y, ψ y ≤ M) :
    (1 - α) * ((∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (D - δ), ψ y ∂volume) -
        M * (volume Yᶜ).toReal) ≤ ∫ x in ball p D, ψ (f x) ∂μ ∧
      ∫ x in ball p D, ψ (f x) ∂μ ≤
        (1 + α) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (D + δ), ψ y ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let B_lo : Set E := ball 0 (D - δ)
  let B_hi : Set E := ball 0 (D + δ)
  have h_int_eq : ∀ S : Set E, ∫ y in S, ψ y ∂volume =
      (∫⁻ y in S, ENNReal.ofReal (ψ y) ∂volume).toReal := fun _ ↦
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hψ_nn) hψ_cont.aestronglyMeasurable
  have h_lint_fin : ∀ {S : Set E}, volume S ≠ ⊤ → ∫⁻ y in S, ENNReal.ofReal (ψ y) ∂volume ≠ ⊤ :=
    fun {S} hS ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M)) hS)
      ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hψ_le y)).trans
        (setLIntegral_const S _).le)
  have h_lhs_eq : ∫ x in ball p D, ψ (f x) ∂μ =
      (∫⁻ x in ball p D, ENNReal.ofReal (ψ (f x)) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ hψ_nn (f x))
      (hψ_cont.measurable.comp hf_meas).aestronglyMeasurable
  have hmap_le : μ.map f ≤ ENNReal.ofReal (1 + α) • (volume : Measure E) :=
    Measure.le_iff.2 fun A hA ↦ by
      rw [Measure.map_apply hf_meas hA, smul_apply, smul_eq_mul]
      exact (hmb A hA).2.trans (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le)
  let F_hi : E → ℝ≥0∞ := B_hi.indicator fun y ↦ ENNReal.ofReal (ψ y)
  have hF_hi : Measurable F_hi :=
    (ENNReal.measurable_ofReal.comp hψ_cont.measurable).indicator measurableSet_ball
  have h_up_eq1 : ∫⁻ x in f ⁻¹' B_hi, ENNReal.ofReal (ψ (f x)) ∂μ =
      ∫⁻ y, F_hi y ∂(μ.map f) := by
    rw [← lintegral_indicator (measurableSet_ball.preimage hf_meas),
      lintegral_map (μ := μ) hF_hi hf_meas]
    congr 1
  have h_up_eq2 : ∫⁻ y, F_hi y ∂(ENNReal.ofReal (1 + α) • (volume : Measure E)) =
      ENNReal.ofReal (1 + α) * ∫⁻ y in B_hi, ENNReal.ofReal (ψ y) ∂volume := by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_ball]
  have h_up_lint : ∫⁻ x in ball p D, ENNReal.ofReal (ψ (f x)) ∂μ ≤
      ENNReal.ofReal (1 + α) * ∫⁻ y in B_hi, ENNReal.ofReal (ψ y) ∂volume :=
    (lintegral_mono_set hhi_sub).trans
      (h_up_eq1.trans_le ((lintegral_mono' hmap_le le_rfl).trans_eq h_up_eq2))
  have h_up_fin : ENNReal.ofReal (1 + α) * ∫⁻ y in B_hi, ENNReal.ofReal (ψ y) ∂volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h_lint_fin measure_ball_lt_top.ne)
  have h_up_real : ∫ x in ball p D, ψ (f x) ∂μ ≤ (1 + α) * ∫ y in B_hi, ψ y ∂volume := by
    rw [h_lhs_eq]
    have htr := ENNReal.toReal_mono h_up_fin h_up_lint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [(abs_lt.1 hα_lt).1]),
      ← h_int_eq B_hi] at htr
  have hmap_ge : ENNReal.ofReal (1 - α) • (volume : Measure E).restrict Y ≤ μ.map f :=
    Measure.le_iff.2 fun A hA ↦ by
      rw [Measure.map_apply hf_meas hA, smul_apply, Measure.restrict_apply hA, smul_eq_mul]
      exact (hmb A hA).1
  let F_lo : E → ℝ≥0∞ := B_lo.indicator fun y ↦ ENNReal.ofReal (ψ y)
  have hF_lo : Measurable F_lo :=
    (ENNReal.measurable_ofReal.comp hψ_cont.measurable).indicator measurableSet_ball
  have h_lo_eq1 : ENNReal.ofReal (1 - α) * ∫⁻ y in B_lo ∩ Y, ENNReal.ofReal (ψ y) ∂volume =
      ∫⁻ y, F_lo y ∂(ENNReal.ofReal (1 - α) • (volume : Measure E).restrict Y) := by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball]
  have h_lo_eq2 : ∫⁻ y, F_lo y ∂(μ.map f) =
      ∫⁻ x in f ⁻¹' B_lo, ENNReal.ofReal (ψ (f x)) ∂μ := by
    rw [lintegral_map (μ := μ) hF_lo hf_meas,
      ← lintegral_indicator (measurableSet_ball.preimage hf_meas)]
    congr 1
  have h_lo_lint : ENNReal.ofReal (1 - α) * ∫⁻ y in B_lo ∩ Y, ENNReal.ofReal (ψ y) ∂volume ≤
      ∫⁻ x in ball p D, ENNReal.ofReal (ψ (f x)) ∂μ :=
    h_lo_eq1.trans_le ((lintegral_mono' hmap_ge le_rfl).trans
      (h_lo_eq2.trans_le (lintegral_mono_set hlo_sub)))
  have h_compl_split : ∫⁻ y in B_lo, ENNReal.ofReal (ψ y) ∂volume ≤
      (∫⁻ y in B_lo ∩ Y, ENNReal.ofReal (ψ y) ∂volume) + ENNReal.ofReal M * volume Yᶜ := by
    refine (lintegral_mono_set fun y hy ↦ ?_).trans ((lintegral_union_le _ _ _).trans
      (add_le_add le_rfl ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hψ_le y)).trans
        (setLIntegral_const _ _).le)))
    by_cases hyY : y ∈ Y; exacts [Or.inl ⟨hy, hyY⟩, Or.inr hyY]
  have h_inter_fin : ∫⁻ y in B_lo ∩ Y, ENNReal.ofReal (ψ y) ∂volume ≠ ⊤ :=
    h_lint_fin (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
  have htr1 := ENNReal.toReal_mono (ne_top_of_le_ne_top h_up_fin h_up_lint) h_lo_lint
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [(abs_lt.1 hα_lt).2])] at htr1
  have htr2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨h_inter_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin⟩)
    h_compl_split
  rw [← h_int_eq B_lo,
    ENNReal.toReal_add h_inter_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htr2
  refine ⟨?_, h_up_real⟩
  rw [h_lhs_eq]; nlinarith [abs_lt.1 hα_lt]

private lemma tendsto_integral_ball_of_nonneg {n : ℕ}
    {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {p : ∀ i, X i}
    {f : ∀ i, X i → EuclideanSpace ℝ (Fin n)} (hf_meas : ∀ i, Measurable (f i))
    {Y : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hvol_compl : Tendsto (fun i ↦ volume (Y i)ᶜ) atTop (𝓝 0))
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0))
    (hμ_bounds : ∀ᶠ i in atTop, ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ENNReal.ofReal (1 - α i) * volume (A ∩ Y i) ≤ μ i (f i ⁻¹' A) ∧
      μ i (f i ⁻¹' A) ≤ ENNReal.ofReal (1 + α i) * volume (A ∩ Y i))
    {D : ℝ} (hD : 0 < D)
    (hball_lo : ∀ ε > 0, ∀ᶠ i in atTop, f i ⁻¹' ball 0 (D - ε) ⊆ ball (p i) D)
    (hball_hi : ∀ ε > 0, ∀ᶠ i in atTop, ball (p i) D ⊆ f i ⁻¹' ball 0 (D + ε))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) {M : ℝ} (hM : 0 ≤ M) (hψ_le : ∀ y, ψ y ≤ M) :
    (∀ᶠ i in atTop, μ i (ball (p i) D) ≠ ⊤) ∧
      Tendsto (fun i ↦ ∫ x in ball (p i) D, ψ (f i x) ∂μ i) atTop
        (𝓝 (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) D, ψ y ∂volume)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin_ball : ∀ᶠ i in atTop, μ i (ball (p i) D) ≠ ⊤ := by
    filter_upwards [hball_hi 1 zero_lt_one, hμ_bounds, hα.eventually (gt_mem_nhds zero_lt_one)]
      with i hsub hmb hα1
    exact ne_of_lt (lt_of_le_of_lt ((measure_mono hsub).trans ((hmb _ measurableSet_ball).2.trans
      (mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith : 1 + α i ≤ 2))
        (measure_mono inter_subset_left) bot_le bot_le)))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))
  refine ⟨hfin_ball, Metric.tendsto_nhds.2 fun ε₀ hε₀ ↦ ?_⟩
  let c₁ := (volume (ball (0 : E) 1)).toReal
  have hc₁ : 0 ≤ c₁ := ENNReal.toReal_nonneg
  have hvol_eq : ∀ {r : ℝ}, 0 < r →
      (volume (ball (0 : E) r)).toReal = r ^ Module.finrank ℝ E * c₁ :=
    fun {r} hr ↦ by rw [Measure.addHaar_ball_of_pos volume (0 : E) hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hpoly : Continuous (fun r : ℝ ↦ (M + 1) * (r ^ Module.finrank ℝ E * c₁)) := by fun_prop
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ :=
    Metric.continuousAt_iff.1 (hpoly.continuousAt (x := D)) (ε₀ / 2) (half_pos hε₀)
  let δ := min (D / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hD) (half_pos hδ₀_pos)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  have hD_sub : 0 < D - δ := by linarith [min_le_left (D / 2) (δ₀ / 2)]
  set I_lo := ∫ y in ball (0 : E) (D - δ), ψ y ∂volume
  set I_mid := ∫ y in ball (0 : E) D, ψ y ∂volume
  set I_hi := ∫ y in ball (0 : E) (D + δ), ψ y ∂volume
  have h_mid_lo : I_mid - I_lo < ε₀ / 2 := by
    have h1 := integral_sdiff_le_of_nonneg hψ_cont hψ_nn hM hψ_le
      (S := ball (0 : E) (D - δ)) (T := ball (0 : E) D)
      measurableSet_ball measurableSet_ball (ball_subset_ball (sub_le_self D hδ_pos.le))
      (measure_ball_lt_top (μ := volume)).ne
    have h2 := hδ₀_spec (x := D - δ) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_δ₀)
    rw [Real.dist_eq] at h2; rw [hvol_eq hD, hvol_eq hD_sub] at h1
    have hpow : (D - δ) ^ Module.finrank ℝ E ≤ D ^ Module.finrank ℝ E :=
      pow_le_pow_left₀ hD_sub.le (by linarith) _
    nlinarith [abs_lt.1 h2, mul_le_mul_of_nonneg_right hpow hc₁]
  have h_hi_mid : I_hi - I_mid < ε₀ / 2 := by
    have h1 := integral_sdiff_le_of_nonneg hψ_cont hψ_nn hM hψ_le
      (S := ball (0 : E) D) (T := ball (0 : E) (D + δ))
      measurableSet_ball measurableSet_ball (ball_subset_ball (le_add_of_nonneg_right hδ_pos.le))
      (measure_ball_lt_top (μ := volume)).ne
    have h2 := hδ₀_spec (x := D + δ) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt_δ₀)
    rw [Real.dist_eq] at h2; rw [hvol_eq (by linarith : 0 < D + δ), hvol_eq hD] at h1
    have hpow : D ^ Module.finrank ℝ E ≤ (D + δ) ^ Module.finrank ℝ E :=
      pow_le_pow_left₀ hD.le (by linarith) _
    nlinarith [abs_lt.1 h2, mul_le_mul_of_nonneg_right hpow hc₁]
  have hvol_tr : Tendsto (fun i ↦ (volume (Y i)ᶜ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvol_compl
  have ht_up : Tendsto (fun i ↦ (1 + α i) * I_hi) atTop (𝓝 I_hi) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hα).mul (tendsto_const_nhds (x := I_hi))
  have ht_lo :
      Tendsto (fun i ↦ (1 - α i) * (I_lo - M * (volume (Y i)ᶜ).toReal)) atTop (𝓝 I_lo) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hα).mul
      ((tendsto_const_nhds (x := I_lo)).sub ((tendsto_const_nhds (x := M)).mul hvol_tr))
  filter_upwards [hμ_bounds, hball_lo δ hδ_pos, hball_hi δ hδ_pos,
    (tendsto_zero_iff_norm_tendsto_zero.1 hα).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hvol_compl.eventually (gt_mem_nhds zero_lt_one),
    ht_up.eventually (gt_mem_nhds (by linarith : I_hi < I_mid + ε₀)),
    ht_lo.eventually (lt_mem_nhds (by linarith : I_mid - ε₀ < I_lo))]
    with i hmb hlo_sub hhi_sub hα_abs hv1_i hup_lt hlo_gt
  obtain ⟨h_lo_real, h_up_real⟩ := integral_ball_bounds_of_density (hf_meas i)
    (ne_top_of_lt (hv1_i.trans_le le_top)) hα_abs hmb hlo_sub hhi_sub hψ_cont hψ_nn hM hψ_le
  rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Reusable Euclidean pointed measured Gromov–Hausdorff convergence criterion under asymptotic
volume-density bounds and $(R, \varepsilon)$-pointed GH approximations. -/
theorem tendstoPointedMGH_of_measurable_density {n : ℕ}
    {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (p : ∀ i, X i)
    {f : ∀ i, X i → EuclideanSpace ℝ (Fin n)} (hf_meas : ∀ i, Measurable (f i))
    (hf_approx : ∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop,
      IsPointedGHApprox R ε (p i) (0 : EuclideanSpace ℝ (Fin n)) (f i))
    (hball_preimage : ∀ D > 0, ∀ ε > 0, ∀ᶠ i in atTop, f i ⁻¹' ball 0 (D - ε) ⊆ ball (p i) D)
    {Y : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hvol_compl : Tendsto (fun i ↦ volume (Y i)ᶜ) atTop (𝓝 0))
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0))
    (hμ_bounds : ∀ᶠ i in atTop, ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ENNReal.ofReal (1 - α i) * volume (A ∩ Y i) ≤ μ i (f i ⁻¹' A) ∧
      μ i (f i ⁻¹' A) ≤ ENNReal.ofReal (1 + α i) * volume (A ∩ Y i)) :
    TendstoPointedMGH X μ p (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (0 : EuclideanSpace ℝ (Fin n)) := by
  refine ⟨f, hf_meas, hf_approx, ae_restrict_of_forall_mem measurableSet_Ioi fun D hD ↦ ?_⟩
  change 0 < D at hD
  have hball_hi : ∀ ε > 0, ∀ᶠ i in atTop, ball (p i) D ⊆ f i ⁻¹' ball 0 (D + ε) := fun ε hε ↦ by
    filter_upwards [hf_approx D hD ε hε] with i hi x hx
    have hi' := isPointedGHApprox_iff.1 hi
    have hd := (abs_lt.1 (hi'.2.1 x (ball_subset_closedBall hx) (p i)
      (mem_closedBall_self hD.le))).2
    rw [hi'.1] at hd
    change f i x ∈ ball 0 (D + ε)
    exact mem_ball.2 (by linarith [mem_ball.1 hx])
  obtain ⟨hfin, _⟩ := tendsto_integral_ball_of_nonneg hf_meas hvol_compl hα hμ_bounds hD
    (hball_preimage D hD) hball_hi continuous_const (fun _ ↦ zero_le_one) zero_le_one
    (fun _ ↦ le_rfl)
  refine ⟨hfin, measure_ball_lt_top.ne, fun φ ↦ ?_⟩
  let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y + ‖φ‖
  let ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ ‖φ‖
  have hψ₁_nn : ∀ y, 0 ≤ ψ₁ y := fun y ↦ by
    dsimp only [ψ₁]; linarith [BoundedContinuousFunction.neg_norm_le_apply φ y]
  have hψ₁_le : ∀ y, ψ₁ y ≤ 2 * ‖φ‖ := fun y ↦ by
    dsimp only [ψ₁]; linarith [BoundedContinuousFunction.apply_le_norm φ y]
  have h1 := (tendsto_integral_ball_of_nonneg (ψ := ψ₁) hf_meas hvol_compl hα hμ_bounds hD
    (hball_preimage D hD) hball_hi (φ.continuous.add continuous_const) hψ₁_nn (by positivity)
    hψ₁_le).2
  have h2 := (tendsto_integral_ball_of_nonneg (ψ := ψ₂) hf_meas hvol_compl hα hμ_bounds hD
    (hball_preimage D hD) hball_hi continuous_const (fun _ ↦ norm_nonneg φ) (norm_nonneg φ)
    (fun _ ↦ le_rfl)).2
  have hi_lim1 : IntegrableOn ψ₁ (ball 0 D) volume :=
    ⟨(φ.continuous.add continuous_const).aestronglyMeasurable,
      HasFiniteIntegral.restrict_of_bounded (C := 2 * ‖φ‖) measure_ball_lt_top
        (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hψ₁_nn y)]; exact hψ₁_le y)⟩
  rw [show ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) D, φ y ∂volume =
      (∫ y in ball 0 D, ψ₁ y ∂volume) - ∫ y in ball 0 D, ψ₂ y ∂volume by
    rw [← integral_sub hi_lim1 (integrableOn_const measure_ball_lt_top.ne)]
    congr 1; ext y; dsimp only [ψ₁, ψ₂]; ring]
  refine (h1.sub h2).congr' ?_
  filter_upwards [hfin] with i hfin_i
  have hi1 : IntegrableOn (fun x ↦ ψ₁ (f i x)) (ball (p i) D) (μ i) :=
    ⟨((φ.continuous.add continuous_const).measurable.comp (hf_meas i)).aestronglyMeasurable,
      HasFiniteIntegral.restrict_of_bounded (C := 2 * ‖φ‖) hfin_i.lt_top
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψ₁_nn _)]; exact hψ₁_le _)⟩
  have hi2 : IntegrableOn (fun x ↦ ψ₂ (f i x)) (ball (p i) D) (μ i) := integrableOn_const hfin_i
  rw [← integral_sub hi1 hi2]; congr 1; ext x; dsimp only [ψ₁, ψ₂]; ring

end PointedMGH

section Witnesses

/-- Negative witness on $\mathbb{R}$: the constant zero map is not a $(1/2)$-pointed GH
approximation at the origin. -/
theorem not_isEpsPointedGHApprox_const_real :
    ¬ IsEpsPointedGHApprox (1 / 2) (0 : ℝ) (0 : ℝ) (fun _ ↦ 0) := fun h ↦ by
  obtain ⟨_, _, h1⟩ := h.2.2.1 1 (by rw [mem_ball, Real.dist_eq]; norm_num)
  rw [Real.dist_eq] at h1; norm_num at h1

/-- Positive witness: every constant sequence of pointed metric measure spaces with finite
open-ball measures converges to itself in `TendstoPointedMGH`. -/
theorem tendstoPointedMGH_const {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) (q : Y) (hν : ∀ D > 0, ν (ball q D) ≠ ⊤) :
    TendstoPointedMGH (fun _ ↦ Y) (fun _ ↦ ν) (fun _ ↦ q) ν q :=
  ⟨fun _ ↦ id, fun _ ↦ measurable_id,
    fun R _ _ hε ↦ Eventually.of_forall fun _ ↦ isPointedGHApprox_id R hε q,
    ae_restrict_of_forall_mem measurableSet_Ioi fun D hD ↦
      ⟨Eventually.of_forall fun _ ↦ hν D hD, hν D hD, fun _ ↦ tendsto_const_nhds⟩⟩

/-- Concrete positive witness on $(\mathbb{R}^{n+1}, \mathrm{vol}, 0)$. -/
theorem tendstoPointedMGH_const_euclidean (n : ℕ) :
    TendstoPointedMGH (fun _ ↦ EuclideanSpace ℝ (Fin (n + 1))) (fun _ ↦ volume) (fun _ ↦ 0)
      volume (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
  tendstoPointedMGH_const volume (0 : EuclideanSpace ℝ (Fin (n + 1)))
    fun _ _ ↦ measure_ball_lt_top.ne

/-- Concrete positive witness on the two-point compact non-length space `{0, 2}` equipped with
$\delta_0 + \delta_2$ at basepoint $0$. -/
theorem tendstoPointedMGH_const_pair :
    TendstoPointedMGH (fun _ ↦ ↥({(0 : ℝ), 2} : Set ℝ))
      (fun _ ↦ Measure.dirac ⟨0, by simp⟩ + Measure.dirac ⟨2, by simp⟩)
      (fun _ ↦ ⟨0, by simp⟩)
      (Measure.dirac ⟨0, by simp⟩ + Measure.dirac ⟨2, by simp⟩ :
        Measure ↥({(0 : ℝ), 2} : Set ℝ))
      ⟨0, by simp⟩ := by
  let Y := ↥({(0 : ℝ), 2} : Set ℝ)
  let p₀ : Y := ⟨0, by simp⟩
  let p₂ : Y := ⟨2, by simp⟩
  exact tendstoPointedMGH_const (Measure.dirac p₀ + Measure.dirac p₂) p₀ fun _ _ ↦
    measure_ne_top _ _

/-- Concrete negative witness: scaling Lebesgue measure by $2$ prevents `TendstoPointedMGH`
convergence to $(\mathbb{R}^{n+1}, \mathrm{vol}, 0)$. -/
theorem not_tendstoPointedMGH_two_smul_volume (n : ℕ) :
    ¬ TendstoPointedMGH (fun _ ↦ EuclideanSpace ℝ (Fin (n + 1)))
      (fun _ ↦ (2 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun _ ↦ 0) volume (0 : EuclideanSpace ℝ (Fin (n + 1))) := fun h ↦ by
  obtain ⟨f, _, _, hae⟩ := h
  have hne : volume.restrict (Ioi (0 : ℝ)) ≠ 0 := fun h0 ↦ by
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun x hx ↦ lt_trans zero_lt_one hx.1
    have happ := congrArg (fun m : Measure ℝ ↦ m (Ioo 1 2)) h0
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo] at happ
    simp only [FunLike.coe_zero, Pi.zero_apply] at happ; norm_num at happ
  have : NeBot (ae (volume.restrict (Ioi (0 : ℝ)))) := ae_neBot.2 hne
  obtain ⟨D, ⟨_, _, hconv⟩, hD_pos⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
  change 0 < D at hD_pos
  let φ : EuclideanSpace ℝ (Fin (n + 1)) →ᵇ ℝ := BoundedContinuousFunction.const _ 1
  let B := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) D
  have hv_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hD_pos).ne' measure_ball_lt_top.ne
  have ht := hconv φ; dsimp only at ht
  have h1 : (fun i : ℕ ↦ ∫ x in B, φ (f i x) ∂((2 : ℝ≥0∞) • volume)) =
      fun _ ↦ 2 * volume.real B := funext fun _ ↦ by
    simp [φ, B, integral_const, measureReal_def, smul_apply]
  have h2 : ∫ y in B, φ y ∂volume = volume.real B := by simp [φ, B, integral_const]
  rw [h1, h2] at ht; linarith [tendsto_nhds_unique ht tendsto_const_nhds]

end Witnesses

end PaperLib.GromovHausdorff

end
