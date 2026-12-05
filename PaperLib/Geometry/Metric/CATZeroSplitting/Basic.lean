module

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.GeodesicConvexHull
public import PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue

import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Order.Compact

/-!
# $\mathrm{CAT}(0)$ Isometry Classification, Minimality, Flat Strip, and Parallel Splitting

This module develops foundational splitting theory for $\mathrm{CAT}(0)$ metric spaces:

- **Isometry classification and minimal sets**: translation length `Metric.translationLength`,
  minimal displacement set `Metric.minSet`, fixed-point set `Metric.fixedPoints`, semisimple,
  elliptic, and hyperbolic isometries (`Metric.IsSemisimple`, `Metric.IsElliptic`,
  `Metric.IsHyperbolic`), axes (`Metric.IsAxis`), closedness and geodesic convexity of minimal
  and fixed-point sets in $\mathrm{CAT}(0)$ spaces, the axis characterization of hyperbolic
  isometries, exact power scaling $\tau(g^n) = |n|\,\tau(g)$ for semisimple isometries, and
  semisimplicity of metrically proper cocompact isometric group actions on proper metric spaces.
- **$\mathrm{CAT}(0)$ Minimality Lemma**: in a complete $\mathrm{CAT}(0)$ space with geodesic ray
  extension admitting a cocompact isometric group action, every nonempty closed geodesically
  convex invariant subset equals `Set.univ`.
- **Flat Strip Theorem and parallel lines splitting**: every pair of parallel isometric lines in
  a $\mathrm{CAT}(0)$ space bounds an isometric Euclidean strip $[0, d] \times_{\ell^2} \mathbb{R}$,
  and in a complete $\mathrm{CAT}(0)$ space the union `Metric.parallelSet γ` of all lines parallel
  to an isometric line $\gamma$ is nonempty, closed, geodesically convex, and splits isometrically
  as `WithLp 2 (parallelSlice γ × ℝ) ≃ᵢ parallelSet γ`.

## Main declarations

- `Metric.translationLength`, `Metric.minSet`, `Metric.fixedPoints`, `Metric.IsSemisimple`,
  `Metric.IsElliptic`, `Metric.IsHyperbolic`, `Metric.IsAxis`: isometry classification API.
- `Metric.isClosed_minSet`, `Metric.isGeodesicallyConvex_minSet`,
  `Metric.isClosed_fixedPoints`, `Metric.isGeodesicallyConvex_fixedPoints`: topological and
  convexity properties of minimal and fixed-point sets.
- `Metric.exists_isAxis_of_mem_minSet`, `Metric.isHyperbolic_iff_exists_isAxis`,
  `Metric.translationLength_zpow_of_isSemisimple`: axis construction and power scaling.
- `Metric.IsMetricProperAction`, `Metric.IsCocompactAction`,
  `Metric.IsCocompactAction.isSemisimple_of_mem`: cocompactness implies semisimplicity.
- `Metric.eq_univ_of_isCocompactAction_of_isGeodesicallyConvex`: $\mathrm{CAT}(0)$ minimality.
- `Metric.AreParallelLines`, `Metric.AreParallelLines.exists_flatStrip`,
  `Metric.parallelSet`, `Metric.parallelSlice`, `Metric.parallelSplittingEquiv`,
  `Metric.isClosed_parallelSet`, `Metric.isGeodesicallyConvex_parallelSet`: Flat Strip Theorem
  and isometric splitting of the union of parallel lines.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal PaperLib.Metric

namespace Metric

/-! ### Private analytic and metric helpers -/

private lemma eq_of_convexOn_univ_of_bddAbove {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {C : ℝ} (hC : ∀ t : ℝ, f t ≤ C) (s t : ℝ) : f s = f t := by
  have hle (a b : ℝ) : f b ≤ f a := by
    have hstep (n : ℕ) : f b ≤ (1 - 1 / ((n : ℝ) + 1)) * f a + (1 / ((n : ℝ) + 1)) * C := by
      set θ : ℝ := 1 / ((n : ℝ) + 1); have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by linarith) hn.le
      have harg : (1 - θ) • a + θ • (a + ((n : ℝ) + 1) * (b - a)) = b := by
        simp only [smul_eq_mul, θ]; field_simp; ring
      have hcv := hf.2 (mem_univ a) (mem_univ (a + ((n : ℝ) + 1) * (b - a)))
        (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 θ)
      rw [harg] at hcv; simp only [smul_eq_mul] at hcv
      linarith [mul_le_mul_of_nonneg_left (hC (a + ((n : ℝ) + 1) * (b - a))) hθ0]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto (by
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (f a)).add (h0.mul_const C))
      (Eventually.of_forall hstep)
  exact le_antisymm (hle t s) (hle s t)

private lemma add_le_of_Ioo_linear {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + (1 - t) * b ≤ c) : a + b ≤ c := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hbpos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set δ := a + b - c; have hδ : 0 < δ := sub_pos.2 hlt
  set t := min (1 / 2) (δ / (2 * b))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul : t * b ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hb).trans_eq (by field_simp)
  linarith [h t ⟨ht0, ht1⟩]

private lemma tendsto_sqrt_add_sq_sub (d s : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.sqrt (d ^ 2 + (T - s) ^ 2) - T) atTop (𝓝 (-s)) := by
  have hlo : ∀ᶠ T : ℝ in atTop, -s ≤ Real.sqrt (d ^ 2 + (T - s) ^ 2) - T := by
    filter_upwards [eventually_ge_atTop s] with T hT
    linarith [Real.le_sqrt_of_sq_le (by linarith [sq_nonneg d] : (T - s) ^ 2 ≤ d ^ 2 + (T - s) ^ 2)]
  have hhi : ∀ᶠ T : ℝ in atTop,
      Real.sqrt (d ^ 2 + (T - s) ^ 2) - T ≤ -s + d ^ 2 / (2 * (T - s)) := by
    filter_upwards [eventually_gt_atTop s] with T hT
    have hTs : 0 < T - s := sub_pos.2 hT
    have hid : (T - s + d ^ 2 / (2 * (T - s))) ^ 2 - (d ^ 2 + (T - s) ^ 2) =
        (d ^ 2 / (2 * (T - s))) ^ 2 := by field_simp [hTs.ne']; ring
    have hsq : d ^ 2 + (T - s) ^ 2 ≤ (T - s + d ^ 2 / (2 * (T - s))) ^ 2 := by
      linarith [sq_nonneg (d ^ 2 / (2 * (T - s)))]
    linarith [Real.sqrt_le_iff.2 ⟨add_nonneg hTs.le (by positivity), hsq⟩]
  have hsub : Tendsto (fun T : ℝ ↦ 2 * (T - s)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop zero_lt_two
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [add_zero] using (tendsto_const_nhds (x := -s)).add
      (tendsto_const_nhds.div_atTop hsub)) hlo hhi

private lemma dist_apply_inv {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X) (x : X) :
    dist x (g⁻¹ x) = dist x (g x) := by
  have h := g.dist_eq x (g⁻¹ x); change dist (g x) (g (g.symm x)) = dist x (g⁻¹ x) at h
  rw [g.apply_symm_apply, dist_comm] at h; exact h.symm

/-! ### 1. Isometry Classification, Minimal Sets, and Axes -/

section IsometryBasic

variable {X : Type*} [PseudoMetricSpace X]

/-- The **translation length** $\tau(g) = \inf_{x \in X} d(x, g(x))$ of $g : X \simeq_i X$. -/
noncomputable def translationLength (g : X ≃ᵢ X) : ℝ :=
  sInf (range fun x : X ↦ dist x (g x))

theorem translationLength_def (g : X ≃ᵢ X) :
    translationLength g = sInf (range fun x : X ↦ dist x (g x)) := (rfl)

private lemma bddBelow_range_dist_apply (g : X ≃ᵢ X) :
    BddBelow (range fun x : X ↦ dist x (g x)) := ⟨0, by rintro _ ⟨x, rfl⟩; exact dist_nonneg⟩

theorem translationLength_nonneg (g : X ≃ᵢ X) : 0 ≤ translationLength g :=
  Real.sInf_nonneg <| by rintro _ ⟨x, rfl⟩; exact dist_nonneg

theorem translationLength_le_dist (g : X ≃ᵢ X) (x : X) :
    translationLength g ≤ dist x (g x) := csInf_le (bddBelow_range_dist_apply g) ⟨x, rfl⟩

theorem le_translationLength [Nonempty X] {g : X ≃ᵢ X} {r : ℝ}
    (hr : ∀ x : X, r ≤ dist x (g x)) : r ≤ translationLength g := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_csInf ⟨dist x₀ (g x₀), x₀, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hr x)

@[simp, grind =] theorem translationLength_one : translationLength (1 : X ≃ᵢ X) = 0 := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    exact le_antisymm ((translationLength_le_dist 1 x₀).trans_eq (by simp))
      (translationLength_nonneg 1)
  · rw [translationLength_def, range_eq_empty_iff.2 (not_nonempty_iff.1 hX), Real.sInf_empty]

@[simp, grind =] theorem translationLength_inv (g : X ≃ᵢ X) :
    translationLength g⁻¹ = translationLength g := by
  rw [translationLength_def, translationLength_def]; congr 1; ext r
  simp only [mem_range, dist_apply_inv]

@[simp, grind =] theorem translationLength_conj (h g : X ≃ᵢ X) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  rw [translationLength_def, translationLength_def]; congr 1; ext r; constructor
  · rintro ⟨x, rfl⟩; refine ⟨h⁻¹ x, ?_⟩
    change dist (h⁻¹ x) (g (h⁻¹ x)) = dist x (h (g (h.symm x)))
    rw [← h.dist_eq (h⁻¹ x) (g (h⁻¹ x))]
    change dist (h (h.symm x)) (h (g (h.symm x))) = _; rw [h.apply_symm_apply]
  · rintro ⟨x, rfl⟩; refine ⟨h x, ?_⟩
    change dist (h x) (h (g (h.symm (h x)))) = dist x (g x); rw [h.symm_apply_apply, h.dist_eq]

/-- Subadditivity of translation length under natural powers: $\tau(g^n) \le n \cdot \tau(g)$. -/
theorem translationLength_pow_le (g : X ≃ᵢ X) (n : ℕ) :
    translationLength (g ^ n) ≤ (n : ℝ) * translationLength g := by
  have hdist (m : ℕ) (x : X) : dist x ((g ^ m) x) ≤ (m : ℝ) * dist x (g x) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply]
      have htri := dist_triangle x (g x) (g ((g ^ k) x))
      rw [g.dist_eq] at htri; push_cast; linarith
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  by_cases hX : Nonempty X
  · have hinf (x : X) : translationLength (g ^ n) / (n : ℝ) ≤ dist x (g x) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      exact (translationLength_le_dist (g ^ n) x).trans (by linarith [hdist n x])
    have hle := le_translationLength hinf
    rwa [div_le_iff₀ (by positivity : (0 : ℝ) < n), mul_comm] at hle
  · rw [translationLength_def, translationLength_def,
      range_eq_empty_iff.2 (not_nonempty_iff.1 hX),
      range_eq_empty_iff.2 (not_nonempty_iff.1 hX), Real.sInf_empty, mul_zero]

/-- Subadditivity of translation length under integer powers: $\tau(g^n) \le |n| \cdot \tau(g)$. -/
theorem translationLength_zpow_le (g : X ≃ᵢ X) (n : ℤ) :
    translationLength (g ^ n) ≤ |(n : ℝ)| * translationLength g := by
  cases n with
  | ofNat k =>
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using translationLength_pow_le g k
  | negSucc k =>
    rw [zpow_negSucc, translationLength_inv, Int.cast_negSucc, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]
    exact translationLength_pow_le g (k + 1)

/-- The **minimal displacement set** $\mathrm{Min}(g) = \{ x \in X \mid d(x, g(x)) = \tau(g) \}$. -/
def minSet (g : X ≃ᵢ X) : Set X := {x : X | dist x (g x) = translationLength g}

theorem minSet_def (g : X ≃ᵢ X) : minSet g = {x : X | dist x (g x) = translationLength g} := (rfl)

@[simp, grind =] theorem mem_minSet_iff {g : X ≃ᵢ X} {x : X} :
    x ∈ minSet g ↔ dist x (g x) = translationLength g := Iff.rfl

@[simp, grind =] theorem minSet_inv (g : X ≃ᵢ X) : minSet g⁻¹ = minSet g := by
  ext x; simp only [mem_minSet_iff, translationLength_inv, dist_apply_inv]

theorem minSet_conj (h g : X ≃ᵢ X) : minSet (h * g * h⁻¹) = h '' minSet g := by
  ext y; simp only [mem_minSet_iff, translationLength_conj, mem_image]; constructor
  · intro hy; refine ⟨h⁻¹ y, ?_, h.apply_symm_apply y⟩
    have h1 := h.dist_eq (h⁻¹ y) (g (h⁻¹ y))
    change dist (h (h.symm y)) (h (g (h.symm y))) = dist (h⁻¹ y) (g (h⁻¹ y)) at h1
    rw [h.apply_symm_apply] at h1; exact h1.symm.trans hy
  · rintro ⟨x, hx, rfl⟩
    change dist (h x) (h (g (h.symm (h x)))) = translationLength g
    rw [h.symm_apply_apply, h.dist_eq]; exact hx

theorem minSet_image_of_commute {h g : X ≃ᵢ X} (hcomm : h * g = g * h) :
    h '' minSet g = minSet g := by rw [← minSet_conj h g, hcomm, mul_inv_cancel_right]

/-- An isometry $g : X \simeq_i X$ is **semisimple** if $\mathrm{Min}(g)$ is nonempty. -/
def IsSemisimple (g : X ≃ᵢ X) : Prop := (minSet g).Nonempty

theorem isSemisimple_def (g : X ≃ᵢ X) : IsSemisimple g = (minSet g).Nonempty := (rfl)

@[grind =] theorem isSemisimple_iff {g : X ≃ᵢ X} : IsSemisimple g ↔ (minSet g).Nonempty := Iff.rfl

/-- An isometry $g : X \simeq_i X$ is **elliptic** if it has a fixed point. -/
def IsElliptic (g : X ≃ᵢ X) : Prop := ∃ x : X, g x = x

theorem isElliptic_def (g : X ≃ᵢ X) : IsElliptic g = (∃ x : X, g x = x) := (rfl)

@[grind =] theorem isElliptic_iff {g : X ≃ᵢ X} : IsElliptic g ↔ ∃ x : X, g x = x := Iff.rfl

/-- An isometry $g$ is **hyperbolic** if it is semisimple with positive translation length. -/
def IsHyperbolic (g : X ≃ᵢ X) : Prop := IsSemisimple g ∧ 0 < translationLength g

theorem isHyperbolic_def (g : X ≃ᵢ X) :
    IsHyperbolic g = (IsSemisimple g ∧ 0 < translationLength g) := (rfl)

@[grind =] theorem isHyperbolic_iff {g : X ≃ᵢ X} :
    IsHyperbolic g ↔ IsSemisimple g ∧ 0 < translationLength g := Iff.rfl

theorem IsElliptic.translationLength_eq_zero {g : X ≃ᵢ X} (hg : IsElliptic g) :
    translationLength g = 0 := by
  obtain ⟨x, hx⟩ := hg
  exact le_antisymm ((translationLength_le_dist g x).trans_eq (by rw [hx, dist_self]))
    (translationLength_nonneg g)

theorem IsElliptic.isSemisimple {g : X ≃ᵢ X} (hg : IsElliptic g) : IsSemisimple g := by
  have h0 : translationLength g = 0 := IsElliptic.translationLength_eq_zero hg
  obtain ⟨x, hx⟩ := hg; exact ⟨x, by rw [mem_minSet_iff, hx, dist_self, h0]⟩

/-- The common fixed-point set $\mathrm{Fix}(\Gamma) = \{ x \in X \mid \forall g \in \Gamma,\,
g(x) = x \}$ of a subgroup $\Gamma \le \mathrm{Isom}(X)$. -/
def fixedPoints (Γ : Subgroup (X ≃ᵢ X)) : Set X := {x : X | ∀ g ∈ Γ, g x = x}

theorem fixedPoints_def (Γ : Subgroup (X ≃ᵢ X)) :
    fixedPoints Γ = {x : X | ∀ g ∈ Γ, g x = x} := (rfl)

@[simp, grind =] theorem mem_fixedPoints_iff {Γ : Subgroup (X ≃ᵢ X)} {x : X} :
    x ∈ fixedPoints Γ ↔ ∀ g ∈ Γ, g x = x := Iff.rfl

/-- An isometric line $\gamma : \mathbb{R} \to X$ is an **axis** of an isometry $g$ if
$g(\gamma(t)) = \gamma(t + \tau(g))$ for all $t \in \mathbb{R}$. -/
def IsAxis (g : X ≃ᵢ X) (γ : ℝ → X) : Prop :=
  IsIsometricLine γ ∧ ∀ t : ℝ, g (γ t) = γ (t + translationLength g)

theorem isAxis_def (g : X ≃ᵢ X) (γ : ℝ → X) :
    IsAxis g γ = (IsIsometricLine γ ∧ ∀ t : ℝ, g (γ t) = γ (t + translationLength g)) := (rfl)

@[grind =] theorem isAxis_iff {g : X ≃ᵢ X} {γ : ℝ → X} :
    IsAxis g γ ↔ IsIsometricLine γ ∧ ∀ t : ℝ, g (γ t) = γ (t + translationLength g) := Iff.rfl

theorem IsAxis.mem_minSet {g : X ≃ᵢ X} {γ : ℝ → X} (hγ : IsAxis g γ) (t : ℝ) :
    γ t ∈ minSet g := by
  rw [mem_minSet_iff, hγ.2 t, isIsometricLine_iff.1 hγ.1]
  rw [show t - (t + translationLength g) = -translationLength g by ring, abs_neg,
    abs_of_nonneg (translationLength_nonneg g)]

/-- Integer powers of $g$ act on any axis $\gamma$ by translation by $n \cdot \tau(g)$. -/
theorem IsAxis.zpow {g : X ≃ᵢ X} {γ : ℝ → X} (hγ : IsAxis g γ) (n : ℤ) (t : ℝ) :
    (g ^ n) (γ t) = γ (t + (n : ℝ) * translationLength g) := by
  have hnat (k : ℕ) (s : ℝ) : (g ^ k) (γ s) = γ (s + (k : ℝ) * translationLength g) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, ih, hγ.2]
      push_cast; ring_nf
  cases n with
  | ofNat k => simpa using hnat k t
  | negSucc k =>
    rw [zpow_negSucc]
    apply (g ^ (k + 1)).injective
    change (g ^ (k + 1)) ((g ^ (k + 1)).symm (γ t)) = _
    rw [(g ^ (k + 1)).apply_symm_apply, hnat (k + 1)]
    congr 1; rw [Int.cast_negSucc]; push_cast; ring

/-- Along an axis $\gamma$ of $g$, the forward Busemann function satisfies
$b_\gamma^+(g(y)) = b_\gamma^+(y) - \tau(g)$ for every $y \in X$. -/
theorem IsAxis.busemannPos_apply {g : X ≃ᵢ X} {γ : ℝ → X} (hγ : IsAxis g γ) (y : X) :
    busemannPos γ (g y) = busemannPos γ y - translationLength g := by
  have h1 := tendsto_dist_sub_busemannRay hγ.1.isIsometricRay (g y)
  have h2 := ((tendsto_dist_sub_busemannRay hγ.1.isIsometricRay y).comp
    (tendsto_atTop_add_const_right atTop (-translationLength g) tendsto_id)).sub
    (tendsto_const_nhds (x := translationLength g))
  have heq : (fun t : ℝ ↦ dist (g y) (γ t) - t) =
      (fun t : ℝ ↦ (dist y (γ (t + -translationLength g)) - (t + -translationLength g)) -
        translationLength g) := by
    funext t
    have hg : g (γ (t + -translationLength g)) = γ t := by rw [hγ.2]; ring_nf
    conv_lhs => rw [← hg]
    rw [g.dist_eq]; ring
  rw [busemannPos_def, busemannPos_def]; rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- The minimal set $\mathrm{Min}(g)$ is closed in every pseudometric space. -/
theorem isClosed_minSet (g : X ≃ᵢ X) : IsClosed (minSet g) :=
  isClosed_eq (continuous_id.dist g.continuous) continuous_const

/-- In a $\mathrm{CAT}(0)$ pseudometric space, $\mathrm{Min}(g)$ is geodesically convex. -/
theorem isGeodesicallyConvex_minSet [TauCeti.IsCATZeroSpace X] (g : X ≃ᵢ X) :
    IsGeodesicallyConvex (minSet g) := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  rw [mem_minSet_iff] at hx hy ⊢
  have hle := hγ.dist_le_add (hγ.comp_isometry g.isometry) ht
  rw [Function.comp_apply, hx, hy] at hle
  exact le_antisymm (by linarith) (translationLength_le_dist g (γ t))

/-- Every minimal set of the identity isometry is `Set.univ`. -/
@[simp, grind =]
theorem minSet_one : minSet (1 : X ≃ᵢ X) = univ := by ext x; simp [mem_minSet_iff]

end IsometryBasic

section IsometryMetric

variable {X : Type*} [MetricSpace X]

/-- In a metric space, an isometry is elliptic iff it is semisimple with translation length $0$. -/
theorem isElliptic_iff_isSemisimple_and_translationLength_eq_zero {g : X ≃ᵢ X} :
    IsElliptic g ↔ IsSemisimple g ∧ translationLength g = 0 := by
  refine ⟨fun h ↦ ⟨h.isSemisimple, h.translationLength_eq_zero⟩, ?_⟩
  rintro ⟨⟨x, hx⟩, h0⟩; rw [mem_minSet_iff, h0, dist_eq_zero] at hx; exact ⟨x, hx.symm⟩

/-- Every semisimple isometry of a metric space is either elliptic or hyperbolic. -/
theorem IsSemisimple.isElliptic_or_isHyperbolic {g : X ≃ᵢ X} (hg : IsSemisimple g) :
    IsElliptic g ∨ IsHyperbolic g := by
  rcases (translationLength_nonneg g).eq_or_lt with h0 | hpos
  · exact Or.inl (isElliptic_iff_isSemisimple_and_translationLength_eq_zero.2 ⟨hg, h0.symm⟩)
  · exact Or.inr ⟨hg, hpos⟩

/-- The fixed-point set $\mathrm{Fix}(\Gamma)$ is closed in every metric space. -/
theorem isClosed_fixedPoints (Γ : Subgroup (X ≃ᵢ X)) : IsClosed (fixedPoints Γ) := by
  have heq : fixedPoints Γ = ⋂ g : Γ, {x : X | g.1 x = x} := by ext x; simp [fixedPoints_def]
  rw [heq]; exact isClosed_iInter fun g ↦ isClosed_eq g.1.continuous continuous_id

/-- In a $\mathrm{CAT}(0)$ metric space, $\mathrm{Fix}(\Gamma)$ is geodesically convex. -/
theorem isGeodesicallyConvex_fixedPoints [TauCeti.IsCATZeroSpace X] (Γ : Subgroup (X ≃ᵢ X)) :
    IsGeodesicallyConvex (fixedPoints Γ) := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht g hg
  have hle := hγ.dist_le_add (hγ.comp_isometry g.isometry) ht
  rw [Function.comp_apply, mem_fixedPoints_iff.1 hx g hg, mem_fixedPoints_iff.1 hy g hg,
    dist_self, mul_zero, dist_self, mul_zero, add_zero] at hle
  exact (dist_le_zero.1 hle).symm

/-- Isometric equivalences commute with the canonical $\mathrm{CAT}(0)$ geodesic bicombing. -/
theorem catZeroGeodesic_isometryEquiv {Y : Type*} [MetricSpace Y] [TauCeti.IsCATZeroSpace X]
    [TauCeti.IsCATZeroSpace Y] (e : X ≃ᵢ Y) (x y : X) (t : ℝ) :
    e (TauCeti.catZeroGeodesic x y t) = TauCeti.catZeroGeodesic (e x) (e y) t := by
  set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
  have h1 : TauCeti.catZeroGeodesic x y t = TauCeti.catZeroGeodesic x y u := by
    rw [TauCeti.catZeroGeodesic_def, TauCeti.catZeroGeodesic_def]
    simp only [u, projIcc_of_mem zero_le_one hu]
  have h2 : TauCeti.catZeroGeodesic (e x) (e y) t = TauCeti.catZeroGeodesic (e x) (e y) u := by
    rw [TauCeti.catZeroGeodesic_def, TauCeti.catZeroGeodesic_def]
    simp only [u, projIcc_of_mem zero_le_one hu]
  rw [h1, h2]
  exact ((TauCeti.isGeodesicSegment_catZeroGeodesic x y).comp_isometry
    e.isometry).eq_catZeroGeodesic hu

/-- Nearest-point projection onto an invariant complete geodesically convex subset is equivariant
under isometries. -/
theorem catZeroProj_isometryEquiv [TauCeti.IsCATZeroSpace X] {C : Set X} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : IsGeodesicallyConvex C) {g : X ≃ᵢ X}
    (hgC : ∀ x ∈ C, g x ∈ C) (hgC_inv : ∀ x ∈ C, g⁻¹ x ∈ C) (x : X) :
    catZeroProj hC_ne hC_comp hC_conv (g x) = g (catZeroProj hC_ne hC_comp hC_conv x) := by
  symm
  refine eq_catZeroProj_of_dist_le hC_ne hC_comp hC_conv
    (hgC _ (catZeroProj_mem hC_ne hC_comp hC_conv x)) fun c hc ↦ ?_
  rw [g.dist_eq]
  have hle := dist_catZeroProj_le hC_ne hC_comp hC_conv x (hgC_inv c hc)
  have heq := g.dist_eq x (g⁻¹ c)
  change dist (g x) (g (g.symm c)) = dist x (g⁻¹ c) at heq
  rw [g.apply_symm_apply] at heq; linarith

/-- If $g$ is a semisimple isometry preserving a nonempty complete geodesically convex subset
$C \subseteq X$, then $C \cap \mathrm{Min}(g)$ is nonempty. -/
theorem exists_mem_inter_minSet_of_isGeodesicallyConvex [TauCeti.IsCATZeroSpace X] {C : Set X}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : IsGeodesicallyConvex C)
    {g : X ≃ᵢ X} (hg : IsSemisimple g) (hgC : ∀ x ∈ C, g x ∈ C) (hgC_inv : ∀ x ∈ C, g⁻¹ x ∈ C) :
    ∃ c ∈ C, c ∈ minSet g := by
  obtain ⟨x, hx⟩ := hg
  set p := catZeroProj hC_ne hC_comp hC_conv x
  refine ⟨p, catZeroProj_mem hC_ne hC_comp hC_conv x, ?_⟩
  rw [mem_minSet_iff] at hx ⊢
  have hlip := (lipschitzWith_one_catZeroProj hC_ne hC_comp hC_conv).dist_le_mul x (g x)
  rw [NNReal.coe_one, one_mul, catZeroProj_isometryEquiv hC_ne hC_comp hC_conv hgC hgC_inv x,
    hx] at hlip
  exact le_antisymm hlip (translationLength_le_dist g p)

/-- Along an orbit of $x \in \mathrm{Min}(g)$ in a $\mathrm{CAT}(0)$ metric space,
$d(x, g^n(x)) = n \cdot \tau(g)$ for every $n \in \mathbb{N}$. -/
theorem dist_pow_of_mem_minSet [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X} {x : X}
    (hx : x ∈ minSet g) (n : ℕ) : dist x ((g ^ n) x) = (n : ℝ) * translationLength g := by
  set τ := translationLength g
  have hτ : 0 ≤ τ := translationLength_nonneg g
  have h1 : dist x (g x) = τ := hx
  have h2 : dist x (g (g x)) = 2 * τ := by
    set m := TauCeti.catZeroGeodesic x (g x) (1 / 2)
    have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hxm : dist x m = τ / 2 := by
      linarith [(TauCeti.isGeodesicSegment_catZeroGeodesic x (g x)).dist_source_apply hmid, h1]
    have hmgx : dist m (g x) = τ / 2 := by
      linarith [(TauCeti.isGeodesicSegment_catZeroGeodesic x (g x)).dist_apply_target hmid, h1]
    have hgx_gm : dist (g x) (g m) = τ / 2 := by rw [g.dist_eq, hxm]
    have hmgm : dist m (g m) = τ := le_antisymm
      ((dist_triangle m (g x) (g m)).trans_eq (by linarith)) (translationLength_le_dist g m)
    have hcn1 := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := m) (y := g m) (m := g x)
      (by linarith) (by linarith) x
    rw [h1, hxm, hmgm] at hcn1
    have hx_gm : dist x (g m) = 3 / 2 * τ := by
      have htri := dist_triangle x (g x) (g m)
      nlinarith [dist_nonneg (x := x) (y := g m)]
    have hgx_ggx : dist (g x) (g (g x)) = τ := by rw [g.dist_eq, h1]
    have hgm_ggx : dist (g m) (g (g x)) = τ / 2 := by rw [g.dist_eq, hmgx]
    have hcn2 := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := g x) (y := g (g x))
      (m := g m) (by linarith) (by linarith) x
    rw [hx_gm, h1, hgx_ggx] at hcn2
    have htri := dist_triangle x (g x) (g (g x)); rw [g.dist_eq, h1] at htri
    nlinarith [dist_nonneg (x := x) (y := g (g x))]
  have hstep : ∀ k : ℕ, dist x ((g ^ k) x) = (k : ℝ) * τ ∧
      dist x ((g ^ (k + 1)) x) = ((k + 1 : ℕ) : ℝ) * τ := fun k ↦ by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hmid1 : dist ((g ^ k) x) ((g ^ (k + 1)) x) = τ := by
        rw [pow_succ, IsometryEquiv.coe_mul, Function.comp_apply, (g ^ k).dist_eq, h1]
      have hmid2 : dist ((g ^ (k + 1)) x) ((g ^ (k + 2)) x) = τ := by
        rw [show g ^ (k + 2) = g ^ (k + 1) * g from pow_succ g (k + 1), IsometryEquiv.coe_mul,
          Function.comp_apply, (g ^ (k + 1)).dist_eq, h1]
      have hspan : dist ((g ^ k) x) ((g ^ (k + 2)) x) = 2 * τ := by
        rw [pow_add, IsometryEquiv.coe_mul, Function.comp_apply, (g ^ k).dist_eq, pow_two,
          IsometryEquiv.coe_mul, Function.comp_apply, h2]
      have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := (g ^ k) x)
        (y := (g ^ (k + 2)) x) (m := (g ^ (k + 1)) x) (by linarith) (by linarith) x
      rw [ih.1, ih.2, hspan] at hcn
      have htri := dist_triangle x ((g ^ (k + 1)) x) ((g ^ (k + 2)) x)
      rw [ih.2, hmid2] at htri
      push_cast at hcn htri ⊢
      nlinarith [dist_nonneg (x := x) (y := (g ^ (k + 2)) x)]
  exact (hstep n).1

/-- Every point $x \in \mathrm{Min}(g)$ of a hyperbolic isometry $g$ lies on an axis $\gamma$ of
$g$ with $\gamma(0) = x$. -/
theorem exists_isAxis_of_mem_minSet [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X}
    (hpos : 0 < translationLength g) {x : X} (hx : x ∈ minSet g) :
    ∃ γ : ℝ → X, IsAxis g γ ∧ γ 0 = x := by
  set τ := translationLength g
  let γ : ℝ → X := fun t ↦
    (g ^ ⌊t / τ⌋) (TauCeti.catZeroGeodesic x (g x) (Int.fract (t / τ)))
  have hγ0 : γ 0 = x := by simp [γ, zero_div, TauCeti.catZeroGeodesic_zero]
  have hγ_g (t : ℝ) : g (γ t) = γ (t + τ) := by
    have hdiv : (t + τ) / τ = t / τ + 1 := by field_simp [hpos.ne']
    simp only [γ, hdiv, Int.floor_add_one, Int.fract_add_one, add_comm ⌊t / τ⌋ 1, zpow_one_add,
      IsometryEquiv.coe_mul, Function.comp_apply]
  have hγ_zpow (k : ℤ) (t : ℝ) : (g ^ k) (γ t) = γ (t + (k : ℝ) * τ) := by
    have hdiv : (t + (k : ℝ) * τ) / τ = t / τ + k := by field_simp [hpos.ne']
    simp only [γ, hdiv, Int.floor_add_intCast, Int.fract_add_intCast, add_comm ⌊t / τ⌋ k,
      zpow_add, IsometryEquiv.coe_mul, Function.comp_apply]
  have hγ_le : ∀ {a b : ℝ}, a ≤ b → dist (γ a) (γ b) ≤ b - a := by
    have hstep (k : ℤ) {u v : ℝ} (hu : (k : ℝ) * τ ≤ u) (huv : u ≤ v)
        (hv : v ≤ ((k + 1 : ℤ) : ℝ) * τ) : dist (γ u) (γ v) ≤ v - u := by
      have hu' : 0 ≤ u - (k : ℝ) * τ := sub_nonneg.2 hu
      have hv' : v - (k : ℝ) * τ ≤ τ := by push_cast at hv; linarith
      rw [show γ u = (g ^ k) (γ (u - (k : ℝ) * τ)) by rw [hγ_zpow, sub_add_cancel],
        show γ v = (g ^ k) (γ (v - (k : ℝ) * τ)) by rw [hγ_zpow, sub_add_cancel],
        (g ^ k).dist_eq]
      set s₁ := u - (k : ℝ) * τ; set s₂ := v - (k : ℝ) * τ
      have hs12_le : s₁ ≤ s₂ := sub_le_sub_right huv _
      have hseg := TauCeti.isGeodesicSegment_catZeroGeodesic x (g x)
      have hγ_eval {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < τ) :
          γ s = TauCeti.catZeroGeodesic x (g x) (s / τ) := by
        have hfl : ⌊s / τ⌋ = 0 :=
          Int.floor_eq_zero_iff.2 ⟨div_nonneg hs0 hpos.le, (div_lt_one hpos).2 hs1⟩
        simp only [γ, hfl, zpow_zero, IsometryEquiv.coe_one, id_eq, Int.fract, Int.cast_zero,
          sub_zero]
      rcases hv'.eq_or_lt with hv_eq | hv_lt
      · have hγs₂ : γ s₂ = g x := by
          rw [hv_eq]; simp only [γ, div_self hpos.ne', Int.floor_one, Int.fract_one,
            TauCeti.catZeroGeodesic_zero, zpow_one]
        rcases (hs12_le.trans_eq hv_eq).eq_or_lt with hs1_eq | hs1_lt
        · rw [hs1_eq.trans hv_eq.symm, dist_self]; linarith
        · rw [hγ_eval hu' hs1_lt, hγs₂,
            hseg.dist_apply_target ⟨div_nonneg hu' hpos.le, ((div_lt_one hpos).2 hs1_lt).le⟩,
            mem_minSet_iff.1 hx]
          have : (1 - s₁ / τ) * τ = v - u := by
            have : s₁ + (v - u) = τ := by simp only [s₁, s₂] at hv_eq ⊢; linarith
            field_simp [hpos.ne']; linarith
          linarith
      · rw [hγ_eval hu' (hs12_le.trans_lt hv_lt), hγ_eval (hu'.trans hs12_le) hv_lt,
          hseg.dist_eq _ ⟨div_nonneg hu' hpos.le, ((div_lt_one hpos).2 (hs12_le.trans_lt hv_lt)).le⟩
            _ ⟨div_nonneg (hu'.trans hs12_le) hpos.le, ((div_lt_one hpos).2 hv_lt).le⟩,
          mem_minSet_iff.1 hx,
          abs_of_nonpos (sub_nonpos.2 (div_le_div_of_nonneg_right hs12_le hpos.le))]
        have : -(s₁ / τ - s₂ / τ) * τ = v - u := by simp only [s₁, s₂]; field_simp [hpos.ne']; ring
        linarith
    intro a b hab
    set ka := ⌊a / τ⌋; set kb := ⌊b / τ⌋
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2
      (Int.floor_mono (div_le_div_of_nonneg_right hab hpos.le)))
    have hkb : kb = ka + m := by omega
    have hind : ∀ n : ℕ, ∀ u v : ℝ, (ka : ℝ) * τ ≤ u → u ≤ v →
        v ≤ ((ka + n + 1 : ℤ) : ℝ) * τ → dist (γ u) (γ v) ≤ v - u := fun n ↦ by
      induction n with
      | zero => intro u v hu huv hv; exact hstep ka hu huv (by simpa using hv)
      | succ n ih =>
        intro u v hu huv hv
        set mid := ((ka + n + 1 : ℤ) : ℝ) * τ
        by_cases hvm : v ≤ mid
        · exact ih u v hu huv hvm
        · push Not at hvm
          have hv' : v ≤ (((ka + n + 1) + 1 : ℤ) : ℝ) * τ := by
            have : (ka + ↑(n + 1) + 1 : ℤ) = (ka + n + 1) + 1 := by omega
            rwa [← this]
          by_cases hum : u ≤ mid
          · linarith [ih u mid hu hum le_rfl, hstep (ka + n + 1) le_rfl hvm.le hv',
              dist_triangle (γ u) (γ mid) (γ v)]
          · push Not at hum; exact hstep (ka + n + 1) hum.le huv hv'
    refine hind m a b ((le_div_iff₀ hpos).1 (Int.floor_le (a / τ))) hab ?_
    rw [← hkb]
    exact_mod_cast (div_le_iff₀ hpos).1 (Int.lt_floor_add_one (b / τ)).le
  refine ⟨γ, ⟨isIsometricLine_iff.2 fun s t ↦ ?_, hγ_g⟩, hγ0⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
  set k := ⌊s / τ⌋; set s' := s - (k : ℝ) * τ; set t' := t - (k : ℝ) * τ
  have hs' : 0 ≤ s' := sub_nonneg.2 ((le_div_iff₀ hpos).1 (Int.floor_le (s / τ)))
  have hst' : s' ≤ t' := sub_le_sub_right hst _
  rw [show γ s = (g ^ k) (γ s') by rw [hγ_zpow, sub_add_cancel],
    show γ t = (g ^ k) (γ t') by rw [hγ_zpow, sub_add_cancel], (g ^ k).dist_eq]
  obtain ⟨N, hN⟩ := exists_nat_ge (t' / τ)
  have htN : t' ≤ (N : ℝ) * τ := (div_le_iff₀ hpos).1 hN
  have h0N : dist (γ 0) (γ ((N : ℝ) * τ)) = (N : ℝ) * τ := by
    have hγN : γ ((N : ℝ) * τ) = (g ^ N) x := by
      simpa [hγ0] using (hγ_zpow (N : ℤ) 0).symm
    rw [hγ0, hγN, dist_pow_of_mem_minSet hx N]
  have htri := dist_triangle4 (γ 0) (γ s') (γ t') (γ ((N : ℝ) * τ))
  rw [abs_of_nonpos (sub_nonpos.2 hst)]
  have : -(s - t) = t' - s' := by simp only [s', t']; ring
  linarith [hγ_le hs', hγ_le hst', hγ_le htN]

/-- Characterization of hyperbolic isometries of a $\mathrm{CAT}(0)$ metric space via existence of
an axis. -/
theorem isHyperbolic_iff_exists_isAxis [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X} :
    IsHyperbolic g ↔ 0 < translationLength g ∧ ∃ γ : ℝ → X, IsAxis g γ := by
  constructor
  · rintro ⟨⟨x, hx⟩, hpos⟩
    obtain ⟨γ, hγ, -⟩ := exists_isAxis_of_mem_minSet hpos hx; exact ⟨hpos, γ, hγ⟩
  · rintro ⟨hpos, γ, hγ⟩; exact ⟨⟨γ 0, hγ.mem_minSet 0⟩, hpos⟩

/-- For any semisimple isometry $g$ of a $\mathrm{CAT}(0)$ metric space and $n \in \mathbb{Z}$,
$\tau(g^n) = |n| \cdot \tau(g)$. -/
theorem translationLength_zpow_of_isSemisimple [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X}
    (hg : IsSemisimple g) (n : ℤ) :
    translationLength (g ^ n) = |(n : ℝ)| * translationLength g := by
  refine le_antisymm (translationLength_zpow_le g n) ?_
  rcases hg.isElliptic_or_isHyperbolic with hell | hhyp
  · rw [hell.translationLength_eq_zero, mul_zero]; exact translationLength_nonneg _
  · obtain ⟨x₀, hx₀⟩ := hhyp.1; have : Nonempty X := ⟨x₀⟩
    obtain ⟨γ, hγ, -⟩ := exists_isAxis_of_mem_minSet hhyp.2 hx₀
    have hb_nat (k : ℕ) (z : X) :
        busemannPos γ ((g ^ k) z) = busemannPos γ z - (k : ℝ) * translationLength g := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, hγ.busemannPos_apply, ih]
        push_cast; ring
    have hb (m : ℤ) (z : X) :
        busemannPos γ ((g ^ m) z) = busemannPos γ z - (m : ℝ) * translationLength g := by
      cases m with
      | ofNat k => simpa using hb_nat k z
      | negSucc k =>
        rw [zpow_negSucc]
        have h := hb_nat (k + 1) ((g ^ (k + 1))⁻¹ z)
        change busemannPos γ ((g ^ (k + 1)) ((g ^ (k + 1)).symm z)) = _ at h
        rw [(g ^ (k + 1)).apply_symm_apply] at h
        rw [Int.cast_negSucc]; push_cast at h ⊢; linarith
    refine le_translationLength fun y ↦ ?_
    have hlip := abs_busemannRay_sub_le hγ.1.isIsometricRay y ((g ^ n) y)
    rw [← busemannPos_def, ← busemannPos_def, hb n y, sub_sub_cancel, abs_mul,
      abs_of_nonneg (translationLength_nonneg g)] at hlip
    exact hlip

/-- For a semisimple isometry $g$ of a $\mathrm{CAT}(0)$ metric space,
$\mathrm{Min}(g) \subseteq \mathrm{Min}(g^n)$ for every $n \in \mathbb{Z}$. -/
theorem minSet_subset_minSet_zpow [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X}
    (hg : IsSemisimple g) (n : ℤ) : minSet g ⊆ minSet (g ^ n) := by
  intro x hx
  rw [mem_minSet_iff, translationLength_zpow_of_isSemisimple hg n]
  cases n with
  | ofNat k =>
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using dist_pow_of_mem_minSet hx k
  | negSucc k =>
    rw [zpow_negSucc, dist_apply_inv, dist_pow_of_mem_minSet hx (k + 1), Int.cast_negSucc,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]

/-! ### 2. Metrically Proper and Cocompact Isometric Actions -/

/-- A subgroup $\Gamma \le \mathrm{Isom}(X)$ acts **metrically properly** (discretely) if every
sublevel set $\{ g \in \Gamma \mid d(x, g(x)) \le r \}$ is finite. -/
def IsMetricProperAction (Γ : Subgroup (X ≃ᵢ X)) : Prop :=
  ∀ (x : X) (r : ℝ), {g : X ≃ᵢ X | g ∈ Γ ∧ dist x (g x) ≤ r}.Finite

theorem isMetricProperAction_def (Γ : Subgroup (X ≃ᵢ X)) :
    IsMetricProperAction Γ =
      (∀ (x : X) (r : ℝ), {g : X ≃ᵢ X | g ∈ Γ ∧ dist x (g x) ≤ r}.Finite) := (rfl)

@[grind =] theorem isMetricProperAction_iff {Γ : Subgroup (X ≃ᵢ X)} :
    IsMetricProperAction Γ ↔
      ∀ (x : X) (r : ℝ), {g : X ≃ᵢ X | g ∈ Γ ∧ dist x (g x) ≤ r}.Finite := Iff.rfl

/-- A subgroup $\Gamma \le \mathrm{Isom}(X)$ acts **cocompactly** if there exists $D \ge 0$ such
that every $\Gamma$-orbit is $D$-dense in $X$. -/
def IsCocompactAction (Γ : Subgroup (X ≃ᵢ X)) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, ∃ g ∈ Γ, dist (g x) y ≤ D

theorem isCocompactAction_def (Γ : Subgroup (X ≃ᵢ X)) :
    IsCocompactAction Γ = (∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, ∃ g ∈ Γ, dist (g x) y ≤ D) := (rfl)

@[grind =] theorem isCocompactAction_iff {Γ : Subgroup (X ≃ᵢ X)} :
    IsCocompactAction Γ ↔ ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, ∃ g ∈ Γ, dist (g x) y ≤ D := Iff.rfl

/-- Every subgroup of a metrically proper action is metrically proper. -/
theorem IsMetricProperAction.mono {Γ₁ Γ₂ : Subgroup (X ≃ᵢ X)} (h : Γ₁ ≤ Γ₂)
    (h₂ : IsMetricProperAction Γ₂) : IsMetricProperAction Γ₁ :=
  fun x r ↦ (h₂ x r).subset fun _ hg ↦ ⟨h hg.1, hg.2⟩

/-- **Cocompactness implies semisimplicity** (Bridson–Haefliger II.6.10(2)): if $\Gamma$ acts
metrically properly and cocompactly by isometries on a nonempty proper metric space $X$, then every
$g \in \Gamma$ is semisimple. -/
theorem IsCocompactAction.isSemisimple_of_mem [ProperSpace X] [Nonempty X]
    {Γ : Subgroup (X ≃ᵢ X)} (hprop : IsMetricProperAction Γ) (hco : IsCocompactAction Γ)
    {g : X ≃ᵢ X} (hg : g ∈ Γ) : IsSemisimple g := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨D, hD, hcov⟩ := hco; set τ := translationLength g
  have hchoose (n : ℕ) : ∃ y : X, dist y (g y) < τ + 1 / ((n : ℝ) + 1) := by
    have hne : (range fun y : X ↦ dist y (g y)).Nonempty := ⟨dist x₀ (g x₀), x₀, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (csInf_lt_iff (bddBelow_range_dist_apply g) hne).1
      (lt_add_of_pos_right τ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨y, hy⟩
  choose y hy using hchoose
  choose h hhΓ hhy using fun n ↦ hcov (y n) x₀
  let z : ℕ → X := fun n ↦ h n (y n)
  let k : ℕ → X ≃ᵢ X := fun n ↦ h n * g * (h n)⁻¹
  let S : Set (X ≃ᵢ X) := {a : X ≃ᵢ X | a ∈ Γ ∧ dist x₀ (a x₀) ≤ 2 * D + τ + 1}
  have hk_mem (n : ℕ) : k n ∈ S := by
    refine ⟨Γ.mul_mem (Γ.mul_mem (hhΓ n) hg) (Γ.inv_mem (hhΓ n)), ?_⟩
    have hzk : dist (z n) ((k n) (z n)) = dist (y n) (g (y n)) := by
      change dist (h n (y n)) (h n (g ((h n).symm (h n (y n))))) = _
      rw [(h n).symm_apply_apply, (h n).dist_eq]
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have ht1 := dist_triangle x₀ (z n) ((k n) (z n))
    have ht2 := dist_triangle x₀ ((k n) (z n)) ((k n) x₀)
    have hkx : dist ((k n) (z n)) ((k n) x₀) = dist (z n) x₀ := (k n).dist_eq _ _
    rw [dist_comm x₀ (z n)] at ht1; linarith [hhy n, hy n]
  have : Finite S := (hprop x₀ (2 * D + τ + 1)).to_subtype
  obtain ⟨⟨a, _⟩, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨k n, hk_mem n⟩ : S))
  have hinf_set : {n : ℕ | k n = a}.Infinite :=
    (Set.infinite_coe_iff.1 hinf).mono fun _ hn ↦ congrArg Subtype.val hn
  obtain ⟨n₀, hn₀⟩ := hinf_set.nonempty
  let φ : ℕ → ℕ := Nat.rec n₀ fun _ prev ↦ (hinf_set.exists_gt prev).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    (hinf_set.exists_gt (φ j)).choose_spec.2
  have hφ_eq (j : ℕ) : k (φ j) = a := by
    cases j with
    | zero => exact hn₀
    | succ j => exact (hinf_set.exists_gt (φ j)).choose_spec.1
  obtain ⟨w, -, ψ, hψ_mono, hψ_lim⟩ := (isCompact_closedBall x₀ D).tendsto_subseq
    (fun j ↦ mem_closedBall.2 (hhy (φ j)))
  have hdist_lim : Tendsto (fun j ↦ dist (z (φ (ψ j))) (a (z (φ (ψ j))))) atTop
      (𝓝 (dist w (a w))) :=
    ((continuous_id.dist a.continuous).tendsto w).comp hψ_lim
  have hdist_eq (j : ℕ) : dist (z (φ (ψ j))) (a (z (φ (ψ j)))) =
      dist (y (φ (ψ j))) (g (y (φ (ψ j)))) := by
    rw [← hφ_eq (ψ j)]
    change dist (h (φ (ψ j)) (y (φ (ψ j))))
      (h (φ (ψ j)) (g ((h (φ (ψ j))).symm (h (φ (ψ j)) (y (φ (ψ j))))))) = _
    rw [(h (φ (ψ j))).symm_apply_apply, (h (φ (ψ j))).dist_eq]
  have hτ_lim : Tendsto (fun j ↦ dist (z (φ (ψ j))) (a (z (φ (ψ j))))) atTop (𝓝 τ) := by
    simp_rw [hdist_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun j ↦ translationLength_le_dist g _) (fun j ↦ (hy (φ (ψ j))).le)
    have htop := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    simpa only [Function.comp_apply, add_zero] using (tendsto_const_nhds (x := τ)).add htop
  have hwa : dist w (a w) = τ := tendsto_nhds_unique hdist_lim hτ_lim
  refine ⟨(h n₀)⁻¹ w, ?_⟩; rw [mem_minSet_iff]
  have hdist_w := (h n₀).dist_eq ((h n₀)⁻¹ w) (g ((h n₀)⁻¹ w))
  change dist (h n₀ ((h n₀).symm w)) (h n₀ (g ((h n₀).symm w))) = _ at hdist_w
  rw [(h n₀).apply_symm_apply] at hdist_w; rw [← hdist_w]
  have hwa' : dist w ((h n₀ * g * (h n₀)⁻¹) w) = τ := by
    rw [show h n₀ * g * (h n₀)⁻¹ = a from hn₀]; exact hwa
  exact hwa'

/-! ### 3. The $\mathrm{CAT}(0)$ Minimality Lemma -/

/-- **$\mathrm{CAT}(0)$ Minimality Lemma** (`[CM09b, Lemma 3.13]`): in a complete $\mathrm{CAT}(0)$
metric space with geodesic ray extension admitting a cocompact isometric action of $\Gamma$, every
nonempty closed geodesically convex $\Gamma$-invariant subset equals `Set.univ`. -/
theorem eq_univ_of_isCocompactAction_of_isGeodesicallyConvex [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {Γ : Subgroup (X ≃ᵢ X)}
    (hco : IsCocompactAction Γ) {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (hC_inv : ∀ g ∈ Γ, ∀ x ∈ C, g x ∈ C) :
    C = univ := by
  by_contra hne
  obtain ⟨q, -, hqC⟩ := Set.exists_of_ssubset (ssubset_univ_iff.2 hne)
  obtain ⟨D, hD, hcov⟩ := hco; have ⟨c₀, hc₀⟩ := hC_ne
  set x := catZeroProj hC_ne hC_closed.isComplete hC_conv q
  have hxC : x ∈ C := catZeroProj_mem hC_ne hC_closed.isComplete hC_conv q
  have hxq : x ≠ q := fun h ↦ hqC (h ▸ hxC)
  obtain ⟨γ, hγ_dist, hγ0, hγq⟩ := hasGeodesicRayExtension_iff.1 hray hxq
  set t₀ := dist x q; have ht₀ : 0 < t₀ := dist_pos.2 hxq
  set T := max t₀ (D + 1); have hT_pos : 0 < T := ht₀.trans_le (le_max_left _ _)
  set z := γ T; obtain ⟨g, hgΓ, hgz⟩ := hcov c₀ z
  set α := t₀ / T; have hα_pos : 0 < α := div_pos ht₀ hT_pos
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα_pos.le, (div_le_one hT_pos).2 (le_max_left _ _)⟩
  have hdxz : dist x z = T := by
    rw [← hγ0, hγ_dist 0 T le_rfl hT_pos.le, zero_sub, abs_neg, abs_of_pos hT_pos]
  have hseg : TauCeti.IsGeodesicSegment (fun u ↦ γ (u * T)) x z :=
    ⟨by simp [hγ0], by simp [z], fun u hu v hv ↦ by
      rw [hγ_dist _ _ (mul_nonneg hu.1 hT_pos.le) (mul_nonneg hv.1 hT_pos.le), ← sub_mul,
        abs_mul, abs_of_pos hT_pos, hdxz]⟩
  have hcat := hseg.dist_sq_le (g c₀) hα
  rw [show γ (α * T) = q by rw [div_mul_cancel₀ _ hT_pos.ne', hγq], hdxz,
    dist_comm (g c₀) q, dist_comm (g c₀) x, dist_comm (g c₀) z] at hcat
  have hproj := dist_catZeroProj_sq_add_dist_sq_le hC_ne hC_closed.isComplete hC_conv q
    (hC_inv g hgΓ c₀ hc₀)
  rw [show catZeroProj hC_ne hC_closed.isComplete hC_conv q = x from rfl,
    show dist q x = α * T by rw [dist_comm, div_mul_cancel₀ _ hT_pos.ne']] at hproj
  have hsum := le_of_mul_le_mul_left (by nlinarith [hα.2] :
    α * (T ^ 2 + dist x (g c₀) ^ 2) ≤ α * dist z (g c₀) ^ 2) hα_pos
  have hTz : T ≤ dist z (g c₀) := by
    nlinarith [sq_nonneg (dist x (g c₀)), dist_nonneg (x := z) (y := g c₀)]
  rw [dist_comm] at hgz; linarith [le_max_right t₀ (D + 1)]

/-! ### 4. Flat Strip Theorem and Parallel Lines Splitting -/

/-- Two isometric lines $\gamma_1, \gamma_2 : \mathbb{R} \to X$ are **parallel** if their pointwise
distance $t \mapsto d(\gamma_1(t), \gamma_2(t))$ is uniformly bounded on $\mathbb{R}$. -/
def AreParallelLines (γ₁ γ₂ : ℝ → X) : Prop :=
  IsIsometricLine γ₁ ∧ IsIsometricLine γ₂ ∧ ∃ C : ℝ, ∀ t : ℝ, dist (γ₁ t) (γ₂ t) ≤ C

/-- Definitional equality for `Metric.AreParallelLines`. -/
theorem areParallelLines_def (γ₁ γ₂ : ℝ → X) :
    AreParallelLines γ₁ γ₂ =
      (IsIsometricLine γ₁ ∧ IsIsometricLine γ₂ ∧ ∃ C : ℝ, ∀ t : ℝ, dist (γ₁ t) (γ₂ t) ≤ C) := (rfl)

/-- Logical characterization of `Metric.AreParallelLines`. -/
@[grind =]
theorem areParallelLines_iff {γ₁ γ₂ : ℝ → X} :
    AreParallelLines γ₁ γ₂ ↔
      IsIsometricLine γ₁ ∧ IsIsometricLine γ₂ ∧ ∃ C : ℝ, ∀ t : ℝ, dist (γ₁ t) (γ₂ t) ≤ C :=
  Iff.rfl

/-- Every isometric line is parallel to itself. -/
theorem IsIsometricLine.areParallelLines_self {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    AreParallelLines γ γ := ⟨hγ, hγ, 0, fun t ↦ by simp⟩

/-- Parallelism of isometric lines is symmetric. -/
theorem AreParallelLines.symm {γ₁ γ₂ : ℝ → X} (h : AreParallelLines γ₁ γ₂) :
    AreParallelLines γ₂ γ₁ :=
  ⟨h.2.1, h.1, h.2.2.choose, fun t ↦ by rw [dist_comm]; exact h.2.2.choose_spec t⟩

/-- Parallelism of isometric lines is transitive. -/
theorem AreParallelLines.trans {γ₁ γ₂ γ₃ : ℝ → X} (h₁₂ : AreParallelLines γ₁ γ₂)
    (h₂₃ : AreParallelLines γ₂ γ₃) : AreParallelLines γ₁ γ₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.choose + h₂₃.2.2.choose, fun t ↦
    (dist_triangle _ (γ₂ t) _).trans (add_le_add (h₁₂.2.2.choose_spec t) (h₂₃.2.2.choose_spec t))⟩

/-- Shifting the parameter of a parallel line produces a parallel line. -/
theorem AreParallelLines.shift_right {γ₁ γ₂ : ℝ → X} (h : AreParallelLines γ₁ γ₂) (u : ℝ) :
    AreParallelLines γ₁ (fun t ↦ γ₂ (t + u)) := by
  refine ⟨h.1, isIsometricLine_iff.2 fun s t ↦ by
    rw [isIsometricLine_iff.1 h.2.1]; congr 1; ring, h.2.2.choose + |u|, fun t ↦ ?_⟩
  have htri := dist_triangle (γ₁ t) (γ₂ t) (γ₂ (t + u))
  rw [isIsometricLine_iff.1 h.2.1, show t - (t + u) = -u by ring, abs_neg] at htri
  linarith [h.2.2.choose_spec t]

/-- In a $\mathrm{CAT}(0)$ space, the pointwise distance between parallel lines is constant. -/
theorem AreParallelLines.dist_eq_const [TauCeti.IsCATZeroSpace X] {γ₁ γ₂ : ℝ → X}
    (h : AreParallelLines γ₁ γ₂) (s t : ℝ) : dist (γ₁ s) (γ₂ s) = dist (γ₁ t) (γ₂ t) := by
  refine eq_of_convexOn_univ_of_bddAbove (f := fun r ↦ dist (γ₁ r) (γ₂ r)) ⟨convex_univ, ?_⟩
    h.2.2.choose_spec s t
  intro a _ b _ α β hα hβ hαβ
  have hle := (h.1.isGeodesicSegment_comp_lineMap a b).dist_le_add
    (h.2.1.isGeodesicSegment_comp_lineMap a b) ⟨hβ, by linarith⟩
  have harg : AffineMap.lineMap a b β = α * a + β * b := by
    rw [AffineMap.lineMap_apply_ring', show α = 1 - β by linarith]; ring
  rw [harg, show 1 - β = α by linarith] at hle; simpa only [smul_eq_mul] using hle

private lemma exists_shift_dist_sq_eq [TauCeti.IsCATZeroSpace X] {γ₁ γ₂ : ℝ → X}
    (h : AreParallelLines γ₁ γ₂) :
    ∃ s₀ : ℝ, ∀ s t : ℝ,
      dist (γ₁ s) (γ₂ (t + s₀)) ^ 2 = dist (γ₁ 0) (γ₂ s₀) ^ 2 + (s - t) ^ 2 := by
  set R := 2 * dist (γ₁ 0) (γ₂ 0)
  have hcont : Continuous (fun u : ℝ ↦ dist (γ₁ 0) (γ₂ u)) :=
    continuous_const.dist (isIsometricLine_iff_isometry.1 h.2.1).continuous
  obtain ⟨s₀, -, hs₀_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    (nonempty_Icc.2 (by linarith [dist_nonneg (x := γ₁ 0) (y := γ₂ 0)])) hcont.continuousOn
  have hs₀_global (u : ℝ) : dist (γ₁ 0) (γ₂ s₀) ≤ dist (γ₁ 0) (γ₂ u) := by
    by_cases hu : u ∈ Icc (-R) R
    · exact hs₀_min hu
    · have hmin0 : dist (γ₁ 0) (γ₂ s₀) ≤ dist (γ₁ 0) (γ₂ 0) :=
        hs₀_min ⟨by linarith [dist_nonneg (x := γ₁ 0) (y := γ₂ 0)], by positivity⟩
      have htri := dist_triangle_left (γ₂ 0) (γ₂ u) (γ₁ 0)
      rw [isIsometricLine_iff.1 h.2.1, zero_sub, abs_neg] at htri
      have habs : R < |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hlt | hgt
        · rw [abs_of_neg (by linarith [dist_nonneg (x := γ₁ 0) (y := γ₂ 0)])]; linarith
        · rw [abs_of_pos (by linarith [dist_nonneg (x := γ₁ 0) (y := γ₂ 0)])]; linarith
      linarith
  let γ₂' : ℝ → X := fun t ↦ γ₂ (t + s₀)
  have hpar' : AreParallelLines γ₁ γ₂' := h.shift_right s₀
  set d := dist (γ₁ 0) (γ₂' 0)
  have hlow (u : ℝ) : d ^ 2 + u ^ 2 ≤ dist (γ₁ 0) (γ₂' u) ^ 2 := by
    have hseg := hpar'.2.1.isGeodesicSegment_comp_lineMap 0 u
    refine add_le_of_Ioo_linear (sq_nonneg u) fun θ hθ ↦ ?_
    have hcmp := hseg.dist_sq_le (γ₁ 0) ⟨hθ.1.le, hθ.2.le⟩
    have hmin_θ : d ^ 2 ≤ dist (γ₁ 0) (γ₂' (AffineMap.lineMap 0 u θ)) ^ 2 := by
      have hle : d ≤ dist (γ₁ 0) (γ₂' (AffineMap.lineMap 0 u θ)) := by
        simpa [d, γ₂'] using hs₀_global (AffineMap.lineMap 0 u θ + s₀)
      nlinarith [dist_nonneg (x := γ₁ 0) (y := γ₂' 0)]
    have hdu : dist (γ₂' 0) (γ₂' u) ^ 2 = u ^ 2 := by
      rw [isIsometricLine_iff.1 hpar'.2.1, zero_sub, abs_neg, sq_abs]
    rw [hdu] at hcmp
    exact le_of_mul_le_mul_left (by linarith :
      θ * (d ^ 2 + (1 - θ) * u ^ 2) ≤ θ * dist (γ₁ 0) (γ₂' u) ^ 2) hθ.1
  have hquad (u : ℝ) : dist (γ₁ 0) (γ₂' u) ^ 2 = d ^ 2 + u ^ 2 := by
    have hr := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le (γ₁ 0) (γ₁ u) (γ₂' 0) (γ₂' u)
    have h1u : dist (γ₁ 0) (γ₁ u) ^ 2 = u ^ 2 := by
      rw [isIsometricLine_iff.1 h.1, zero_sub, abs_neg, sq_abs]
    have h2u : dist (γ₂' 0) (γ₂' u) ^ 2 = u ^ 2 := by
      rw [isIsometricLine_iff.1 hpar'.2.1, zero_sub, abs_neg, sq_abs]
    have hneg : dist (γ₁ u) (γ₂' 0) = dist (γ₁ 0) (γ₂' (-u)) := by
      simpa only [add_neg_cancel, zero_add] using (hpar'.shift_right (-u)).dist_eq_const u 0
    rw [h1u, h2u, hpar'.dist_eq_const u 0, hneg] at hr
    linarith [hlow u, hlow (-u), show (-u) ^ 2 = u ^ 2 by ring]
  refine ⟨s₀, fun s t ↦ ?_⟩
  have hsh := (hpar'.shift_right (t - s)).dist_eq_const s 0
  simp only [add_sub_cancel, zero_add] at hsh
  rw [show γ₂ (t + s₀) = γ₂' t from rfl, hsh, hquad (t - s),
    show dist (γ₁ 0) (γ₂ s₀) = d from by simp [d, γ₂']]
  ring

/-- **Flat Strip Theorem** (Bridson–Haefliger II.2.13): any two parallel isometric lines
$\gamma_1, \gamma_2$ in a $\mathrm{CAT}(0)$ metric space bound an isometric flat strip
$[0, d] \times_{\ell^2} \mathbb{R} \to X$. -/
theorem AreParallelLines.exists_flatStrip [TauCeti.IsCATZeroSpace X] {γ₁ γ₂ : ℝ → X}
    (h : AreParallelLines γ₁ γ₂) :
    ∃ (d s₀ : ℝ) (hd : 0 ≤ d) (Φ : WithLp 2 (Icc (0 : ℝ) d × ℝ) → X),
      Isometry Φ ∧
      (∀ t : ℝ, Φ (WithLp.toLp 2 (⟨0, left_mem_Icc.2 hd⟩, t)) = γ₁ t) ∧
      (∀ t : ℝ, Φ (WithLp.toLp 2 (⟨d, right_mem_Icc.2 hd⟩, t)) = γ₂ (t + s₀)) := by
  obtain ⟨s₀, hpyth⟩ := exists_shift_dist_sq_eq h
  set d := dist (γ₁ 0) (γ₂ s₀); have hd : 0 ≤ d := dist_nonneg
  let γ₂' : ℝ → X := fun t ↦ γ₂ (t + s₀)
  rcases hd.eq_or_lt with hd0 | hdpos
  · refine ⟨d, s₀, hd, fun p ↦ γ₁ p.snd, Isometry.of_dist_eq fun p q ↦ ?_, fun _ ↦ rfl, fun t ↦ ?_⟩
    · have hpr : p.fst = q.fst := Subtype.ext (by linarith [p.fst.2.1, p.fst.2.2, q.fst.2.1,
        q.fst.2.2])
      have hsq : dist p q ^ 2 = (p.snd - q.snd) ^ 2 := by
        rw [PaperLib.WithLp.prod_dist_sq_eq, hpr, dist_self, zero_pow two_ne_zero, zero_add,
          Real.dist_eq, sq_abs]
      have hline : dist (γ₁ p.snd) (γ₁ q.snd) ^ 2 = (p.snd - q.snd) ^ 2 := by
        rw [isIsometricLine_iff.1 h.1, sq_abs]
      nlinarith [dist_nonneg (x := γ₁ p.snd) (y := γ₁ q.snd), dist_nonneg (x := p) (y := q)]
    · have h0 := hpyth t t
      rw [← hd0, sub_self, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff, dist_eq_zero] at h0
      exact h0
  · let Φ : WithLp 2 (Icc (0 : ℝ) d × ℝ) → X :=
      fun p ↦ TauCeti.catZeroGeodesic (γ₁ p.snd) (γ₂' p.snd) ((p.fst : ℝ) / d)
    have hΦ0 (t : ℝ) : Φ (WithLp.toLp 2 (⟨0, left_mem_Icc.2 hd⟩, t)) = γ₁ t := by simp [Φ]
    have hΦd (t : ℝ) : Φ (WithLp.toLp 2 (⟨d, right_mem_Icc.2 hd⟩, t)) = γ₂ (t + s₀) := by
      simp [Φ, div_self hdpos.ne', γ₂']
    have hle (p q : WithLp 2 (Icc (0 : ℝ) d × ℝ)) : dist (Φ p) (Φ q) ≤ dist p q := by
      set r₁ : ℝ := (p.fst : ℝ); set t₁ : ℝ := p.snd
      set r₂ : ℝ := (q.fst : ℝ); set t₂ : ℝ := q.snd
      set u₁ := r₁ / d; set u₂ := r₂ / d
      have hu₁ : u₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg p.fst.2.1 hd, (div_le_one hdpos).2 p.fst.2.2⟩
      have hu₂ : u₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg q.fst.2.1 hd, (div_le_one hdpos).2 q.fst.2.2⟩
      have hγ₁₂ (t : ℝ) : dist (γ₁ t) (γ₂' t) ^ 2 = d ^ 2 := by simpa [γ₂', d] using hpyth t t
      have hseg2 := TauCeti.isGeodesicSegment_catZeroGeodesic (γ₁ t₂) (γ₂' t₂)
      have hseg1 := TauCeti.isGeodesicSegment_catZeroGeodesic (γ₁ t₁) (γ₂' t₁)
      have ha1 := hseg2.dist_sq_le (γ₁ t₁) hu₂
      rw [isIsometricLine_iff.1 h.1, sq_abs, hpyth t₁ t₂, hγ₁₂ t₂] at ha1
      have ha2 := hseg2.dist_sq_le (γ₂' t₁) hu₂
      rw [dist_comm (γ₂' t₁) (γ₁ t₂), hpyth t₂ t₁, isIsometricLine_iff.1 (h.shift_right s₀).2.1,
        sq_abs, hγ₁₂ t₂] at ha2
      have hboth := hseg1.dist_sq_le (Φ q) hu₁
      rw [dist_comm (Φ q) (γ₁ t₁), dist_comm (Φ q) (γ₂' t₁), dist_comm (Φ q) (Φ p),
        hγ₁₂ t₁] at hboth
      have hstep1 : dist (γ₁ t₁) (Φ q) ^ 2 ≤ r₂ ^ 2 + (t₁ - t₂) ^ 2 := by
        have hid : (1 - u₂) * (t₁ - t₂) ^ 2 + u₂ * (d ^ 2 + (t₁ - t₂) ^ 2) -
            u₂ * (1 - u₂) * d ^ 2 = r₂ ^ 2 + (t₁ - t₂) ^ 2 := by
          simp only [u₂]; field_simp [hdpos.ne']; ring
        linarith
      have hstep2 : dist (γ₂' t₁) (Φ q) ^ 2 ≤ (d - r₂) ^ 2 + (t₁ - t₂) ^ 2 := by
        have hid : (1 - u₂) * (d ^ 2 + (t₂ - t₁) ^ 2) + u₂ * (t₁ - t₂) ^ 2 -
            u₂ * (1 - u₂) * d ^ 2 = (d - r₂) ^ 2 + (t₁ - t₂) ^ 2 := by
          simp only [u₂]; field_simp [hdpos.ne']; ring
        linarith
      have hid3 : (1 - u₁) * (r₂ ^ 2 + (t₁ - t₂) ^ 2) +
          u₁ * ((d - r₂) ^ 2 + (t₁ - t₂) ^ 2) - u₁ * (1 - u₁) * d ^ 2 =
          (r₁ - r₂) ^ 2 + (t₁ - t₂) ^ 2 := by
        simp only [u₁]; field_simp [hdpos.ne']; ring
      have hbound : dist (Φ p) (Φ q) ^ 2 ≤ (r₁ - r₂) ^ 2 + (t₁ - t₂) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hstep1 (sub_nonneg.2 hu₁.2),
          mul_le_mul_of_nonneg_left hstep2 hu₁.1]
      have hpsq : dist p q ^ 2 = (r₁ - r₂) ^ 2 + (t₁ - t₂) ^ 2 := by
        rw [PaperLib.WithLp.prod_dist_sq_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs,
          sq_abs]
      nlinarith [dist_nonneg (x := Φ p) (y := Φ q), dist_nonneg (x := p) (y := q)]
    have hbus (p : WithLp 2 (Icc (0 : ℝ) d × ℝ)) : busemannPos γ₁ (Φ p) = -p.snd := by
      have hup (T : ℝ) : dist (Φ p) (γ₁ T) ≤ Real.sqrt ((p.fst : ℝ) ^ 2 + (T - p.snd) ^ 2) := by
        have h1 := hle p (WithLp.toLp 2 (⟨0, left_mem_Icc.2 hd⟩, T))
        rw [hΦ0] at h1
        refine h1.trans_eq ?_
        rw [← Real.sqrt_sq dist_nonneg, PaperLib.WithLp.prod_dist_sq_eq]
        congr 1; simp [Subtype.dist_eq, Real.dist_eq, sq_abs]; ring
      have hpos_le : busemannPos γ₁ (Φ p) ≤ -p.snd := by
        rw [busemannPos_def]
        exact le_of_tendsto_of_tendsto (tendsto_dist_sub_busemannRay h.1.isIsometricRay (Φ p))
          (tendsto_sqrt_add_sq_sub p.fst p.snd) (Eventually.of_forall fun T ↦ by linarith [hup T])
      have hneg_le : busemannNeg γ₁ (Φ p) ≤ p.snd := by
        rw [busemannNeg_def]
        have hlim := tendsto_sqrt_add_sq_sub p.fst (-p.snd); rw [neg_neg] at hlim
        refine le_of_tendsto_of_tendsto (tendsto_dist_sub_busemannRay h.1.isIsometricRay_neg (Φ p))
          hlim (Eventually.of_forall fun T ↦ ?_)
        have h1 := hup (-T); rw [show (-T - p.snd) ^ 2 = (T - -p.snd) ^ 2 by ring] at h1; linarith
      have hex := busemannExcess_nonneg h.1 (Φ p); rw [busemannExcess_def] at hex; linarith
    refine ⟨d, s₀, hd, Φ, Isometry.of_dist_eq fun p q ↦ le_antisymm (hle p q) ?_, hΦ0, hΦd⟩
    wlog hrle : (p.fst : ℝ) ≤ (q.fst : ℝ) generalizing p q
    · rw [dist_comm (Φ p) (Φ q), dist_comm p q]; exact this q p (le_of_not_ge hrle)
    rcases hrle.eq_or_lt with hreq | hrlt
    · have hlip := abs_busemannRay_sub_le h.1.isIsometricRay (Φ p) (Φ q)
      rw [← busemannPos_def, ← busemannPos_def, hbus p, hbus q,
        show -p.snd - -q.snd = -(p.snd - q.snd) by ring, abs_neg] at hlip
      have hpsq : dist p q = |p.snd - q.snd| := by
        have h1 : dist p q ^ 2 = |p.snd - q.snd| ^ 2 := by
          rw [PaperLib.WithLp.prod_dist_sq_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hreq,
            sub_self, abs_zero, zero_pow two_ne_zero, zero_add]
        nlinarith [dist_nonneg (x := p) (y := q), abs_nonneg (p.snd - q.snd)]
      rwa [hpsq]
    · set r₁ : ℝ := (p.fst : ℝ); set t₁ : ℝ := p.snd
      set r₂ : ℝ := (q.fst : ℝ); set t₂ : ℝ := q.snd
      have hΔ : 0 < r₂ - r₁ := sub_pos.2 hrlt
      set a := t₁ - (r₁ / (r₂ - r₁)) * (t₂ - t₁)
      set b := t₂ + ((d - r₂) / (r₂ - r₁)) * (t₂ - t₁)
      let p₀ : WithLp 2 (Icc (0 : ℝ) d × ℝ) := WithLp.toLp 2 (⟨0, left_mem_Icc.2 hd⟩, a)
      let q₀ : WithLp 2 (Icc (0 : ℝ) d × ℝ) := WithLp.toLp 2 (⟨d, right_mem_Icc.2 hd⟩, b)
      set m := (t₂ - t₁) / (r₂ - r₁); set s := Real.sqrt (1 + m ^ 2)
      have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
      have hdist_seg (x y : WithLp 2 (Icc (0 : ℝ) d × ℝ)) (hxy : (x.fst : ℝ) ≤ (y.fst : ℝ))
          (hslope : y.snd - x.snd = m * ((y.fst : ℝ) - (x.fst : ℝ))) :
          dist x y = ((y.fst : ℝ) - (x.fst : ℝ)) * s := by
        have hsq : dist x y ^ 2 = (((y.fst : ℝ) - (x.fst : ℝ)) * s) ^ 2 := by
          rw [PaperLib.WithLp.prod_dist_sq_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs,
            sq_abs, mul_pow, Real.sq_sqrt (by positivity),
            show (x.snd - y.snd) ^ 2 = (y.snd - x.snd) ^ 2 by ring, hslope]; ring
        nlinarith [dist_nonneg (x := x) (y := y), mul_nonneg (sub_nonneg.2 hxy) hs.le]
      have hΔ' : (q.fst : ℝ) - (p.fst : ℝ) ≠ 0 := hΔ.ne'
      have hd1 : dist p₀ p = r₁ * s := by
        simpa [p₀, r₁] using hdist_seg p₀ p p.fst.2.1 (by
          simp only [p₀, WithLp.toLp_fst, WithLp.toLp_snd, a, m, t₁, r₁]; field_simp [hΔ']; ring)
      have hd2 : dist p q = (r₂ - r₁) * s :=
        hdist_seg p q hrlt.le (by simp only [m, r₁, r₂, t₁, t₂]; field_simp [hΔ'])
      have hd3 : dist q q₀ = (d - r₂) * s := by
        simpa [q₀, r₂] using hdist_seg q q₀ q.fst.2.2 (by
          simp only [q₀, WithLp.toLp_fst, WithLp.toLp_snd, b, m, t₂, r₂]; field_simp [hΔ']; ring)
      have hd0 : dist p₀ q₀ = d * s := by
        simpa [p₀, q₀] using hdist_seg p₀ q₀ hd (by
          simp only [p₀, q₀, WithLp.toLp_fst, WithLp.toLp_snd, a, b, m, t₁, t₂, r₁, r₂]
          field_simp [hΔ']; ring)
      have hΦ_ends : dist (Φ p₀) (Φ q₀) = dist p₀ q₀ := by
        rw [hΦ0, hΦd]
        have hsq : dist (γ₁ a) (γ₂ (b + s₀)) ^ 2 = dist p₀ q₀ ^ 2 := by
          rw [hpyth a b, PaperLib.WithLp.prod_dist_sq_eq]
          simp [p₀, q₀, Subtype.dist_eq, Real.dist_eq, sq_abs, d]
        nlinarith [dist_nonneg (x := γ₁ a) (y := γ₂ (b + s₀)), dist_nonneg (x := p₀) (y := q₀)]
      have htri := dist_triangle4 (Φ p₀) (Φ p) (Φ q) (Φ q₀)
      linarith [hle p₀ p, hle q q₀, show dist p₀ p + dist p q + dist q q₀ = dist p₀ q₀ by
        rw [hd1, hd2, hd3, hd0]; ring]

/-- The union $P(\gamma)$ of all isometric lines parallel to an isometric line $\gamma$. -/
def parallelSet (γ : ℝ → X) : Set X :=
  {x : X | ∃ γ' : ℝ → X, AreParallelLines γ γ' ∧ ∃ t : ℝ, γ' t = x}

/-- Definitional equality for `Metric.parallelSet`. -/
theorem parallelSet_def (γ : ℝ → X) :
    parallelSet γ = {x : X | ∃ γ' : ℝ → X, AreParallelLines γ γ' ∧ ∃ t : ℝ, γ' t = x} := (rfl)

/-- Membership characterization for `Metric.parallelSet`. -/
@[grind =]
theorem mem_parallelSet_iff {γ : ℝ → X} {x : X} :
    x ∈ parallelSet γ ↔ ∃ γ' : ℝ → X, AreParallelLines γ γ' ∧ ∃ t : ℝ, γ' t = x := Iff.rfl

/-- The cross-section $Y(\gamma) = \{ x \in P(\gamma) \mid b_\gamma^+(x) = 0 \}$ of the parallel
lines set of an isometric line $\gamma$. -/
def parallelSlice (γ : ℝ → X) : Set X :=
  {x : X | x ∈ parallelSet γ ∧ busemannPos γ x = 0}

/-- Definitional equality for `Metric.parallelSlice`. -/
theorem parallelSlice_def (γ : ℝ → X) :
    parallelSlice γ = {x : X | x ∈ parallelSet γ ∧ busemannPos γ x = 0} := (rfl)

/-- Membership characterization for `Metric.parallelSlice`. -/
@[simp, grind =]
theorem mem_parallelSlice_iff {γ : ℝ → X} {x : X} :
    x ∈ parallelSlice γ ↔ x ∈ parallelSet γ ∧ busemannPos γ x = 0 := Iff.rfl

/-- Every point on $\gamma$ belongs to `parallelSet γ`. -/
theorem mem_parallelSet_of_isIsometricLine {γ : ℝ → X} (hγ : IsIsometricLine γ) (t : ℝ) :
    γ t ∈ parallelSet γ := ⟨γ, hγ.areParallelLines_self, t, rfl⟩

/-- `parallelSet γ` is nonempty for any isometric line $\gamma$. -/
theorem nonempty_parallelSet {γ : ℝ → X} (hγ : IsIsometricLine γ) : (parallelSet γ).Nonempty :=
  ⟨γ 0, mem_parallelSet_of_isIsometricLine hγ 0⟩

/-- `parallelSlice γ` is nonempty for any isometric line $\gamma$ (contains $\gamma(0)$). -/
theorem nonempty_parallelSlice {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    (parallelSlice γ).Nonempty :=
  ⟨γ 0, mem_parallelSet_of_isIsometricLine hγ 0, by rw [busemannPos_apply_line hγ 0, neg_zero]⟩

section ParallelSplitting

variable [TauCeti.IsCATZeroSpace X]

private lemma parallelLine_unique {γ γ₁ γ₂ : ℝ → X} (h₁ : AreParallelLines γ γ₁)
    (h₂ : AreParallelLines γ γ₂) (h0 : γ₁ 0 = γ₂ 0) : γ₁ = γ₂ := funext fun t ↦ by
  have hdist := (h₁.symm.trans h₂).dist_eq_const t 0; rw [h0, dist_self] at hdist
  exact dist_eq_zero.1 hdist

private lemma busemannPos_of_areParallelLines {γ γ' : ℝ → X} (h : AreParallelLines γ γ') :
    ∀ t : ℝ, busemannPos γ (γ' t) = busemannPos γ (γ' 0) - t := by
  obtain ⟨s₀, hpyth⟩ := exists_shift_dist_sq_eq h; set d := dist (γ 0) (γ' s₀)
  have hval (u : ℝ) : busemannPos γ (γ' u) = -(u - s₀) := by
    rw [busemannPos_def]
    have hlim : Tendsto (fun T : ℝ ↦ dist (γ' u) (γ T) - T) atTop (𝓝 (-(u - s₀))) := by
      have heq : (fun T : ℝ ↦ dist (γ' u) (γ T) - T) =
          fun T : ℝ ↦ Real.sqrt (d ^ 2 + (T - (u - s₀)) ^ 2) - T := funext fun T ↦ by
        rw [dist_comm, ← Real.sqrt_sq dist_nonneg,
          show γ' u = γ' ((u - s₀) + s₀) by ring_nf, hpyth T (u - s₀)]
      rw [heq]; exact tendsto_sqrt_add_sq_sub d (u - s₀)
    exact tendsto_nhds_unique (tendsto_dist_sub_busemannRay h.1.isIsometricRay (γ' u)) hlim
  intro t; rw [hval t, hval 0]; ring

private lemma existsUnique_parallelLine {γ : ℝ → X} {x : X} (hx : x ∈ parallelSet γ) :
    ∃! γ' : ℝ → X, AreParallelLines γ γ' ∧ γ' 0 = x := by
  obtain ⟨γ₀, hpar, t₀, rfl⟩ := hx
  exact ⟨fun t ↦ γ₀ (t + t₀), ⟨hpar.shift_right t₀, by simp⟩, fun γ' h' ↦
    parallelLine_unique h'.1 (hpar.shift_right t₀) (by simp [h'.2])⟩

private noncomputable def parallelLine (γ : ℝ → X) (x : X) (hx : x ∈ parallelSet γ) : ℝ → X :=
  (existsUnique_parallelLine hx).choose

private lemma areParallelLines_parallelLine {γ : ℝ → X} {x : X} (hx : x ∈ parallelSet γ) :
    AreParallelLines γ (parallelLine γ x hx) := (existsUnique_parallelLine hx).choose_spec.1.1

private lemma parallelLine_zero {γ : ℝ → X} {x : X} (hx : x ∈ parallelSet γ) :
    parallelLine γ x hx 0 = x := (existsUnique_parallelLine hx).choose_spec.1.2

private lemma parallelLine_eq {γ γ' : ℝ → X} {x : X} (hx : x ∈ parallelSet γ)
    (hpar : AreParallelLines γ γ') (h0 : γ' 0 = x) : γ' = parallelLine γ x hx :=
  (existsUnique_parallelLine hx).choose_spec.2 γ' ⟨hpar, h0⟩

private lemma parallelLine_mem_parallelSet {γ : ℝ → X} {x : X} (hx : x ∈ parallelSet γ) (t : ℝ) :
    parallelLine γ x hx t ∈ parallelSet γ :=
  ⟨parallelLine γ x hx, areParallelLines_parallelLine hx, t, rfl⟩

private lemma parallelLine_add {γ : ℝ → X} {x : X} (hx : x ∈ parallelSet γ) (s t : ℝ) :
    parallelLine γ (parallelLine γ x hx s) (parallelLine_mem_parallelSet hx s) t =
      parallelLine γ x hx (s + t) := by
  have heq := parallelLine_eq (parallelLine_mem_parallelSet hx s)
    ((areParallelLines_parallelLine hx).shift_right s) (by simp)
  simpa [add_comm] using (congrFun heq t).symm

private lemma busemannPos_parallelLine {γ : ℝ → X} {x : X} (hx : x ∈ parallelSet γ) (t : ℝ) :
    busemannPos γ (parallelLine γ x hx t) = busemannPos γ x - t := by
  have h := busemannPos_of_areParallelLines (areParallelLines_parallelLine hx) t
  rwa [parallelLine_zero hx] at h

private lemma dist_parallelLine_sq_eq {γ : ℝ → X} {y₁ y₂ : X}
    (hy₁ : y₁ ∈ parallelSlice γ) (hy₂ : y₂ ∈ parallelSlice γ) (s t : ℝ) :
    dist (parallelLine γ y₁ (mem_parallelSlice_iff.1 hy₁).1 s)
      (parallelLine γ y₂ (mem_parallelSlice_iff.1 hy₂).1 t) ^ 2 =
      dist y₁ y₂ ^ 2 + (s - t) ^ 2 := by
  have hy₁p := (mem_parallelSlice_iff.1 hy₁).1; have hy₁b := (mem_parallelSlice_iff.1 hy₁).2
  have hy₂p := (mem_parallelSlice_iff.1 hy₂).1; have hy₂b := (mem_parallelSlice_iff.1 hy₂).2
  have hpar1 := areParallelLines_parallelLine hy₁p
  have hpar2 := areParallelLines_parallelLine hy₂p
  obtain ⟨s₀, hpyth⟩ := exists_shift_dist_sq_eq (hpar1.symm.trans hpar2)
  have hs₀ : s₀ = 0 := by
    set M := dist (parallelLine γ y₁ hy₁p 0) (parallelLine γ y₂ hy₂p s₀) ^ 2 + s₀ ^ 2
    have hbound (u : ℝ) : 2 * u * s₀ ≤ M := by
      have hlip := abs_busemannRay_sub_le hpar1.1.isIsometricRay y₁ (parallelLine γ y₂ hy₂p u)
      rw [← busemannPos_def, ← busemannPos_def, hy₁b, busemannPos_parallelLine hy₂p u, hy₂b,
        zero_sub, zero_sub, abs_neg, abs_neg] at hlip
      have hsq1 : u ^ 2 ≤ dist y₁ (parallelLine γ y₂ hy₂p u) ^ 2 := by
        nlinarith [sq_abs u, abs_nonneg u, dist_nonneg (x := y₁) (y := parallelLine γ y₂ hy₂p u)]
      have hsq2 := hpyth 0 (u - s₀); rw [sub_add_cancel, parallelLine_zero hy₁p] at hsq2
      have : M = dist y₁ (parallelLine γ y₂ hy₂p s₀) ^ 2 + s₀ ^ 2 := by
        simp only [M, parallelLine_zero hy₁p]
      linarith
    by_contra hne
    have hmul : 2 * ((M + 1) / (2 * s₀)) * s₀ = M + 1 := by field_simp [hne]
    linarith [hbound ((M + 1) / (2 * s₀))]
  have hst := hpyth s t
  rwa [hs₀, add_zero, parallelLine_zero hy₁p, parallelLine_zero hy₂p] at hst

/-- The parallel set `parallelSet γ` is geodesically convex in any $\mathrm{CAT}(0)$ space. -/
theorem isGeodesicallyConvex_parallelSet (γ : ℝ → X) :
    IsGeodesicallyConvex (parallelSet γ) := by
  rw [isGeodesicallyConvex_iff]; intro σ x₁ x₂ hσ hx₁ hx₂ θ hθ
  have hpar1 := areParallelLines_parallelLine hx₁
  obtain ⟨d, s₀, hd, Φ, hΦ_iso, hΦ0, hΦd⟩ :=
    (hpar1.symm.trans (areParallelLines_parallelLine hx₂)).exists_flatStrip
  let p₁ : WithLp 2 (Icc (0 : ℝ) d × ℝ) := WithLp.toLp 2 (⟨0, left_mem_Icc.2 hd⟩, 0)
  let p₂ : WithLp 2 (Icc (0 : ℝ) d × ℝ) := WithLp.toLp 2 (⟨d, right_mem_Icc.2 hd⟩, -s₀)
  have hp₁ : Φ p₁ = x₁ := (hΦ0 0).trans (parallelLine_zero hx₁)
  have hp₂ : Φ p₂ = x₂ := by
    have h := hΦd (-s₀); rw [neg_add_cancel, parallelLine_zero hx₂] at h; exact h
  obtain ⟨τ, hτ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p₁ p₂
  have hΦτ : TauCeti.IsGeodesicSegment (Φ ∘ τ) x₁ x₂ := by
    rw [← hp₁, ← hp₂]; exact hτ.comp_isometry hΦ_iso
  rw [hσ.eqOn hΦτ hθ]; set r := (τ θ).fst
  let ℓ : ℝ → X := fun t ↦ Φ (WithLp.toLp 2 (r, t))
  have hℓ_line : IsIsometricLine ℓ := isIsometricLine_iff.2 fun s t ↦ by
    rw [hΦ_iso.dist_eq]
    have hsq : dist (WithLp.toLp 2 (r, s)) (WithLp.toLp 2 (r, t)) ^ 2 = |s - t| ^ 2 := by
      rw [PaperLib.WithLp.prod_dist_sq_eq]; simp [Real.dist_eq]
    nlinarith [dist_nonneg (x := WithLp.toLp 2 (r, s)) (y := WithLp.toLp 2 (r, t)),
      abs_nonneg (s - t)]
  have hℓ_par : AreParallelLines (parallelLine γ x₁ hx₁) ℓ := by
    refine ⟨hpar1.2.1, hℓ_line, d, fun t ↦ ?_⟩; rw [← hΦ0 t, hΦ_iso.dist_eq]
    have hsq : dist (WithLp.toLp 2 (⟨0, left_mem_Icc.2 hd⟩, t)) (WithLp.toLp 2 (r, t)) ^ 2 =
        (r : ℝ) ^ 2 := by
      rw [PaperLib.WithLp.prod_dist_sq_eq]; simp [Subtype.dist_eq, Real.dist_eq, sq_abs]
    nlinarith [dist_nonneg (x := WithLp.toLp 2 (⟨0, left_mem_Icc.2 hd⟩, t))
      (y := WithLp.toLp 2 (r, t)), r.2.1, r.2.2]
  exact ⟨ℓ, hpar1.trans hℓ_par, (τ θ).snd, rfl⟩

/-- The cross-section `parallelSlice γ` is geodesically convex in any $\mathrm{CAT}(0)$ space. -/
theorem isGeodesicallyConvex_parallelSlice {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsGeodesicallyConvex (parallelSlice γ) := by
  rw [isGeodesicallyConvex_iff]; intro σ y₁ y₂ hσ hy₁ hy₂ θ hθ
  refine mem_parallelSlice_iff.2 ⟨isGeodesicallyConvex_iff.1 (isGeodesicallyConvex_parallelSet γ)
    hσ (mem_parallelSlice_iff.1 hy₁).1 (mem_parallelSlice_iff.1 hy₂).1 θ hθ, ?_⟩
  have hex0 (y : X) (hy : y ∈ parallelSlice γ) : busemannNeg γ y = 0 := by
    have hyp := (mem_parallelSlice_iff.1 hy).1; have hyb := (mem_parallelSlice_iff.1 hy).2
    obtain ⟨s₀, hpyth⟩ := exists_shift_dist_sq_eq (areParallelLines_parallelLine hyp)
    have hs₀ : s₀ = 0 := by
      have hval : busemannPos γ (parallelLine γ y hyp 0) = s₀ := by
        rw [busemannPos_def]
        have heq : (fun T : ℝ ↦ dist (parallelLine γ y hyp 0) (γ T) - T) =
            fun T : ℝ ↦ Real.sqrt (dist (γ 0) (parallelLine γ y hyp s₀) ^ 2 +
              (T - (-s₀)) ^ 2) - T := funext fun T ↦ by
          rw [dist_comm, ← Real.sqrt_sq dist_nonneg,
            show parallelLine γ y hyp 0 = parallelLine γ y hyp ((-s₀) + s₀) by ring_nf,
            hpyth T (-s₀)]
        exact tendsto_nhds_unique (tendsto_dist_sub_busemannRay hγ.isIsometricRay _) <| by
          rw [heq]; simpa only [neg_neg] using
            tendsto_sqrt_add_sq_sub (dist (γ 0) (parallelLine γ y hyp s₀)) (-s₀)
      rw [parallelLine_zero hyp, hyb] at hval; exact hval.symm
    rw [busemannNeg_def]
    have heq : (fun T : ℝ ↦ dist y (γ (-T)) - T) =
        fun T : ℝ ↦ Real.sqrt (dist (γ 0) y ^ 2 + (T - 0) ^ 2) - T := funext fun T ↦ by
      have hsq := hpyth (-T) 0; rw [hs₀, add_zero, parallelLine_zero hyp, sub_zero] at hsq
      rw [dist_comm, ← Real.sqrt_sq dist_nonneg, hsq]; congr 2; ring
    exact tendsto_nhds_unique (tendsto_dist_sub_busemannRay hγ.isIsometricRay_neg y) <| by
      rw [heq]; simpa only [neg_zero] using tendsto_sqrt_add_sq_sub (dist (γ 0) y) 0
  have hp_le : busemannPos γ (σ θ) ≤ 0 := by
    have h := (convexOn_busemannRay_comp hγ.isIsometricRay hσ).2 (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, hσ.source, hσ.target,
      ← busemannPos_def, (mem_parallelSlice_iff.1 hy₁).2, (mem_parallelSlice_iff.1 hy₂).2,
      add_zero] using h
  have hn_le : busemannNeg γ (σ θ) ≤ 0 := by
    have h := (convexOn_busemannRay_comp hγ.isIsometricRay_neg hσ).2 (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, hσ.source, hσ.target,
      ← busemannNeg_def, hex0 y₁ hy₁, hex0 y₂ hy₂, add_zero] using h
  have hex := busemannExcess_nonneg hγ (σ θ); rw [busemannExcess_def] at hex; linarith

/-- **Isometric splitting of `parallelSet γ`** (Bridson–Haefliger II.2.14): for any isometric line
$\gamma$ in a $\mathrm{CAT}(0)$ metric space, `WithLp 2 (parallelSlice γ × ℝ) ≃ᵢ parallelSet γ`. -/
noncomputable def parallelSplittingEquiv {γ : ℝ → X} :
    WithLp 2 (parallelSlice γ × ℝ) ≃ᵢ parallelSet γ where
  toFun p := ⟨parallelLine γ p.fst.1 (mem_parallelSlice_iff.1 p.fst.2).1 p.snd,
    parallelLine_mem_parallelSet (mem_parallelSlice_iff.1 p.fst.2).1 p.snd⟩
  invFun x := WithLp.toLp 2
    (⟨parallelLine γ x.1 x.2 (busemannPos γ x.1),
      mem_parallelSlice_iff.2 ⟨parallelLine_mem_parallelSet x.2 _,
        by rw [busemannPos_parallelLine x.2, sub_self]⟩⟩,
      -busemannPos γ x.1)
  left_inv p := by
    apply (WithLp.equiv 2 _).injective
    have hp1 := (mem_parallelSlice_iff.1 p.fst.2).1; have hp2 := (mem_parallelSlice_iff.1 p.fst.2).2
    ext
    · simp only [WithLp.equiv_apply, WithLp.ofLp_fst, busemannPos_parallelLine hp1 p.snd, hp2,
        zero_sub, parallelLine_add hp1 p.snd (-p.snd), add_neg_cancel, parallelLine_zero hp1]
    · simp only [WithLp.equiv_apply, WithLp.ofLp_snd, busemannPos_parallelLine hp1 p.snd, hp2,
        zero_sub, neg_neg]
  right_inv x := Subtype.ext <| by
    simp only [WithLp.toLp_fst, WithLp.toLp_snd,
      parallelLine_add x.2 (busemannPos γ x.1) (-busemannPos γ x.1), add_neg_cancel,
      parallelLine_zero x.2]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have hsq : dist (parallelLine γ p.fst.1 (mem_parallelSlice_iff.1 p.fst.2).1 p.snd)
        (parallelLine γ q.fst.1 (mem_parallelSlice_iff.1 q.fst.2).1 q.snd) ^ 2 = dist p q ^ 2 := by
      rw [dist_parallelLine_sq_eq p.fst.2 q.fst.2 p.snd q.snd, PaperLib.WithLp.prod_dist_sq_eq,
        Subtype.dist_eq, Real.dist_eq, sq_abs]
    change dist (parallelLine γ p.fst.1 (mem_parallelSlice_iff.1 p.fst.2).1 p.snd)
      (parallelLine γ q.fst.1 (mem_parallelSlice_iff.1 q.fst.2).1 q.snd) = dist p q
    nlinarith [dist_nonneg (x := parallelLine γ p.fst.1 (mem_parallelSlice_iff.1 p.fst.2).1 p.snd)
      (y := parallelLine γ q.fst.1 (mem_parallelSlice_iff.1 q.fst.2).1 q.snd),
      dist_nonneg (x := p) (y := q)]

/-- On the zero section $(y, 0)$, `parallelSplittingEquiv` embeds `parallelSlice γ` identically. -/
@[simp, grind =] theorem parallelSplittingEquiv_zero {γ : ℝ → X} (y : parallelSlice γ) :
    (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (y, (0 : ℝ))) : X) = y.1 :=
  parallelLine_zero (mem_parallelSlice_iff.1 y.2).1

/-- Along vertical fibers, `busemannPos γ` evaluates to $-t$. -/
@[simp, grind =] theorem busemannPos_parallelSplittingEquiv {γ : ℝ → X} (y : parallelSlice γ)
    (t : ℝ) : busemannPos γ (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (y, t)) : X) = -t := by
  change busemannPos γ (parallelLine γ y.1 (mem_parallelSlice_iff.1 y.2).1 t) = -t
  rw [busemannPos_parallelLine (mem_parallelSlice_iff.1 y.2).1 t,
    (mem_parallelSlice_iff.1 y.2).2, zero_sub]

/-- Second coordinate of `(parallelSplittingEquiv (γ := γ)).symm x` equals $-b_\gamma^+(x)$. -/
@[simp, grind =] theorem parallelSplittingEquiv_symm_snd {γ : ℝ → X} (x : parallelSet γ) :
    ((parallelSplittingEquiv (γ := γ)).symm x).snd = -busemannPos γ x.1 := (rfl)

/-- First coordinate of `(parallelSplittingEquiv (γ := γ)).symm` fixes `parallelSlice γ`. -/
@[simp, grind =] theorem parallelSplittingEquiv_symm_fst {γ : ℝ → X} (y : parallelSlice γ) :
    ((parallelSplittingEquiv (γ := γ)).symm ⟨y.1, (mem_parallelSlice_iff.1 y.2).1⟩).fst = y := by
  ext; have hyp : y.1 ∈ parallelSet γ := (mem_parallelSlice_iff.1 y.2).1
  have hyb : busemannPos γ y.1 = 0 := (mem_parallelSlice_iff.1 y.2).2
  change parallelLine γ y.1 hyp (busemannPos γ y.1) = y.1; rw [hyb, parallelLine_zero hyp]

/-- For every `y : parallelSlice γ`, `t ↦ parallelSplittingEquiv (y, t)` is parallel to `γ`. -/
theorem areParallelLines_parallelSplittingEquiv {γ : ℝ → X} (y : parallelSlice γ) :
    AreParallelLines γ (fun t : ℝ ↦ (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (y, t)) : X)) :=
  areParallelLines_parallelLine (mem_parallelSlice_iff.1 y.2).1

/-- Any line `γ'` parallel to `γ` passing through `parallelSplittingEquiv (y, t)` at `0` coincides
with `u ↦ parallelSplittingEquiv (y, t + u)`. -/
theorem eq_parallelSplittingEquiv_of_areParallelLines {γ γ' : ℝ → X}
    (hpar : AreParallelLines γ γ') (y : parallelSlice γ) (t : ℝ)
    (h0 : γ' 0 = (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (y, t)) : X)) (u : ℝ) :
    γ' u = (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (y, t + u)) : X) := by
  have heq := parallelLine_unique hpar
    ((areParallelLines_parallelSplittingEquiv y).shift_right t) (by simpa [zero_add] using h0)
  simpa [add_comm] using congrFun heq u

/-- In a complete $\mathrm{CAT}(0)$ metric space, `parallelSet γ` is closed. -/
theorem isClosed_parallelSet [CompleteSpace X] {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsClosed (parallelSet γ) := by
  rw [← isSeqClosed_iff_isClosed]; intro u x hu hlim
  let p : ℕ → WithLp 2 (parallelSlice γ × ℝ) := fun n ↦
    (parallelSplittingEquiv (γ := γ)).symm ⟨u n, hu n⟩
  have hp_cauchy : CauchySeq p := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ ((parallelSplittingEquiv (γ := γ)).symm.dist_eq ⟨u m, hu m⟩
      ⟨u n, hu n⟩).trans_lt (hN m hm n hn)⟩
  have hline_cauchy (t : ℝ) :
      CauchySeq (fun n ↦ (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, t)) : X)) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hp_cauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 : dist (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p m).fst, t)) : X)
          (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, t)) : X) =
          dist (p m).fst (p n).fst := by
        have hsq : dist (WithLp.toLp 2 ((p m).fst, t)) (WithLp.toLp 2 ((p n).fst, t)) ^ 2 =
            dist (p m).fst (p n).fst ^ 2 := by rw [PaperLib.WithLp.prod_dist_sq_eq]; simp
        have hsub : dist (WithLp.toLp 2 ((p m).fst, t)) (WithLp.toLp 2 ((p n).fst, t)) =
            dist (p m).fst (p n).fst := by
          nlinarith [dist_nonneg (x := WithLp.toLp 2 ((p m).fst, t))
            (y := WithLp.toLp 2 ((p n).fst, t)), dist_nonneg (x := (p m).fst) (y := (p n).fst)]
        exact (Subtype.dist_eq _ _).symm.trans
          (((parallelSplittingEquiv (γ := γ)).dist_eq _ _).trans hsub)
      rw [h1]; exact (WithLp.dist_fst_le (p m) (p n)).trans_lt (hN m hm n hn)
  choose ℓ hℓ using fun t ↦ cauchySeq_tendsto_of_complete (hline_cauchy t)
  have hℓ_line : IsIsometricLine ℓ := isIsometricLine_iff.2 fun s t ↦ by
    have h1 := (hℓ s).dist (hℓ t)
    have hconst (n : ℕ) :
        dist (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, s)) : X)
          (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, t)) : X) = |s - t| :=
      isIsometricLine_iff.1 (areParallelLines_parallelSplittingEquiv (p n).fst).2.1 s t
    simp_rw [hconst] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hℓ_par : AreParallelLines γ ℓ := by
    refine ⟨hγ, hℓ_line, dist (γ 0) (ℓ 0), fun t ↦ ?_⟩
    have h1 := (tendsto_const_nhds (x := γ t)).dist (hℓ t)
    have heq (n : ℕ) :
        dist (γ t) (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, t)) : X) =
        dist (γ 0) (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, 0)) : X) :=
      (areParallelLines_parallelSplittingEquiv (p n).fst).dist_eq_const t 0
    simp_rw [heq] at h1
    exact le_of_eq (tendsto_nhds_unique h1 ((tendsto_const_nhds (x := γ 0)).dist (hℓ 0)))
  set t₀ := -busemannPos γ x
  have ht_lim : Tendsto (fun n ↦ (p n).snd) atTop (𝓝 t₀) := by
    have hcont : Continuous (fun z : X ↦ -busemannPos γ z) := by
      have hneg : Continuous (fun z : X ↦ -busemannRay γ z) :=
        (continuous_busemannRay hγ.isIsometricRay).neg
      simpa only [busemannPos_def] using hneg
    exact (hcont.tendsto x).comp hlim
  have hℓt₀ : ℓ t₀ = x := by
    refine tendsto_nhds_unique (hℓ t₀) ?_; rw [tendsto_iff_dist_tendsto_zero]
    have hle_n (n : ℕ) :
        dist (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, t₀)) : X) x ≤
          dist (p n).snd t₀ + dist (u n) x := by
      have hu_eq : (parallelSplittingEquiv (γ := γ) (p n) : X) = u n := by simp [p]
      have hp_eq : p n = WithLp.toLp 2 ((p n).fst, (p n).snd) := (WithLp.equiv 2 _).injective rfl
      have hv : dist (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, t₀)) : X) (u n) =
          dist (p n).snd t₀ := by
        rw [← hu_eq, hp_eq, Real.dist_eq, abs_sub_comm]
        exact isIsometricLine_iff.1 (areParallelLines_parallelSplittingEquiv (p n).fst).2.1
          t₀ (p n).snd
      linarith [dist_triangle
        (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((p n).fst, t₀)) : X) (u n) x]
    have hzero : Tendsto (fun n ↦ dist (p n).snd t₀ + dist (u n) x) atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.1 ht_lim).add
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ dist_nonneg) hle_n
  exact ⟨ℓ, hℓ_par, t₀, hℓt₀⟩

/-- In a complete $\mathrm{CAT}(0)$ metric space, `parallelSlice γ` is closed. -/
theorem isClosed_parallelSlice [CompleteSpace X] {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsClosed (parallelSlice γ) := by
  have heq : parallelSlice γ = parallelSet γ ∩ {z : X | busemannRay γ z = 0} := by
    ext z; simp only [mem_parallelSlice_iff, mem_inter_iff, mem_ofPred_eq, busemannPos_def]
  rw [heq]
  exact (isClosed_parallelSet hγ).inter
    (isClosed_eq (continuous_busemannRay hγ.isIsometricRay) continuous_const)

end ParallelSplitting
end IsometryMetric
end Metric
