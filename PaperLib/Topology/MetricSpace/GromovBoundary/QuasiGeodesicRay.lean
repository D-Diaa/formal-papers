module

public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import PaperLib.Geometry.Metric.MorseStability
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification

/-!
# Quasi-Geodesic Rays, Boundary Limits, and Ideal Morse Stability

This module develops quasi-geodesic rays and bi-infinite quasi-geodesic lines in arbitrary
(possibly non-proper) Gromov $\delta$-hyperbolic geodesic pseudometric spaces:

- `Metric.IsQuasiGeodesicRay`, `Metric.IsQuasiGeodesicLine`, `Metric.IsGeodesicRay`,
  `Metric.IsGeodesicLine`: definitions, monotonicity, restriction to finite segments, and
  ray extractions.
- `Metric.IsQuasiGeodesicRay.isGromovSeq`, `Metric.IsQuasiGeodesicRay.limit`,
  `Metric.IsQuasiGeodesicRay.tendsto_inl_limit`,
  `Metric.IsQuasiGeodesicRay.limit_eq_iff_hausdorff_bdd`: Gromov boundary limits of rays and
  equivalence between having the same boundary limit and having finite Hausdorff distance.
- `Metric.IsQuasiGeodesicLine.posLimit`, `Metric.IsQuasiGeodesicLine.negLimit`,
  `Metric.IsQuasiGeodesicLine.posLimit_ne_negLimit`: distinct positive and negative boundary
  limits of bi-infinite quasi-geodesic lines.
- `Metric.IsGromovHyperbolicWith.exists_quasiGeodesicRay_to`,
  `Metric.IsGromovHyperbolicWith.exists_quasiGeodesicLine_between`: existence of
  $(1, 20\delta)$-quasi-geodesic rays and lines in non-proper $\delta$-hyperbolic geodesic
  spaces.
- `Metric.IsGromovHyperbolicWith.morse_stability_ray`,
  `Metric.IsGromovHyperbolicWith.morse_stability_line`: ideal Morse stability for
  quasi-geodesic rays and lines with matching boundary endpoints.
- `Metric.isGeodesicRay_id_real`, `Metric.isQuasiGeodesicRay_id_real`,
  `Metric.not_isQuasiGeodesicRay_const_real`, `Metric.isGeodesicLine_id_real`: concrete
  witnesses on $\mathbb{R}$.
-/

@[expose] public section

open Filter Set TauCeti Topology
open TauCeti.IsGeodesicSpace (exists_isGeodesicSegment)
open scoped ENNReal

namespace Metric

/-! ### Quasi-geodesic and geodesic rays and lines -/

section RaysAndLines

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve $\gamma : \mathbb{R} \to X$ is a $(\lambda, c)$-quasi-geodesic ray if $\lambda \ge 1$,
$c \ge 0$, and $\lambda^{-1}|s - t| - c \le \mathrm{dist}(\gamma(s), \gamma(t)) \le
\lambda|s - t| + c$ for all $s, t \ge 0$. -/
def IsQuasiGeodesicRay (lam c : ℝ) (γ : ℝ → X) : Prop :=
  1 ≤ lam ∧ 0 ≤ c ∧ ∀ s ≥ 0, ∀ t ≥ 0,
    lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ lam * |s - t| + c

/-- Equational unfolding of `Metric.IsQuasiGeodesicRay`. -/
theorem isQuasiGeodesicRay_def (lam c : ℝ) (γ : ℝ → X) :
    IsQuasiGeodesicRay lam c γ = (1 ≤ lam ∧ 0 ≤ c ∧ ∀ s ≥ 0, ∀ t ≥ 0,
      lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ lam * |s - t| + c) := rfl

/-- Logical characterization of `Metric.IsQuasiGeodesicRay`. -/
@[simp, grind =] theorem isQuasiGeodesicRay_iff {lam c : ℝ} {γ : ℝ → X} :
    IsQuasiGeodesicRay lam c γ ↔ 1 ≤ lam ∧ 0 ≤ c ∧ ∀ s ≥ 0, ∀ t ≥ 0,
      lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ lam * |s - t| + c := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to X$ is a bi-infinite $(\lambda, c)$-quasi-geodesic line if
$\lambda \ge 1$, $c \ge 0$, and $\lambda^{-1}|s - t| - c \le \mathrm{dist}(\gamma(s), \gamma(t))
\le \lambda|s - t| + c$ for all $s, t \in \mathbb{R}$. -/
def IsQuasiGeodesicLine (lam c : ℝ) (γ : ℝ → X) : Prop :=
  1 ≤ lam ∧ 0 ≤ c ∧ ∀ s t : ℝ,
    lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ lam * |s - t| + c

/-- Equational unfolding of `Metric.IsQuasiGeodesicLine`. -/
theorem isQuasiGeodesicLine_def (lam c : ℝ) (γ : ℝ → X) :
    IsQuasiGeodesicLine lam c γ = (1 ≤ lam ∧ 0 ≤ c ∧ ∀ s t : ℝ,
      lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ lam * |s - t| + c) := rfl

/-- Logical characterization of `Metric.IsQuasiGeodesicLine`. -/
@[simp, grind =] theorem isQuasiGeodesicLine_iff {lam c : ℝ} {γ : ℝ → X} :
    IsQuasiGeodesicLine lam c γ ↔ 1 ≤ lam ∧ 0 ≤ c ∧ ∀ s t : ℝ,
      lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ lam * |s - t| + c := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to X$ is a geodesic ray if
$\mathrm{dist}(\gamma(s), \gamma(t)) = |s - t|$ for all $s, t \ge 0$. -/
def IsGeodesicRay (γ : ℝ → X) : Prop := ∀ s ≥ 0, ∀ t ≥ 0, dist (γ s) (γ t) = |s - t|

/-- Equational unfolding of `Metric.IsGeodesicRay`. -/
theorem isGeodesicRay_def (γ : ℝ → X) :
    IsGeodesicRay γ = (∀ s ≥ 0, ∀ t ≥ 0, dist (γ s) (γ t) = |s - t|) := rfl

/-- Logical characterization of `Metric.IsGeodesicRay`. -/
@[simp, grind =] theorem isGeodesicRay_iff {γ : ℝ → X} :
    IsGeodesicRay γ ↔ ∀ s ≥ 0, ∀ t ≥ 0, dist (γ s) (γ t) = |s - t| := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to X$ is a bi-infinite geodesic line if
$\mathrm{dist}(\gamma(s), \gamma(t)) = |s - t|$ for all $s, t \in \mathbb{R}$. -/
def IsGeodesicLine (γ : ℝ → X) : Prop := ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|

/-- Equational unfolding of `Metric.IsGeodesicLine`. -/
theorem isGeodesicLine_def (γ : ℝ → X) :
    IsGeodesicLine γ = (∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) := rfl

/-- Logical characterization of `Metric.IsGeodesicLine`. -/
@[simp, grind =] theorem isGeodesicLine_iff {γ : ℝ → X} :
    IsGeodesicLine γ ↔ ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| := Iff.rfl

variable {lam c : ℝ} {γ : ℝ → X}

/-- Multiplicative constant satisfies $1 \le \lambda$ for a quasi-geodesic ray. -/
theorem IsQuasiGeodesicRay.one_le (h : IsQuasiGeodesicRay lam c γ) : 1 ≤ lam := h.1

/-- Additive constant satisfies $0 \le c$ for a quasi-geodesic ray. -/
theorem IsQuasiGeodesicRay.nonneg (h : IsQuasiGeodesicRay lam c γ) : 0 ≤ c := h.2.1

/-- Lower quasi-isometric distance bound on a quasi-geodesic ray. -/
theorem IsQuasiGeodesicRay.le_dist (h : IsQuasiGeodesicRay lam c γ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) := (h.2.2 s hs t ht).1

/-- Upper quasi-isometric distance bound on a quasi-geodesic ray. -/
theorem IsQuasiGeodesicRay.dist_le (h : IsQuasiGeodesicRay lam c γ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : dist (γ s) (γ t) ≤ lam * |s - t| + c := (h.2.2 s hs t ht).2

/-- Monotonicity of `Metric.IsQuasiGeodesicRay` in both $\lambda$ and $c$. -/
theorem IsQuasiGeodesicRay.mono {lam' c' : ℝ} (h : IsQuasiGeodesicRay lam c γ)
    (hlam : lam ≤ lam') (hc : c ≤ c') : IsQuasiGeodesicRay lam' c' γ := by
  refine ⟨h.1.trans hlam, h.2.1.trans hc, fun s hs t ht ↦ ⟨?_, ?_⟩⟩
  · have hmul := mul_le_mul_of_nonneg_right
      (inv_anti₀ (zero_lt_one.trans_le h.1) hlam) (abs_nonneg (s - t))
    linarith [h.le_dist hs ht]
  · linarith [h.dist_le hs ht, mul_le_mul_of_nonneg_right hlam (abs_nonneg (s - t))]

/-- Restricting a $(\lambda, c)$-quasi-geodesic ray to $[a, b] \subseteq [0, \infty)$. -/
theorem IsQuasiGeodesicRay.isQuasiGeodesic (h : IsQuasiGeodesicRay lam c γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IsQuasiGeodesic lam c γ a b :=
  ⟨hab, h.1, h.2.1, fun _ hs _ ht ↦ h.2.2 _ (ha.trans hs.1) _ (ha.trans ht.1)⟩

/-- Shifting a $(\lambda, c)$-quasi-geodesic ray forward by $t_0 \ge 0$. -/
theorem IsQuasiGeodesicRay.shift (h : IsQuasiGeodesicRay lam c γ) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : IsQuasiGeodesicRay lam c (fun t ↦ γ (t₀ + t)) := by
  refine ⟨h.1, h.2.1, fun s hs t ht ↦ ?_⟩
  simpa only [add_sub_add_left_eq_sub] using
    h.2.2 (t₀ + s) (by linarith) (t₀ + t) (by linarith)

/-- Multiplicative constant satisfies $1 \le \lambda$ for a quasi-geodesic line. -/
theorem IsQuasiGeodesicLine.one_le (h : IsQuasiGeodesicLine lam c γ) : 1 ≤ lam := h.1

/-- Additive constant satisfies $0 \le c$ for a quasi-geodesic line. -/
theorem IsQuasiGeodesicLine.nonneg (h : IsQuasiGeodesicLine lam c γ) : 0 ≤ c := h.2.1

/-- Lower quasi-isometric distance bound on a quasi-geodesic line. -/
theorem IsQuasiGeodesicLine.le_dist (h : IsQuasiGeodesicLine lam c γ) (s t : ℝ) :
    lam⁻¹ * |s - t| - c ≤ dist (γ s) (γ t) := (h.2.2 s t).1

/-- Upper quasi-isometric distance bound on a quasi-geodesic line. -/
theorem IsQuasiGeodesicLine.dist_le (h : IsQuasiGeodesicLine lam c γ) (s t : ℝ) :
    dist (γ s) (γ t) ≤ lam * |s - t| + c := (h.2.2 s t).2

/-- Monotonicity of `Metric.IsQuasiGeodesicLine` in both $\lambda$ and $c$. -/
theorem IsQuasiGeodesicLine.mono {lam' c' : ℝ} (h : IsQuasiGeodesicLine lam c γ)
    (hlam : lam ≤ lam') (hc : c ≤ c') : IsQuasiGeodesicLine lam' c' γ := by
  refine ⟨h.1.trans hlam, h.2.1.trans hc, fun s t ↦ ⟨?_, ?_⟩⟩
  · have hmul := mul_le_mul_of_nonneg_right
      (inv_anti₀ (zero_lt_one.trans_le h.1) hlam) (abs_nonneg (s - t))
    linarith [h.le_dist s t]
  · linarith [h.dist_le s t, mul_le_mul_of_nonneg_right hlam (abs_nonneg (s - t))]

/-- Restricting a $(\lambda, c)$-quasi-geodesic line to $[a, b]$. -/
theorem IsQuasiGeodesicLine.isQuasiGeodesic (h : IsQuasiGeodesicLine lam c γ) {a b : ℝ}
    (hab : a ≤ b) : IsQuasiGeodesic lam c γ a b :=
  ⟨hab, h.1, h.2.1, fun _ _ _ _ ↦ h.2.2 _ _⟩

/-- Positive ray extracted from a $(\lambda, c)$-quasi-geodesic line at $a \in \mathbb{R}$. -/
theorem IsQuasiGeodesicLine.isQuasiGeodesicRay_pos (h : IsQuasiGeodesicLine lam c γ) (a : ℝ) :
    IsQuasiGeodesicRay lam c (fun t ↦ γ (a + t)) :=
  ⟨h.1, h.2.1, fun s _ t _ ↦ by simpa only [add_sub_add_left_eq_sub] using h.2.2 (a + s) (a + t)⟩

/-- Negative ray extracted from a $(\lambda, c)$-quasi-geodesic line at $a \in \mathbb{R}$. -/
theorem IsQuasiGeodesicLine.isQuasiGeodesicRay_neg (h : IsQuasiGeodesicLine lam c γ) (a : ℝ) :
    IsQuasiGeodesicRay lam c (fun t ↦ γ (a - t)) :=
  ⟨h.1, h.2.1, fun s _ t _ ↦ by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using h.2.2 (a - s) (a - t)⟩

/-- Reversing a $(\lambda, c)$-quasi-geodesic line preserves `Metric.IsQuasiGeodesicLine`. -/
theorem IsQuasiGeodesicLine.reverse (h : IsQuasiGeodesicLine lam c γ) :
    IsQuasiGeodesicLine lam c (fun t ↦ γ (-t)) :=
  ⟨h.1, h.2.1, fun s t ↦ by simpa only [neg_sub_neg, abs_sub_comm] using h.2.2 (-s) (-t)⟩

/-- Every geodesic ray is a $(1, 0)$-quasi-geodesic ray. -/
theorem IsGeodesicRay.isQuasiGeodesicRay (h : IsGeodesicRay γ) :
    IsQuasiGeodesicRay 1 0 γ := ⟨le_rfl, le_rfl, fun s hs t ht ↦ by rw [h s hs t ht]; simp⟩

/-- Every geodesic line is a $(1, 0)$-quasi-geodesic line. -/
theorem IsGeodesicLine.isQuasiGeodesicLine (h : IsGeodesicLine γ) :
    IsQuasiGeodesicLine 1 0 γ := ⟨le_rfl, le_rfl, fun s t ↦ by rw [h s t]; simp⟩

/-- Extracting a geodesic segment from a geodesic ray on $[a, b] \subseteq [0, \infty)$. -/
theorem IsGeodesicRay.isGeodesicSegment (h : IsGeodesicRay γ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : IsGeodesicSegment (fun t ↦ γ (a + t * (b - a))) (γ a) (γ b) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    rw [h _ (add_nonneg ha (mul_nonneg hs.1 hba)) _ (add_nonneg ha (mul_nonneg ht.1 hba)),
      h a ha b (ha.trans hab), show a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) by
        ring, abs_mul, abs_of_nonneg hba, abs_sub_comm a b, abs_of_nonneg hba]

/-- Extracting a geodesic segment from a geodesic line on $[a, b]$. -/
theorem IsGeodesicLine.isGeodesicSegment (h : IsGeodesicLine γ) {a b : ℝ} (hab : a ≤ b) :
    IsGeodesicSegment (fun t ↦ γ (a + t * (b - a))) (γ a) (γ b) where
  source := by simp
  target := by simp
  dist_eq s _ t _ := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    rw [h, h a b, show a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) by ring,
      abs_mul, abs_of_nonneg hba, abs_sub_comm a b, abs_of_nonneg hba]

/-- Positive geodesic ray extracted from a geodesic line starting at $a \in \mathbb{R}$. -/
theorem IsGeodesicLine.isGeodesicRay_pos (h : IsGeodesicLine γ) (a : ℝ) :
    IsGeodesicRay (fun t ↦ γ (a + t)) :=
  fun s _ t _ ↦ by simpa only [add_sub_add_left_eq_sub] using h (a + s) (a + t)

/-- Negative geodesic ray extracted from a geodesic line starting at $a \in \mathbb{R}$. -/
theorem IsGeodesicLine.isGeodesicRay_neg (h : IsGeodesicLine γ) (a : ℝ) :
    IsGeodesicRay (fun t ↦ γ (a - t)) :=
  fun s _ t _ ↦ by simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using h (a - s) (a - t)

/-- Reversing a geodesic line preserves `Metric.IsGeodesicLine`. -/
theorem IsGeodesicLine.reverse (h : IsGeodesicLine γ) : IsGeodesicLine (fun t ↦ γ (-t)) :=
  fun s t ↦ by simpa only [neg_sub_neg, abs_sub_comm] using h (-s) (-t)

end RaysAndLines

/-! ### Private Gromov-product and thin-triangle helpers -/

section Helpers

private lemma abs_gromovProduct_sub_basepoint_le {X : Type*} [PseudoMetricSpace X]
    (o₁ o₂ x y : X) : |gromovProduct o₁ x y - gromovProduct o₂ x y| ≤ dist o₁ o₂ := by
  rw [gromovProduct_eq, gromovProduct_eq, abs_le]
  have h1 := dist_triangle o₁ o₂ x; have h2 := dist_triangle o₁ o₂ y
  have h3 := dist_triangle o₂ o₁ x; have h4 := dist_triangle o₂ o₁ y
  rw [dist_comm o₂ o₁] at h3 h4; exact ⟨by linarith, by linarith⟩

private lemma gromovProduct_le_dist_mem_geodesic {X : Type*} [PseudoMetricSpace X]
    {x y : X} {σ : ℝ → X} (hσ : IsGeodesicSegment σ x y) (w : X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : gromovProduct w x y ≤ dist w (σ t) := by
  have h1 := dist_triangle w (σ t) x; have h2 := dist_triangle w (σ t) y
  rw [dist_comm (σ t) x, hσ.dist_source_apply ht] at h1
  rw [hσ.dist_apply_target ht] at h2; rw [gromovProduct_eq]; linarith

private lemma dist_geodesic_mem_le_of_gromovProduct {X : Type*} [PseudoMetricSpace X]
    {x y : X} {σ : ℝ → X} (hσ : IsGeodesicSegment σ x y) (w : X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : X} {r : ℝ}
    (hdp : dist p (σ t) ≤ r) (hgp : dist w p + r < gromovProduct w x y) : False :=
  absurd (gromovProduct_le_dist_mem_geodesic hσ w ht) (by linarith [dist_triangle w p (σ t)])

private lemma isGromovSeq_change_basepoint {X : Type*} [PseudoMetricSpace X]
    {o₁ o₂ : X} {u : ℕ → X} (hu : IsGromovSeq o₁ u) : IsGromovSeq o₂ u := fun M ↦
  let ⟨N, hN⟩ := hu (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o₁ o₂ (u m) (u n))).1
    linarith [hN m hm n hn]⟩

private lemma gromovSeqEquiv_change_basepoint {X : Type*} [PseudoMetricSpace X]
    {o₁ o₂ : X} {u v : ℕ → X} (huv : GromovSeqEquiv o₁ u v) :
    GromovSeqEquiv o₂ u v := fun M ↦
  let ⟨N, hN⟩ := huv (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o₁ o₂ (u m) (v n))).1
    linarith [hN m hm n hn]⟩

private lemma isDeltaHyperbolic_of_isGromovHyperbolicWith {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) : IsDeltaHyperbolic X δ :=
  isDeltaHyperbolic_iff.mpr (isGromovHyperbolicWith_iff.mp hδ)

private lemma isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) : IsRipsHyperbolic X (4 * δ) :=
  ((isDeltaHyperbolic_of_isGromovHyperbolicWith hδ).isThinHyperbolic).isRipsHyperbolic

private lemma geodesic_mem_of_isRipsHyperbolic_avoid {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hrips : IsRipsHyperbolic X δ) {a b c : X} {σab σbc σac : ℝ → X}
    (hab : IsGeodesicSegment σab a b) (hbc : IsGeodesicSegment σbc b c)
    (hac : IsGeodesicSegment σac a c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {w : X} (hgp : dist w (σab t) + δ < gromovProduct w b c) :
    ∃ r ∈ Icc (0 : ℝ) 1, dist (σab t) (σac r) ≤ δ := by
  obtain ⟨q, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, hq⟩ :=
    (hrips.2 a b c σab σbc σac hab hbc hac).2.1 t ht
  · exact ⟨r, hr, hq⟩
  · exact False.elim (dist_geodesic_mem_le_of_gromovProduct hbc w hr hq hgp)

private lemma le_of_hyperbolic_min_left {a b c δ : ℝ} (h : min a b - δ ≤ c) (ha : c + δ < a) :
    b ≤ c + δ := (min_le_iff.mp (sub_le_iff_le_add.mp h)).resolve_left (not_le_of_gt ha)

private lemma le_of_hyperbolic_min_right {a b c δ : ℝ} (h : min a b - δ ≤ c) (hb : c + δ < b) :
    a ≤ c + δ := (min_le_iff.mp (sub_le_iff_le_add.mp h)).resolve_right (not_le_of_gt hb)

end Helpers

/-! ### Boundary limits of quasi-geodesic rays and lines -/

section BoundaryLimits

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X] [TauCeti.IsGeodesicSpace X]

/-- Every $(\lambda, c)$-quasi-geodesic ray $\gamma$ determines a Gromov-convergent sequence
$n \mapsto \gamma(n)$ with respect to any basepoint $o \in X$. -/
theorem IsQuasiGeodesicRay.isGromovSeq {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicRay lam c γ) (o : X) :
    IsGromovSeq o (fun n : ℕ ↦ γ (n : ℝ)) := fun M ↦ by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨H, _, hmorse⟩ := hδ.morse_stability_continuous hγ.one_le hγ.nonneg
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hγ.one_le
  obtain ⟨N, hN⟩ := exists_nat_ge (lam * (M + c + H + dist o (γ 0)))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [gromovProduct_comm]; exact this n hn m hm (le_of_not_ge hmn)
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment (γ 0) (γ (n : ℝ))
  obtain ⟨t, ht, hdt⟩ := (hmorse 0 (n : ℝ) γ σ
    (hγ.isQuasiGeodesic le_rfl (Nat.cast_nonneg n)) hσ).2 (m : ℝ)
    ⟨Nat.cast_nonneg m, Nat.cast_le.mpr hmn⟩
  have h1 := dist_triangle (γ 0) (σ t) (γ (m : ℝ))
  have h2 := dist_triangle (γ (m : ℝ)) (σ t) (γ (n : ℝ))
  rw [dist_comm (σ t) (γ (m : ℝ))] at h1
  have hsum : dist (γ 0) (σ t) + dist (σ t) (γ (n : ℝ)) = dist (γ 0) (γ (n : ℝ)) := by
    rw [hσ.dist_source_apply ht, hσ.dist_apply_target ht]; ring
  have hgp0 : dist (γ 0) (γ (m : ℝ)) - H ≤
      gromovProduct (γ 0) (γ (m : ℝ)) (γ (n : ℝ)) := by
    rw [gromovProduct_eq]; linarith
  have hlow := hγ.le_dist (Nat.cast_nonneg m) le_rfl
  rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg m), dist_comm] at hlow
  have hmul : M + c + H + dist o (γ 0) ≤ lam⁻¹ * (m : ℝ) := by
    have h1' : M + c + H + dist o (γ 0) = lam⁻¹ * (lam * (M + c + H + dist o (γ 0))) := by
      field_simp [hlam_pos.ne']
    nlinarith [inv_nonneg.mpr hlam_pos.le, Nat.cast_le (α := ℝ).mpr hm]
  have hbp := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le (γ 0) o (γ (m : ℝ))
    (γ (n : ℝ)))).1
  rw [dist_comm (γ 0) o] at hbp; linarith

/-- The Gromov boundary limit $\gamma(\infty) \in \partial_\infty X$ of a quasi-geodesic ray
$\gamma$. -/
noncomputable def IsQuasiGeodesicRay.limit {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicRay lam c γ) (o : X) : GromovBoundary o :=
  GromovBoundary.mk (fun n : ℕ ↦ γ (n : ℝ)) (hγ.isGromovSeq o)

/-- Equational unfolding of `Metric.IsQuasiGeodesicRay.limit`. -/
theorem IsQuasiGeodesicRay.limit_def {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicRay lam c γ) (o : X) :
    hγ.limit o = GromovBoundary.mk (fun n : ℕ ↦ γ (n : ℝ)) (hγ.isGromovSeq o) := rfl

/-- Along a quasi-geodesic ray $\gamma$, `inl o (γ n)` converges to `inr o (hγ.limit o)`. -/
theorem IsQuasiGeodesicRay.tendsto_inl_nat_limit {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicRay lam c γ) (o : X) :
    Tendsto (fun n : ℕ ↦ GromovCompactification.inl o (γ (n : ℝ))) atTop
      (𝓝 (GromovCompactification.inr o (hγ.limit o))) := tendsto_inl_mk (hγ.isGromovSeq o)

/-- Along a quasi-geodesic ray $\gamma$, `inl o (γ t)` converges to `inr o (hγ.limit o)` as
$t \to \infty$ in $\mathbb{R}$. -/
theorem IsQuasiGeodesicRay.tendsto_inl_limit {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicRay lam c γ) (o : X) :
    Tendsto (fun t : ℝ ↦ GromovCompactification.inl o (γ t)) atTop
      (𝓝 (GromovCompactification.inr o (hγ.limit o))) := by
  rw [tendsto_inr_iff, ENNReal.tendsto_nhds_top_iff_nnreal]; intro r
  have hnat := ENNReal.tendsto_nhds_top_iff_nnreal.mp
    (tendsto_inr_iff.mp (hγ.tendsto_inl_nat_limit o))
  let r' : NNReal :=
    ⟨(r : ℝ) + (lam + c) + 1, by linarith [r.coe_nonneg, hγ.one_le, hγ.nonneg]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnat r')
  refine eventually_atTop.mpr ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  have hfl_dist : dist (γ (⌊t⌋₊ : ℝ)) (γ t) ≤ lam + c := by
    have hhi := hγ.dist_le (Nat.cast_nonneg ⌊t⌋₊) ht0
    have hdiff : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht0))]
      linarith [Nat.lt_floor_add_one t]
    linarith [mul_le_of_le_one_right (by linarith [hγ.one_le] : 0 ≤ lam) hdiff]
  have hstep := extGromovProduct_inl_le_add_dist o (γ (⌊t⌋₊ : ℝ)) (γ t)
    (GromovCompactification.inr o (hγ.limit o))
  have hr' := hN ⌊t⌋₊ (Nat.le_floor ht); rw [← ENNReal.ofReal_coe_nnreal] at hr'
  have hlt : (r : ℝ≥0∞) + ENNReal.ofReal (dist (γ (⌊t⌋₊ : ℝ)) (γ t)) <
      ENNReal.ofReal ((r : ℝ) + (lam + c) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add r.coe_nonneg dist_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [r.coe_nonneg, hγ.one_le, hγ.nonneg])).mpr
      (by linarith)
  have hlt2 := lt_of_lt_of_le (lt_trans hlt hr') hstep
  by_contra hnot; exact hlt2.not_ge (add_le_add (not_lt.mp hnot) le_rfl)

private lemma ray_hausdorff_one_side_uniform {δ lam₁ c₁ lam₂ c₂ H₁ H₂ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (hH₂ : 0 ≤ H₂)
    (hmorse₁ : ∀ (a b : ℝ) (q σ : ℝ → X), IsQuasiGeodesic lam₁ c₁ q a b →
      IsGeodesicSegment σ (q a) (q b) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (σ t) (q s) ≤ H₁) ∧
      (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (σ t) ≤ H₁))
    (hmorse₂ : ∀ (a b : ℝ) (q σ : ℝ → X), IsQuasiGeodesic lam₂ c₂ q a b →
      IsGeodesicSegment σ (q a) (q b) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (σ t) (q s) ≤ H₂) ∧
      (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (σ t) ≤ H₂))
    {γ₁ γ₂ : ℝ → X} (h₁ : IsQuasiGeodesicRay lam₁ c₁ γ₁)
    (h₂ : IsQuasiGeodesicRay lam₂ c₂ γ₂) {o : X} (hlim : h₁.limit o = h₂.limit o) :
    ∀ s ≥ 0,
      ∃ t ≥ 0, dist (γ₁ s) (γ₂ t) ≤ H₁ + H₂ + 8 * δ + dist (γ₁ 0) (γ₂ 0) := by
  have hrips := isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith hδ
  have heq_seq := gromovSeqEquiv_change_basepoint (o₂ := γ₁ 0)
    ((GromovBoundary.mk_eq_mk_iff _ _).mp hlim)
  intro s hs; obtain ⟨N₁, hN₁⟩ := heq_seq (dist (γ₁ 0) (γ₁ s) + H₁ + 4 * δ + 1)
  let n : ℕ := max N₁ ⌈s⌉₊
  have hsn : s ≤ (n : ℝ) := (Nat.le_ceil s).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hgp_n := hN₁ n (le_max_left _ _) n (le_max_left _ _)
  obtain ⟨σ₁, hσ₁⟩ := exists_isGeodesicSegment (γ₁ 0) (γ₁ (n : ℝ))
  obtain ⟨σ₂, hσ₂⟩ := exists_isGeodesicSegment (γ₂ 0) (γ₂ (n : ℝ))
  obtain ⟨σ₁₂, hσ₁₂⟩ := exists_isGeodesicSegment (γ₁ 0) (γ₂ (n : ℝ))
  obtain ⟨τ, hτ⟩ := exists_isGeodesicSegment (γ₁ (n : ℝ)) (γ₂ (n : ℝ))
  obtain ⟨τ₀, hτ₀⟩ := exists_isGeodesicSegment (γ₁ 0) (γ₂ 0)
  obtain ⟨r₁, hr₁, hdr₁⟩ := (hmorse₁ 0 (n : ℝ) γ₁ σ₁
    (h₁.isQuasiGeodesic le_rfl (Nat.cast_nonneg n)) hσ₁).2 s ⟨hs, hsn⟩
  have htri1 :
      dist (γ₁ 0) (σ₁ r₁) + 4 * δ < gromovProduct (γ₁ 0) (γ₁ (n : ℝ)) (γ₂ (n : ℝ)) := by
    linarith [dist_triangle (γ₁ 0) (γ₁ s) (σ₁ r₁)]
  obtain ⟨r₂, hr₂, hdr₂⟩ :=
    geodesic_mem_of_isRipsHyperbolic_avoid hrips hσ₁ hτ hσ₁₂ hr₁ htri1
  obtain ⟨q, ⟨r₃, hr₃, rfl⟩ | ⟨r₃, hr₃, rfl⟩, hdq⟩ :=
    (hrips.2 (γ₁ 0) (γ₂ 0) (γ₂ (n : ℝ)) τ₀ σ₂ σ₁₂ hτ₀ hσ₂ hσ₁₂).2.2.2 r₂ hr₂
  · refine ⟨0, le_rfl, ?_⟩
    have hd_q : dist (τ₀ r₃) (γ₂ 0) ≤ dist (γ₁ 0) (γ₂ 0) := by
      rw [hτ₀.dist_apply_target hr₃]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self 1 hr₃.1)
    linarith [dist_triangle4 (γ₁ s) (σ₁ r₁) (σ₁₂ r₂) (τ₀ r₃),
      dist_triangle (γ₁ s) (τ₀ r₃) (γ₂ 0), hδ.nonneg, hH₂]
  · obtain ⟨t, ht, hdt⟩ := (hmorse₂ 0 (n : ℝ) γ₂ σ₂
      (h₂.isQuasiGeodesic le_rfl (Nat.cast_nonneg n)) hσ₂).1 r₃ hr₃
    refine ⟨t, ht.1, ?_⟩
    linarith [dist_triangle4 (γ₁ s) (σ₁ r₁) (σ₁₂ r₂) (σ₂ r₃),
      dist_triangle (γ₁ s) (σ₂ r₃) (γ₂ t), dist_nonneg (x := γ₁ 0) (y := γ₂ 0)]

private lemma gromovSeqEquiv_of_hausdorff_one_side {lam₁ c₁ lam₂ c₂ : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsQuasiGeodesicRay lam₁ c₁ γ₁) (h₂ : IsQuasiGeodesicRay lam₂ c₂ γ₂)
    {K : ℝ} (hK : ∀ s ≥ 0, ∃ t ≥ 0, dist (γ₁ s) (γ₂ t) ≤ K) (o : X) :
    GromovSeqEquiv o (fun m : ℕ ↦ γ₁ (m : ℝ)) (fun n : ℕ ↦ γ₂ (n : ℝ)) := fun M ↦ by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨H₂, _, hmorse₂⟩ := hδ.morse_stability_continuous h₂.one_le h₂.nonneg
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le h₁.one_le
  have hlam₂_pos : 0 < lam₂ := zero_lt_one.trans_le h₂.one_le
  let T : ℝ := max 0 (lam₂ * (M + K + c₂ + H₂ + dist o (γ₂ 0)))
  have hT_nn : 0 ≤ T := le_max_left _ _
  let B : ℝ := lam₂ * T + c₂ + c₁ + dist (γ₁ 0) (γ₂ 0) + K
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (lam₁ * B)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge T
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  obtain ⟨tm, htm0, hdm⟩ := hK (m : ℝ) (Nat.cast_nonneg m)
  have htm_ge : T ≤ tm := by
    have hlow₁ := h₁.le_dist (Nat.cast_nonneg m) le_rfl
    rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg m), dist_comm] at hlow₁
    have hhi₂ := h₂.dist_le htm0 le_rfl
    rw [sub_zero, abs_of_nonneg htm0, dist_comm] at hhi₂
    have htri := dist_triangle4 (γ₁ 0) (γ₂ 0) (γ₂ tm) (γ₁ (m : ℝ))
    rw [dist_comm (γ₂ tm) (γ₁ (m : ℝ))] at htri
    have hB : B = lam₁⁻¹ * (lam₁ * B) := by field_simp [hlam₁_pos.ne']
    have hm_ge : B ≤ lam₁⁻¹ * (m : ℝ) := by
      nlinarith [inv_nonneg.mpr hlam₁_pos.le,
        Nat.cast_le (α := ℝ).mpr ((le_max_left _ _).trans hm)]
    exact (mul_le_mul_iff_right₀ hlam₂_pos).mp (by linarith)
  let u : ℝ := max tm (n : ℝ); let w : ℝ := min tm (n : ℝ)
  have hw_ge_T : T ≤ w :=
    le_min htm_ge (hN₂.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hw_mem : w ∈ Icc (0 : ℝ) u := ⟨hT_nn.trans hw_ge_T, min_le_max⟩
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment (γ₂ 0) (γ₂ u)
  obtain ⟨r, hr, hdr⟩ := (hmorse₂ 0 u γ₂ σ
    (h₂.isQuasiGeodesic le_rfl (hT_nn.trans (hw_ge_T.trans hw_mem.2))) hσ).2 w hw_mem
  have hsum : dist (γ₂ 0) (σ r) + dist (σ r) (γ₂ u) = dist (γ₂ 0) (γ₂ u) := by
    rw [hσ.dist_source_apply hr, hσ.dist_apply_target hr]; ring
  have hgp_w :
      dist (γ₂ 0) (γ₂ w) - H₂ ≤ gromovProduct (γ₂ 0) (γ₂ tm) (γ₂ (n : ℝ)) := by
    rcases le_total tm (n : ℝ) with htn | hnt
    · have hw_eq : w = tm := min_eq_left htn; have hu_eq : u = (n : ℝ) := max_eq_right htn
      rw [hw_eq] at hdr ⊢; rw [hu_eq] at hsum
      have h1 := dist_triangle (γ₂ 0) (σ r) (γ₂ tm)
      have h2 := dist_triangle (γ₂ tm) (σ r) (γ₂ (n : ℝ))
      rw [dist_comm (σ r) (γ₂ tm)] at h1; rw [gromovProduct_eq]; linarith
    · have hw_eq : w = (n : ℝ) := min_eq_right hnt; have hu_eq : u = tm := max_eq_left hnt
      rw [hw_eq] at hdr ⊢; rw [hu_eq] at hsum
      have h1 := dist_triangle (γ₂ 0) (σ r) (γ₂ (n : ℝ))
      have h2 := dist_triangle (γ₂ (n : ℝ)) (σ r) (γ₂ tm)
      rw [dist_comm (σ r) (γ₂ (n : ℝ))] at h1
      rw [gromovProduct_comm, gromovProduct_eq]; linarith
  have hlow₂ := h₂.le_dist (hT_nn.trans hw_ge_T) le_rfl
  rw [sub_zero, abs_of_nonneg (hT_nn.trans hw_ge_T), dist_comm] at hlow₂
  have hmul : M + K + c₂ + H₂ + dist o (γ₂ 0) ≤ lam₂⁻¹ * w := by
    have h1' : M + K + c₂ + H₂ + dist o (γ₂ 0) =
        lam₂⁻¹ * (lam₂ * (M + K + c₂ + H₂ + dist o (γ₂ 0))) := by
      field_simp [hlam₂_pos.ne']
    nlinarith [inv_nonneg.mpr hlam₂_pos.le,
      le_max_right (0 : ℝ) (lam₂ * (M + K + c₂ + H₂ + dist o (γ₂ 0)))]
  have hbp := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le (γ₂ 0) o (γ₂ tm)
    (γ₂ (n : ℝ)))).1
  rw [dist_comm (γ₂ 0) o] at hbp
  have hdiff := gromovProduct_sub_le_dist o (γ₂ tm) (γ₁ (m : ℝ)) (γ₂ (n : ℝ))
  rw [dist_comm (γ₂ tm) (γ₁ (m : ℝ))] at hdiff; linarith

/-- Two quasi-geodesic rays have the same Gromov boundary limit if and only if their images have
finite Hausdorff distance. -/
theorem IsQuasiGeodesicRay.limit_eq_iff_hausdorff_bdd {lam₁ c₁ lam₂ c₂ : ℝ}
    {γ₁ γ₂ : ℝ → X} (h₁ : IsQuasiGeodesicRay lam₁ c₁ γ₁)
    (h₂ : IsQuasiGeodesicRay lam₂ c₂ γ₂) (o : X) :
    h₁.limit o = h₂.limit o ↔
      ∃ K : ℝ, (∀ s ≥ 0, ∃ t ≥ 0, dist (γ₁ s) (γ₂ t) ≤ K) ∧
        (∀ t ≥ 0, ∃ s ≥ 0, dist (γ₂ t) (γ₁ s) ≤ K) := by
  constructor
  · intro hlim
    obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
    obtain ⟨H₁, hH₁, hm₁⟩ := hδ.morse_stability_continuous h₁.one_le h₁.nonneg
    obtain ⟨H₂, hH₂, hm₂⟩ := hδ.morse_stability_continuous h₂.one_le h₂.nonneg
    refine ⟨H₁ + H₂ + 8 * δ + dist (γ₁ 0) (γ₂ 0),
      ray_hausdorff_one_side_uniform hδ hH₂ hm₁ hm₂ h₁ h₂ hlim, ?_⟩
    simpa only [add_comm H₂ H₁, dist_comm (γ₂ 0) (γ₁ 0)] using
      ray_hausdorff_one_side_uniform hδ hH₁ hm₂ hm₁ h₂ h₁ hlim.symm
  · rintro ⟨K, hK₁, _⟩
    exact (GromovBoundary.mk_eq_mk_iff _ _).mpr
      (gromovSeqEquiv_of_hausdorff_one_side h₁ h₂ hK₁ o)

/-- The positive Gromov boundary limit $\gamma(+\infty)$ of a bi-infinite quasi-geodesic line. -/
noncomputable def IsQuasiGeodesicLine.posLimit {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicLine lam c γ) (o : X) : GromovBoundary o :=
  (hγ.isQuasiGeodesicRay_pos 0).limit o

/-- The negative Gromov boundary limit $\gamma(-\infty)$ of a bi-infinite quasi-geodesic line. -/
noncomputable def IsQuasiGeodesicLine.negLimit {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicLine lam c γ) (o : X) : GromovBoundary o :=
  (hγ.isQuasiGeodesicRay_neg 0).limit o

/-- Equational unfolding of `Metric.IsQuasiGeodesicLine.posLimit`. -/
theorem IsQuasiGeodesicLine.posLimit_def {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicLine lam c γ) (o : X) :
    hγ.posLimit o = (hγ.isQuasiGeodesicRay_pos 0).limit o := rfl

/-- Equational unfolding of `Metric.IsQuasiGeodesicLine.negLimit`. -/
theorem IsQuasiGeodesicLine.negLimit_def {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicLine lam c γ) (o : X) :
    hγ.negLimit o = (hγ.isQuasiGeodesicRay_neg 0).limit o := rfl

/-- The positive and negative boundary endpoints of any bi-infinite quasi-geodesic line are
distinct. -/
theorem IsQuasiGeodesicLine.posLimit_ne_negLimit {lam c : ℝ} {γ : ℝ → X}
    (hγ : IsQuasiGeodesicLine lam c γ) (o : X) : hγ.posLimit o ≠ hγ.negLimit o := by
  intro heq
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨H, _, hmorse⟩ := hδ.morse_stability_continuous hγ.one_le hγ.nonneg
  obtain ⟨N, hN⟩ := ((GromovBoundary.mk_eq_mk_iff _ _).mp heq) (H + dist o (γ 0) + 1)
  have hgp := hN N le_rfl N le_rfl; simp only [zero_add, zero_sub] at hgp
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment (γ (-(N : ℝ))) (γ (N : ℝ))
  obtain ⟨t, ht, hdt⟩ := (hmorse (-(N : ℝ)) (N : ℝ) γ σ
    (hγ.isQuasiGeodesic (by linarith [Nat.cast_nonneg (α := ℝ) N])) hσ).2 0
    ⟨neg_nonpos.mpr (Nat.cast_nonneg N), Nat.cast_nonneg N⟩
  have h1 := dist_triangle (γ (-(N : ℝ))) (σ t) (γ 0)
  have h2 := dist_triangle (γ 0) (σ t) (γ (N : ℝ))
  rw [dist_comm (γ 0) (σ t)] at hdt h2
  have hsum : dist (γ (-(N : ℝ))) (σ t) + dist (σ t) (γ (N : ℝ)) =
      dist (γ (-(N : ℝ))) (γ (N : ℝ)) := by
    rw [hσ.dist_source_apply ht, hσ.dist_apply_target ht]; ring
  have hgp0 : gromovProduct (γ 0) (γ (N : ℝ)) (γ (-(N : ℝ))) ≤ H := by
    rw [gromovProduct_eq, dist_comm (γ (N : ℝ)) (γ (-(N : ℝ))),
      dist_comm (γ 0) (γ (-(N : ℝ)))]; linarith
  have hbp := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o (γ 0) (γ (N : ℝ))
    (γ (-(N : ℝ))))).1
  linarith

end BoundaryLimits

/-! ### Existence of $(1, 20\delta)$-quasi-geodesic rays and lines in non-proper spaces -/

section Existence

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X] [TauCeti.IsGeodesicSpace X]

omit [IsGromovHyperbolic X] in
private lemma exists_ray_from_seq {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (x : X) {u : ℕ → X} (hu : IsGromovSeq x u) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → X), IsQuasiGeodesicRay 1 (4 * δ) γ ∧
      StrictMono φ ∧ γ 0 = x ∧ (∀ t ≥ 0, dist x (γ t) = t) ∧
      (∀ t ≥ 0, gromovProduct x (γ t) (u (φ (⌊t⌋₊ + 1))) = t) ∧
      (∀ j k : ℕ, j ≤ k → (j + 1 : ℝ) ≤ gromovProduct x (u (φ j)) (u (φ k))) ∧
      GromovSeqEquiv x (fun n : ℕ ↦ γ (n : ℝ)) u := by
  classical
  let N0 : ℕ → ℕ := fun k ↦ Classical.choose (hu ((k + 1 : ℝ)))
  let Nmono : ℕ → ℕ := Nat.rec (N0 0) (fun k acc ↦ max acc (N0 (k + 1)))
  have hNmono_le : ∀ k, N0 k ≤ Nmono k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  let φ : ℕ → ℕ := Nat.rec (Nmono 0) (fun k acc ↦ max (acc + 1) (Nmono (k + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ k, Nmono k ≤ φ k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have hφ_gp : ∀ j k : ℕ, j ≤ k →
      (j + 1 : ℝ) ≤ gromovProduct x (u (φ j)) (u (φ k)) := fun j k hjk ↦
    (Classical.choose_spec (hu ((j + 1 : ℝ)))) (φ j) ((hNmono_le j).trans (hφ_ge j))
      (φ k) ((hNmono_le j).trans ((hφ_ge j).trans (hφ_strict.monotone hjk)))
  let v : ℕ → X := fun k ↦ u (φ k)
  choose σ hσ using fun k : ℕ ↦ exists_isGeodesicSegment x (v (k + 1))
  have hv_dist : ∀ k : ℕ, (k + 1 : ℝ) ≤ dist x (v (k + 1)) := fun k ↦ by
    have h := hφ_gp (k + 1) (k + 1) le_rfl; rw [gromovProduct_self] at h; push_cast at h; linarith
  have hparam : ∀ t : ℝ, 0 ≤ t → t ∈ Icc (0 : ℝ) (dist x (v (⌊t⌋₊ + 1))) := fun t ht ↦
    ⟨ht, (Nat.lt_floor_add_one t).le.trans (hv_dist ⌊t⌋₊)⟩
  let param : ℝ → ℝ := fun t ↦ if dist x (v (⌊t⌋₊ + 1)) = 0 then 0 else t / dist x (v (⌊t⌋₊ + 1))
  let γ : ℝ → X := fun t ↦ if t ≤ 0 then x else σ ⌊t⌋₊ (param t)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_dist : ∀ t ≥ 0, dist x (γ t) = t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [γ]
    · simp only [γ, not_le.mpr ht_pos, ↓reduceIte]
      exact (geodesicSegment_source_param_spec (hσ ⌊t⌋₊) (hparam t ht)).2.1
  have hγ_gp : ∀ t ≥ 0, gromovProduct x (γ t) (v (⌊t⌋₊ + 1)) = t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [γ]
    · have hp := geodesicSegment_source_param_spec (hσ ⌊t⌋₊) (hparam t ht)
      simp only [γ, not_le.mpr ht_pos, ↓reduceIte]; rw [gromovProduct_eq]
      change (dist x (σ ⌊t⌋₊ (param t)) + dist x (v (⌊t⌋₊ + 1)) -
        dist (σ ⌊t⌋₊ (param t)) (v (⌊t⌋₊ + 1))) / 2 = t
      rw [hp.2.1, hp.2.2]; ring
  have hthin := (isDeltaHyperbolic_of_isGromovHyperbolicWith hδ).isThinHyperbolic
  have hγ_qg : IsQuasiGeodesicRay 1 (4 * δ) γ := by
    refine ⟨le_rfl, by linarith [hδ.nonneg], fun s hs t ht ↦ ?_⟩
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    rcases hs.eq_or_lt with rfl | hs_pos
    · rw [hγ0, hγ_dist t ht, zero_sub, abs_neg, abs_of_nonneg ht, inv_one, one_mul]
      exact ⟨by linarith [hδ.nonneg], by linarith [hδ.nonneg]⟩
    have ht_pos : 0 < t := hs_pos.trans_le hst
    have hfl_le : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
    have hp_s := geodesicSegment_source_param_spec (hσ ⌊s⌋₊) (hparam s hs)
    have hp_t := geodesicSegment_source_param_spec (hσ ⌊t⌋₊) (hparam t ht)
    rcases hfl_le.eq_or_lt with hfl_eq | hfl_lt
    · have hp_s' := geodesicSegment_source_param_spec (hσ ⌊t⌋₊) (hfl_eq ▸ hparam s hs)
      have hdeq : dist (γ s) (γ t) = |s - t| := by
        simp only [γ, not_le.mpr hs_pos, not_le.mpr ht_pos, ↓reduceIte]
        have hps_eq : param s =
            if dist x (v (⌊t⌋₊ + 1)) = 0 then 0 else s / dist x (v (⌊t⌋₊ + 1)) := by
          simp only [param, hfl_eq]
        rw [hfl_eq, hps_eq, dist_geodesicSegment_eq_abs_sub_source (hσ ⌊t⌋₊) hp_s'.1 hp_t.1]
        change |dist x (σ ⌊t⌋₊ _) - dist x (σ ⌊t⌋₊ _)| = |s - t|
        rw [hp_s'.2.1, hp_t.2.1]
      rw [hdeq, inv_one, one_mul]; exact ⟨by linarith [hδ.nonneg], by linarith [hδ.nonneg]⟩
    · have hp_st := geodesicSegment_source_param_spec (hσ ⌊t⌋₊) ⟨hs, hst.trans (hparam t ht).2⟩
      set z := σ ⌊t⌋₊
        (if dist x (v (⌊t⌋₊ + 1)) = 0 then 0 else s / dist x (v (⌊t⌋₊ + 1)))
      obtain ⟨τ, hτ⟩ := exists_isGeodesicSegment (v (⌊s⌋₊ + 1)) (v (⌊t⌋₊ + 1))
      have htri :=
        hthin.2 x (v (⌊s⌋₊ + 1)) (v (⌊t⌋₊ + 1)) (σ ⌊s⌋₊) τ (σ ⌊t⌋₊) (hσ ⌊s⌋₊) hτ (hσ ⌊t⌋₊)
      have hgp_jk : s ≤ gromovProduct x (v (⌊s⌋₊ + 1)) (v (⌊t⌋₊ + 1)) := by
        have h1 := hφ_gp (⌊s⌋₊ + 1) (⌊t⌋₊ + 1) (Nat.succ_le_succ hfl_lt.le)
        push_cast at h1; linarith [(Nat.lt_floor_add_one s).le]
      have hdz : dist (γ s) z ≤ 4 * δ := by
        simp only [γ, not_le.mpr hs_pos, ↓reduceIte]
        exact htri.2.1 (param s) hp_s.1 _ hp_st.1 (hp_s.2.1.trans hp_st.2.1.symm)
          (hp_s.2.1.symm ▸ hgp_jk)
      have hzt : dist z (γ t) = |s - t| := by
        simp only [γ, not_le.mpr ht_pos, ↓reduceIte]
        rw [dist_geodesicSegment_eq_abs_sub_source (hσ ⌊t⌋₊) hp_st.1 hp_t.1, hp_st.2.1, hp_t.2.1]
      have hd1 := dist_triangle (γ s) z (γ t); have hd2 := dist_triangle z (γ s) (γ t)
      rw [dist_comm z (γ s)] at hd2; rw [inv_one, one_mul]; exact ⟨by linarith, by linarith⟩
  have heqv : GromovSeqEquiv x (fun n : ℕ ↦ γ (n : ℝ)) u := fun M ↦ by
    obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (M + δ)); obtain ⟨N₁, hN₁⟩ := hu (M + δ)
    refine ⟨max K N₁, fun m hm n hn ↦ ?_⟩
    have hgm : M + δ ≤ gromovProduct x (γ (m : ℝ)) (v (m + 1)) := by
      have hgp_m := hγ_gp (m : ℝ) (Nat.cast_nonneg m); rw [Nat.floor_natCast] at hgp_m; rw [hgp_m]
      exact ((le_max_right 1 (M + δ)).trans hK).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hm))
    have hvn : M + δ ≤ gromovProduct x (v (m + 1)) (u n) :=
      hN₁ (φ (m + 1)) ((le_max_right K N₁).trans
        (hm.trans ((Nat.le_succ m).trans (hφ_strict.id_le (m + 1)))))
        n ((le_max_right K N₁).trans hn)
    linarith [hδ.le_gromovProduct x (γ (m : ℝ)) (v (m + 1)) (u n), le_min hgm hvn]
  exact ⟨φ, γ, hγ_qg, hφ_strict, hγ0, hγ_dist, hγ_gp, hφ_gp, heqv⟩

/-- In any (possibly non-proper) $\delta$-hyperbolic geodesic space, for every $x \in X$ and
every boundary point $p \in \partial_\infty X$, there exists a $(1, 20\delta)$-quasi-geodesic ray
$\gamma$ starting at $\gamma(0) = x$ with boundary limit $p$. -/
theorem IsGromovHyperbolicWith.exists_quasiGeodesicRay_to
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) {o : X} (x : X) (p : GromovBoundary o) :
    ∃ (γ : ℝ → X) (hγ : IsQuasiGeodesicRay 1 (20 * δ) γ), γ 0 = x ∧ hγ.limit o = p := by
  obtain ⟨u, hu, rfl⟩ := p.exists_rep
  obtain ⟨_, γ, hγ, _, hγ0, _, _, _, heqv⟩ :=
    exists_ray_from_seq hδ x (isGromovSeq_change_basepoint hu)
  exact ⟨γ, hγ.mono le_rfl (by linarith [hδ.nonneg]), hγ0,
    (GromovBoundary.mk_eq_mk_iff _ _).mpr (gromovSeqEquiv_change_basepoint heqv)⟩

omit [IsGromovHyperbolic X] [TauCeti.IsGeodesicSpace X] in
private lemma exists_gromovProduct_upper_bound_of_ne {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u v : ℕ → X} (hu : IsGromovSeq o u) (hv : IsGromovSeq o v)
    (hne : ¬ GromovSeqEquiv o u v) :
    ∃ (M : ℝ) (N : ℕ), ∀ m ≥ N, ∀ n ≥ N, gromovProduct o (u m) (v n) ≤ M := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ N : ℕ, ∃ m ≥ N, ∃ n ≥ N, gromovProduct o (u m) (v n) < M₀ :=
    by by_contra h; push Not at h; exact hne h
  obtain ⟨N₁, hN₁⟩ := hu (M₀ + 2 * δ + 1); obtain ⟨N₂, hN₂⟩ := hv (M₀ + 2 * δ + 1)
  obtain ⟨m₀, hm₀, n₀, hn₀, hlt⟩ := hM₀ (max N₁ N₂)
  refine ⟨M₀ + 2 * δ, max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hu1 := hN₁ m₀ ((le_max_left _ _).trans hm₀) m ((le_max_left _ _).trans hm)
  have hv1 := hN₂ n ((le_max_right _ _).trans hn) n₀ ((le_max_right _ _).trans hn₀)
  have hmid := le_of_hyperbolic_min_left (hδ.le_gromovProduct o (u m₀) (u m) (v n₀))
    (by linarith [hδ.nonneg])
  linarith [le_of_hyperbolic_min_right (hδ.le_gromovProduct o (u m) (v n) (v n₀))
    (by linarith [hδ.nonneg])]

/-- In any (possibly non-proper) $\delta$-hyperbolic geodesic space, any two distinct boundary
points $p \neq q$ are joined by a bi-infinite $(1, 20\delta)$-quasi-geodesic line $\gamma$ with
$\gamma(+\infty) = p$ and $\gamma(-\infty) = q$. -/
theorem IsGromovHyperbolicWith.exists_quasiGeodesicLine_between
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) {o : X} {p q : GromovBoundary o}
    (hpq : p ≠ q) :
    ∃ (γ : ℝ → X) (hγ : IsQuasiGeodesicLine 1 (20 * δ) γ),
      hγ.posLimit o = p ∧ hγ.negLimit o = q := by
  obtain ⟨u₀, hu₀, rfl⟩ := p.exists_rep; obtain ⟨v₀, hv₀, rfl⟩ := q.exists_rep
  have hne : ¬ GromovSeqEquiv o u₀ v₀ := fun h ↦ hpq ((GromovBoundary.mk_eq_mk_iff _ _).mpr h)
  obtain ⟨M, N₀, hM⟩ := exists_gromovProduct_upper_bound_of_ne hδ hu₀ hv₀ hne
  obtain ⟨N₁, hN₁⟩ := hu₀ (M + 10 * δ + 10); obtain ⟨N₂, hN₂⟩ := hv₀ (M + 10 * δ + 10)
  let N := max N₀ (max N₁ N₂)
  let u : ℕ → X := fun n ↦ u₀ (N + n); let v : ℕ → X := fun n ↦ v₀ (N + n)
  have hu : IsGromovSeq o u := fun R ↦
    let ⟨K, hK⟩ := hu₀ R; ⟨K, fun m hm n hn ↦ hK (N + m) (by omega) (N + n) (by omega)⟩
  have hv : IsGromovSeq o v := fun R ↦
    let ⟨K, hK⟩ := hv₀ R; ⟨K, fun m hm n hn ↦ hK (N + m) (by omega) (N + n) (by omega)⟩
  have hu_eq : GromovBoundary.mk u hu = GromovBoundary.mk u₀ hu₀ :=
    (GromovBoundary.mk_eq_mk_iff _ _).mpr fun R ↦
      let ⟨K, hK⟩ := hu₀ R; ⟨K, fun m hm n hn ↦ hK (N + m) (by omega) n hn⟩
  have hv_eq : GromovBoundary.mk v hv = GromovBoundary.mk v₀ hv₀ :=
    (GromovBoundary.mk_eq_mk_iff _ _).mpr fun R ↦
      let ⟨K, hK⟩ := hv₀ R; ⟨K, fun m hm n hn ↦ hK (N + m) (by omega) n hn⟩
  have huv_bd : ∀ m n : ℕ, gromovProduct o (u m) (v n) ≤ M := fun m n ↦
    hM (N + m) (by omega) (N + n) (by omega)
  have huu_lo : ∀ m n : ℕ, M + 10 * δ + 10 ≤ gromovProduct o (u m) (u n) := fun m n ↦
    hN₁ (N + m) (by omega) (N + n) (by omega)
  have hvv_lo : ∀ m n : ℕ, M + 10 * δ + 10 ≤ gromovProduct o (v m) (v n) := fun m n ↦
    hN₂ (N + m) (by omega) (N + n) (by omega)
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment (v 0) (u 0)
  obtain ⟨rx, hrx, hdx_v, hdx_u⟩ := exists_mem_Icc_dist_source_eq hσ
    ⟨gromovProduct_nonneg _ _ _, gromovProduct_le_dist_right _ _ _⟩
  let x : X := σ rx
  have hthin := (isDeltaHyperbolic_of_isGromovHyperbolicWith hδ).isThinHyperbolic
  obtain ⟨σov, hσov⟩ := exists_isGeodesicSegment o (v 0)
  obtain ⟨σou, hσou⟩ := exists_isGeodesicSegment o (u 0)
  obtain ⟨ry, hry, hdy_o, hdy_v⟩ := exists_mem_Icc_dist_source_eq hσov
    ⟨gromovProduct_nonneg o (v 0) (u 0), gromovProduct_le_dist_left o (v 0) (u 0)⟩
  have hdx_y : dist x (σov ry) ≤ 4 * δ := by
    have heq_v : dist (v 0) (σov ry) = dist (v 0) x := by
      change dist (v 0) (σov ry) = dist (v 0) (σ rx)
      rw [dist_comm (v 0) (σov ry), hdy_v, hdx_v, gromovProduct_eq o (v 0) (u 0),
        gromovProduct_eq (v 0) o (u 0), dist_comm (v 0) o, dist_comm (v 0) (u 0)]; ring
    rw [dist_comm x (σov ry)]
    exact (hthin.2 o (v 0) (u 0) σov σ σou hσov hσ hσou).2.2.1 ry hry rx hrx heq_v
      (heq_v ▸ hdx_v.le)
  have hox : dist o x ≤ M + 4 * δ := by
    have htri := dist_triangle o (σov ry) x; rw [dist_comm (σov ry) x] at htri
    linarith [huv_bd 0 0, gromovProduct_comm o (u 0) (v 0)]
  have hx_gp0 : gromovProduct x (u 0) (v 0) = 0 := by
    rw [gromovProduct_eq, dist_comm x (v 0), hdx_v, hdx_u, dist_comm (u 0) (v 0)]; ring
  have hx_uv : ∀ m n : ℕ, gromovProduct x (u m) (v n) ≤ 2 * δ := fun m n ↦ by
    have hbp_u := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o x (u 0) (u m))).1
    have hbp_v := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o x (v n) (v 0))).1
    have hxu : 6 * δ + 10 ≤ gromovProduct x (u 0) (u m) := by linarith [huu_lo 0 m]
    have hxv : 6 * δ + 10 ≤ gromovProduct x (v n) (v 0) := by linarith [hvv_lo n 0]
    have hxu_v0 := le_of_hyperbolic_min_left (hδ.le_gromovProduct x (u 0) (u m) (v 0))
      (by linarith [hδ.nonneg])
    linarith [le_of_hyperbolic_min_right (hδ.le_gromovProduct x (u m) (v n) (v 0))
      (by linarith [hδ.nonneg])]
  obtain ⟨φ₁, γPos, hγPos, _, hγPos0, hγPos_dist, hγPos_gp, _, heqvPos⟩ :=
    exists_ray_from_seq hδ x (isGromovSeq_change_basepoint hu)
  obtain ⟨φ₂, γNeg, hγNeg, _, hγNeg0, hγNeg_dist, hγNeg_gp, _, heqvNeg⟩ :=
    exists_ray_from_seq hδ x (isGromovSeq_change_basepoint hv)
  have hgp_cross : ∀ s ≥ 0, ∀ t ≥ 0, gromovProduct x (γPos s) (γNeg t) ≤ 4 * δ :=
    fun s hs t ht ↦ by
    rcases le_or_gt s (3 * δ) with hs_le | hs_gt
    · exact (gromovProduct_le_dist_left x (γPos s) (γNeg t)).trans
        (by rw [hγPos_dist s hs]; linarith)
    rcases le_or_gt t (4 * δ) with ht_le | ht_gt
    · exact (gromovProduct_le_dist_right x (γPos s) (γNeg t)).trans
        (by rw [hγNeg_dist t ht]; linarith)
    set u_s := u (φ₁ (⌊s⌋₊ + 1)); set v_t := v (φ₂ (⌊t⌋₊ + 1))
    have h_uv_bd : gromovProduct x u_s v_t ≤ 2 * δ :=
      hx_uv (φ₁ (⌊s⌋₊ + 1)) (φ₂ (⌊t⌋₊ + 1))
    have h1 := hδ.le_gromovProduct x u_s (γPos s) v_t
    rw [gromovProduct_comm x u_s (γPos s), hγPos_gp s hs] at h1
    have h_sv : gromovProduct x (γPos s) v_t ≤ 3 * δ := by
      linarith [le_of_hyperbolic_min_left h1 (by linarith)]
    have h2 := hδ.le_gromovProduct x v_t (γNeg t) (γPos s)
    rw [gromovProduct_comm x v_t (γNeg t), hγNeg_gp t ht, gromovProduct_comm x v_t (γPos s),
      gromovProduct_comm x (γNeg t) (γPos s)] at h2
    linarith [le_of_hyperbolic_min_left h2 (by linarith)]
  let γ : ℝ → X := fun t ↦ if 0 ≤ t then γPos t else γNeg (-t)
  have hγ_line : IsQuasiGeodesicLine 1 (8 * δ) γ := by
    refine ⟨le_rfl, by linarith [hδ.nonneg], fun s t ↦ ?_⟩
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
    rw [inv_one, one_mul]
    rcases le_or_gt 0 s with hs | hs
    · have ht : 0 ≤ t := hs.trans hst; simp only [γ, hs, ht, ↓reduceIte]
      have h := hγPos.2.2 s hs t ht; rw [inv_one, one_mul] at h
      exact ⟨by linarith [hδ.nonneg], by linarith [hδ.nonneg]⟩
    · rcases le_or_gt 0 t with ht | ht
      · simp only [γ, not_le.mpr hs, ht, ↓reduceIte]
        have hcross := hgp_cross t ht (-s) (neg_nonneg.mpr hs.le)
        have hds := hγNeg_dist (-s) (neg_nonneg.mpr hs.le); have hdt := hγPos_dist t ht
        have hgp_eq := gromovProduct_eq x (γPos t) (γNeg (-s))
        rw [dist_comm (γNeg (-s)) (γPos t), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact ⟨by linarith [hδ.nonneg],
          by linarith [hδ.nonneg, gromovProduct_nonneg x (γPos t) (γNeg (-s))]⟩
      · simp only [γ, not_le.mpr hs, not_le.mpr ht, ↓reduceIte]
        have h := hγNeg.2.2 (-s) (neg_nonneg.mpr hs.le) (-t) (neg_nonneg.mpr ht.le)
        rw [inv_one, one_mul, show -s - -t = -(s - t) by ring, abs_neg] at h
        exact ⟨by linarith [hδ.nonneg], by linarith [hδ.nonneg]⟩
  have hγ_20 : IsQuasiGeodesicLine 1 (20 * δ) γ :=
    hγ_line.mono le_rfl (by linarith [hδ.nonneg])
  have hpos_lim : hγ_20.posLimit o = GromovBoundary.mk u₀ hu₀ := by
    have hfun : (fun n : ℕ ↦ γ (0 + (n : ℝ))) = fun n : ℕ ↦ γPos (n : ℝ) := by
      ext n; simp [γ]
    exact ((GromovBoundary.mk_eq_mk_iff _ _).mpr
      (hfun ▸ gromovSeqEquiv_change_basepoint heqvPos)).trans hu_eq
  have hneg_lim : hγ_20.negLimit o = GromovBoundary.mk v₀ hv₀ := by
    have hfun : (fun n : ℕ ↦ γ (0 - (n : ℝ))) = fun n : ℕ ↦ γNeg (n : ℝ) := by
      ext n; cases n with
      | zero => simp [γ, hγPos0, hγNeg0]
      | succ n =>
        have hne : ¬ (0 : ℝ) ≤ 0 - ((n + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        dsimp only [γ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; congr 1; ring
    exact ((GromovBoundary.mk_eq_mk_iff _ _).mpr
      (hfun ▸ gromovSeqEquiv_change_basepoint heqvNeg)).trans hv_eq
  exact ⟨γ, hγ_20, hpos_lim, hneg_lim⟩

end Existence

/-! ### Ideal Morse stability for rays and lines -/

section IdealMorse

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X] [TauCeti.IsGeodesicSpace X]

/-- **Ideal Morse Lemma for Quasi-Geodesic Rays**: in a $\delta$-hyperbolic geodesic space, for
any $\lambda \ge 1$ and $c \ge 0$, there exists $\mu \ge 0$ depending only on $\delta, \lambda, c$
such that any two $(\lambda, c)$-quasi-geodesic rays with the same initial point and boundary
limit lie within two-sided Hausdorff distance $\mu$. -/
theorem IsGromovHyperbolicWith.morse_stability_ray
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) :
    ∃ μ ≥ 0, ∀ (o : X) (γ₁ γ₂ : ℝ → X)
      (h₁ : IsQuasiGeodesicRay lam c γ₁) (h₂ : IsQuasiGeodesicRay lam c γ₂),
      γ₁ 0 = γ₂ 0 → h₁.limit o = h₂.limit o →
      (∀ t ≥ 0, ∃ s ≥ 0, dist (γ₁ t) (γ₂ s) ≤ μ) ∧
        (∀ s ≥ 0, ∃ t ≥ 0, dist (γ₂ s) (γ₁ t) ≤ μ) := by
  obtain ⟨H, hH, hmorse⟩ := hδ.morse_stability_continuous hlam hc
  refine ⟨2 * H + 8 * δ, by linarith [hδ.nonneg], fun o γ₁ γ₂ h₁ h₂ h0 hlim ↦ ⟨?_, ?_⟩⟩
  · simpa only [two_mul, add_assoc, h0, dist_self, add_zero] using
      ray_hausdorff_one_side_uniform hδ hH hmorse hmorse h₁ h₂ hlim
  · simpa only [two_mul, add_assoc, h0, dist_self, add_zero] using
      ray_hausdorff_one_side_uniform hδ hH hmorse hmorse h₂ h₁ hlim.symm

private lemma morse_stability_line_one_side {δ lam c : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {H : ℝ} (hmorse : ∀ (a b : ℝ) (q σ : ℝ → X), IsQuasiGeodesic lam c q a b →
      IsGeodesicSegment σ (q a) (q b) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (σ t) (q s) ≤ H) ∧
      (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (σ t) ≤ H))
    {o : X} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsQuasiGeodesicLine lam c γ₁) (h₂ : IsQuasiGeodesicLine lam c γ₂)
    (hpos : h₁.posLimit o = h₂.posLimit o) (hneg : h₁.negLimit o = h₂.negLimit o) :
    ∀ t : ℝ, ∃ s : ℝ, dist (γ₁ t) (γ₂ s) ≤ 2 * H + 8 * δ := by
  have hrips := isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith hδ
  intro t
  have heq_pos := gromovSeqEquiv_change_basepoint (o₂ := γ₁ t)
    ((GromovBoundary.mk_eq_mk_iff _ _).mp hpos)
  have heq_neg := gromovSeqEquiv_change_basepoint (o₂ := γ₁ t)
    ((GromovBoundary.mk_eq_mk_iff _ _).mp hneg)
  obtain ⟨N₁, hN₁⟩ := heq_pos (H + 8 * δ + 1)
  obtain ⟨N₂, hN₂⟩ := heq_neg (H + 8 * δ + 1)
  let n : ℕ := max (max N₁ N₂) ⌈|t|⌉₊
  have ht_mem : t ∈ Icc (-(n : ℝ)) (n : ℝ) :=
    abs_le.mp ((Nat.le_ceil |t|).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hgp_pos :
      H + 8 * δ + 1 ≤ gromovProduct (γ₁ t) (γ₁ (n : ℝ)) (γ₂ (n : ℝ)) := by
    simpa only [zero_add] using hN₁ n ((le_max_left _ _).trans (le_max_left _ _))
      n ((le_max_left _ _).trans (le_max_left _ _))
  have hgp_neg :
      H + 8 * δ + 1 ≤ gromovProduct (γ₁ t) (γ₁ (-(n : ℝ))) (γ₂ (-(n : ℝ))) := by
    simpa only [zero_sub] using hN₂ n ((le_max_right _ _).trans (le_max_left _ _))
      n ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨σ₁, hσ₁⟩ := exists_isGeodesicSegment (γ₁ (-(n : ℝ))) (γ₁ (n : ℝ))
  obtain ⟨σ₂, hσ₂⟩ := exists_isGeodesicSegment (γ₂ (-(n : ℝ))) (γ₂ (n : ℝ))
  obtain ⟨σd, hσd⟩ := exists_isGeodesicSegment (γ₁ (-(n : ℝ))) (γ₂ (n : ℝ))
  obtain ⟨τPos, hτPos⟩ := exists_isGeodesicSegment (γ₁ (n : ℝ)) (γ₂ (n : ℝ))
  obtain ⟨τNeg, hτNeg⟩ := exists_isGeodesicSegment (γ₁ (-(n : ℝ))) (γ₂ (-(n : ℝ)))
  obtain ⟨r₁, hr₁, hdr₁⟩ := (hmorse (-(n : ℝ)) (n : ℝ) γ₁ σ₁
    (h₁.isQuasiGeodesic (by linarith [Nat.cast_nonneg (α := ℝ) n])) hσ₁).2 t ht_mem
  have htri1 : dist (γ₁ t) (σ₁ r₁) + 4 * δ <
      gromovProduct (γ₁ t) (γ₁ (n : ℝ)) (γ₂ (n : ℝ)) := by linarith [hδ.nonneg]
  obtain ⟨r₂, hr₂, hdr₂⟩ :=
    geodesic_mem_of_isRipsHyperbolic_avoid hrips hσ₁ hτPos hσd hr₁ htri1
  have htri2 : dist (γ₁ t) (σd r₂) + 4 * δ <
      gromovProduct (γ₁ t) (γ₁ (-(n : ℝ))) (γ₂ (-(n : ℝ))) := by
    linarith [dist_triangle (γ₁ t) (σ₁ r₁) (σd r₂), hδ.nonneg]
  obtain ⟨r₃, hr₃, hdr₃⟩ :=
    geodesic_mem_of_isRipsHyperbolic_avoid hrips hσd.reverse hτNeg
      hσ₂.reverse ⟨sub_nonneg.mpr hr₂.2, sub_le_self _ hr₂.1⟩
      (by simpa only [sub_sub_cancel] using htri2)
  have hdr₃' : dist (σd r₂) (σ₂ (1 - r₃)) ≤ 4 * δ := by
    simpa only [sub_sub_cancel] using hdr₃
  obtain ⟨s, _, hds⟩ := (hmorse (-(n : ℝ)) (n : ℝ) γ₂ σ₂
    (h₂.isQuasiGeodesic (by linarith [Nat.cast_nonneg (α := ℝ) n])) hσ₂).1
    (1 - r₃) ⟨sub_nonneg.mpr hr₃.2, sub_le_self _ hr₃.1⟩
  exact ⟨s, by linarith [dist_triangle4 (γ₁ t) (σ₁ r₁) (σd r₂) (σ₂ (1 - r₃)),
    dist_triangle (γ₁ t) (σ₂ (1 - r₃)) (γ₂ s)]⟩

/-- **Ideal Morse Lemma for Bi-Infinite Quasi-Geodesic Lines**: in a $\delta$-hyperbolic geodesic
space, for any $\lambda \ge 1$ and $c \ge 0$, there exists $\mu \ge 0$ depending only on
$\delta, \lambda, c$ such that any two bi-infinite $(\lambda, c)$-quasi-geodesic lines with the
same boundary limits lie within two-sided Hausdorff distance $\mu$. -/
theorem IsGromovHyperbolicWith.morse_stability_line
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) :
    ∃ μ ≥ 0, ∀ (o : X) (γ₁ γ₂ : ℝ → X)
      (h₁ : IsQuasiGeodesicLine lam c γ₁) (h₂ : IsQuasiGeodesicLine lam c γ₂),
      h₁.posLimit o = h₂.posLimit o → h₁.negLimit o = h₂.negLimit o →
      (∀ t : ℝ, ∃ s : ℝ, dist (γ₁ t) (γ₂ s) ≤ μ) ∧
        (∀ s : ℝ, ∃ t : ℝ, dist (γ₂ s) (γ₁ t) ≤ μ) := by
  obtain ⟨H, hH, hmorse⟩ := hδ.morse_stability_continuous hlam hc
  refine ⟨2 * H + 8 * δ, by linarith [hδ.nonneg], fun o γ₁ γ₂ h₁ h₂ hpos hneg ↦ ⟨?_, ?_⟩⟩
  · exact morse_stability_line_one_side hδ hmorse h₁ h₂ hpos hneg
  · exact morse_stability_line_one_side hδ hmorse h₂ h₁ hpos.symm hneg.symm

end IdealMorse

/-! ### Concrete witnesses on ℝ -/

section Witnesses

/-- Positive witness: the identity map on $\mathbb{R}$ is a geodesic ray. -/
theorem isGeodesicRay_id_real : IsGeodesicRay (id : ℝ → ℝ) := fun s _ t _ ↦ by
  simp [Real.dist_eq]

/-- Positive witness: the identity map on $\mathbb{R}$ is a $(1, 0)$-quasi-geodesic ray. -/
theorem isQuasiGeodesicRay_id_real : IsQuasiGeodesicRay 1 0 (id : ℝ → ℝ) :=
  isGeodesicRay_id_real.isQuasiGeodesicRay

/-- Negative witness: a constant map on $\mathbb{R}$ is not a $(\lambda, c)$-quasi-geodesic ray
for any $\lambda, c \in \mathbb{R}$. -/
theorem not_isQuasiGeodesicRay_const_real (lam c x : ℝ) :
    ¬ IsQuasiGeodesicRay lam c (fun _ : ℝ ↦ x) := fun h ↦ by
  have hlam : 0 < lam := zero_lt_one.trans_le h.one_le
  have hmul_nn : 0 ≤ lam * (c + 1) := mul_nonneg hlam.le (by linarith [h.nonneg])
  have hlo := h.le_dist hmul_nn le_rfl
  rw [dist_self, sub_zero, abs_of_nonneg hmul_nn] at hlo
  have hmul : lam⁻¹ * (lam * (c + 1)) = c + 1 := by field_simp [hlam.ne']
  linarith

/-- Positive witness: the identity map on $\mathbb{R}$ is a bi-infinite geodesic line. -/
theorem isGeodesicLine_id_real : IsGeodesicLine (id : ℝ → ℝ) := fun s t ↦ by
  simp [Real.dist_eq]

end Witnesses

end Metric
