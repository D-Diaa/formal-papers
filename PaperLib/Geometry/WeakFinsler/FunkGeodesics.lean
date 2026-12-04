module

public import PaperLib.Geometry.WeakFinsler.FunkDistance
public import PaperLib.Geometry.WeakFinsler.PathLength
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Funk Geodesics, Strict Triangle Inequality, and Geodesic Convexity

This module develops the geodesic and strict-convexity geometry of the Funk weak metric
(`Metric.funkDist`, `Metric.funkSubDist`, `Metric.funkEDist`) on open convex domains
$\Omega \subseteq E$:

1. **Collinear additivity and affine Funk geodesics**: oriented additivity along affine segments,
   clamped affine segment parametrizations (`Metric.affineFunkSegment`), and geodesic weak-metric
   connectedness of $(\Omega, F_\Omega)$.
2. **Boundary-segment non-uniqueness**: piecewise affine concatenations
   (`Metric.piecewiseAffineFunkSegment`), collinear-like Funk additivity across rays exiting through
   a common boundary segment, and explicit construction of non-affine weak geodesic segments when
   $\partial\Omega$ contains a nontrivial line segment.
3. **Strict triangle inequality at exposed boundary points**: strict triangle inequality whenever
   the ray exit point admits a support hyperplane meeting $\partial\Omega$ uniquely, together with
   its global specialization to non-collinear triples in bounded strictly convex domains.
4. **Uniqueness of geodesic segments and equivalence of convexities**: monotone affine
   reparametrization of arbitrary weak geodesic segments on bounded strictly convex domains and
   equivalence between Euclidean convexity and weak geodesic convexity.

## Main declarations

- `Metric.funkDist_affine_comb_add`, `Metric.funkDist_add_of_mem_segment`,
  `Metric.affineFunkSegment`, `Metric.isWeakGeodesicOn_affineFunkSegment`,
  `Metric.isWeakGeodesicSegment_affineFunkSegment_of_lt`,
  `Metric.isWeakGeodesicSegment_affineFunkSegment`,
  `Metric.exists_isWeakGeodesicSegment_funkEDist`: collinear additivity and affine Funk geodesics.
- `Metric.piecewiseAffineFunkSegment`,
  `Metric.isWeakGeodesicSegment_piecewiseAffineFunkSegment_of_add_eq`,
  `Metric.funkDist_add_eq_of_ray_inter_frontier_segment`,
  `Metric.isWeakGeodesicSegment_piecewiseAffineFunkSegment_of_ray_inter_frontier_segment`,
  `Metric.exists_nonAffine_funkGeodesicSegment_of_segment_subset_frontier`: piecewise affine Funk
  paths and non-uniqueness of geodesics in the presence of flat boundary segments.
- `Metric.funkDist_lt_add_of_isSupportHyperplaneAt_unique_inter`,
  `Metric.collinear_triple_iff_exists_segment_subset`, `Metric.funkDist_lt_add_of_not_collinear`,
  `Metric.funkDist_lt_add_of_not_subset_segment`: strict triangle inequality at exposed boundary
  points and on bounded strictly convex domains.
- `Metric.exists_monotoneOn_param_of_isWeakGeodesicSegment_funkEDist`,
  `Metric.image_coe_subset_segment_of_isWeakGeodesicSegment_funkEDist`,
  `Metric.image_coe_eq_segment_of_isWeakGeodesicSegment_funkEDist`,
  `Metric.convex_image_val_iff_isWeakGeodesicallyConvex_funkEDist`,
  `Metric.convex_iff_isWeakGeodesicallyConvex_preimage_funkEDist`: monotone reparametrization
  uniqueness of Funk geodesic segments and equivalence of affine and geodesic convexities.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace

namespace Metric
/-! ### 1. Collinear Additivity and Affine Funk Geodesics -/

section CollinearAndAffineGeodesics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma euclideanRay_subset_of_affine_comb {Ω : Set E} {x z : E}
    (hray : Convex.euclideanRay x z ⊆ Ω) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Convex.euclideanRay x ((1 - t) • x + t • z) ⊆ Ω ∧
      Convex.euclideanRay ((1 - t) • x + t • z) z ⊆ Ω := by
  set y := (1 - t) • x + t • z
  have hyx : y - x = t • (z - x) := by dsimp [y]; module
  have hzy : z - y = (1 - t) • (z - x) := by dsimp [y]; module
  refine ⟨Convex.euclideanRay_subset_iff.mpr fun s hs ↦ hray ?_,
    Convex.euclideanRay_subset_iff.mpr fun s hs ↦ hray ?_⟩
  · exact ⟨s * t, mul_nonneg hs ht0, by rw [hyx, smul_smul]⟩
  · refine ⟨t + s * (1 - t), add_nonneg ht0 (mul_nonneg hs (sub_nonneg.mpr ht1)), ?_⟩
    rw [hzy]; dsimp [y]; module

private lemma not_euclideanRay_subset_of_affine_comb {Ω : Set E} (hconv : Convex ℝ Ω)
    {x z : E} (hx : x ∈ Ω) (hz : z ∈ Ω) (hray : ¬ (Convex.euclideanRay x z ⊆ Ω))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ (Convex.euclideanRay x ((1 - t) • x + t • z) ⊆ Ω) ∧
      ¬ (Convex.euclideanRay ((1 - t) • x + t • z) z ⊆ Ω) := by
  set y := (1 - t) • x + t • z
  have hyx : y - x = t • (z - x) := by dsimp [y]; module
  have hzy : z - y = (1 - t) • (z - x) := by dsimp [y]; module
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨fun hxy ↦ hray (Convex.euclideanRay_subset_iff.mpr fun u hu ↦ ?_),
    fun hyz ↦ hray (Convex.euclideanRay_subset_iff.mpr fun u hu ↦ ?_)⟩
  · have hmem : x + (u / t) • (y - x) ∈ Ω :=
      Convex.euclideanRay_subset_iff.mp hxy (u / t) (div_nonneg hu ht0.le)
    rwa [hyx, smul_smul, div_mul_cancel₀ _ ht0.ne'] at hmem
  · rcases le_or_gt u 1 with hu1 | hu1
    · have hcomb : (1 - u) • x + u • z = x + u • (z - x) := by module
      exact hcomb ▸ hconv hx hz (sub_nonneg.mpr hu1) hu (sub_add_cancel 1 u)
    · have hmem : y + ((u - t) / (1 - t)) • (z - y) ∈ Ω :=
        Convex.euclideanRay_subset_iff.mp hyz _ (div_nonneg (by linarith) ht1_pos.le)
      have heq : y + ((u - t) / (1 - t)) • (z - y) = x + u • (z - x) := by
        rw [hzy, smul_smul, div_mul_cancel₀ _ ht1_pos.ne']; dsimp [y]; module
      rwa [heq] at hmem

private lemma boundaryExitPt_affine_comb_eq {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x z : E} (hx : x ∈ Ω) (hz : z ∈ Ω) (hray : ¬ (Convex.euclideanRay x z ⊆ Ω))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Convex.boundaryExitPt Ω x ((1 - t) • x + t • z) = Convex.boundaryExitPt Ω x z ∧
      Convex.boundaryExitPt Ω ((1 - t) • x + t • z) z = Convex.boundaryExitPt Ω x z := by
  set y := (1 - t) • x + t • z
  have hy : y ∈ Ω := hconv hx hz (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  obtain ⟨hray_xy, hray_yz⟩ := not_euclideanRay_subset_of_affine_comb hconv hx hz hray ht0 ht1
  set b := Convex.boundaryExitPt Ω x z
  have hb_fr : b ∈ frontier Ω := Convex.boundaryExitPt_mem_frontier hopen hconv hx hz hray
  set r := (Convex.radialExtent Ω x (z - x)).toReal
  have hr1 : 1 < r := Convex.one_lt_toReal_radialExtent_sub hopen hconv hx hz hray
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hyx : y - x = t • (z - x) := by dsimp [y]; module
  have hzy : z - y = (1 - t) • (z - x) := by dsimp [y]; module
  have hb_xy : b ∈ Convex.euclideanRay x y := by
    refine ⟨r / t, div_nonneg (zero_le_one.trans hr1.le) ht0.le, ?_⟩
    rw [hyx, smul_smul, div_mul_cancel₀ _ ht0.ne', ← Convex.boundaryExitPt_def]
  have hb_yz : b ∈ Convex.euclideanRay y z := by
    refine ⟨(r - t) / (1 - t), div_nonneg (by linarith) ht1_pos.le, ?_⟩
    rw [hzy, smul_smul, div_mul_cancel₀ _ ht1_pos.ne']
    dsimp [b, r]; rw [Convex.boundaryExitPt_def]; dsimp [y]; module
  have heq_xy := Convex.euclideanRay_inter_frontier_eq_singleton hopen hconv hx hy hray_xy
  have heq_yz := Convex.euclideanRay_inter_frontier_eq_singleton hopen hconv hy hz hray_yz
  exact ⟨(mem_singleton_iff.mp (heq_xy ▸ ⟨hb_xy, hb_fr⟩)).symm,
    (mem_singleton_iff.mp (heq_yz ▸ ⟨hb_yz, hb_fr⟩)).symm⟩

/-- Collinear additivity of the Funk weak metric: if $\Omega \subseteq E$ is open and convex,
$x, z \in \Omega$, and $t \in [0, 1]$, then
$F_\Omega(x, (1 - t)x + t z) + F_\Omega((1 - t)x + t z, z) = F_\Omega(x, z)$. -/
theorem funkDist_affine_comb_add {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x z : E} (hx : x ∈ Ω) (hz : z ∈ Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    funkDist Ω x ((1 - t) • x + t • z) + funkDist Ω ((1 - t) • x + t • z) z =
      funkDist Ω x z := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp
  by_cases hray : Convex.euclideanRay x z ⊆ Ω
  · obtain ⟨hxy, hyz⟩ := euclideanRay_subset_of_affine_comb hray ht0.le ht1.le
    rw [funkDist_of_euclideanRay_subset hxy, funkDist_of_euclideanRay_subset hyz,
      funkDist_of_euclideanRay_subset hray, add_zero]
  · set y := (1 - t) • x + t • z
    have hy : y ∈ Ω := hconv hx hz (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    obtain ⟨hray_xy, hray_yz⟩ := not_euclideanRay_subset_of_affine_comb hconv hx hz hray ht0 ht1
    obtain ⟨hb_xy, hb_yz⟩ := boundaryExitPt_affine_comb_eq hopen hconv hx hz hray ht0 ht1
    have hxz_ne := Convex.ne_of_not_euclideanRay_subset hx hray
    have hxy_ne := Convex.ne_of_not_euclideanRay_subset hx hray_xy
    have hyz_ne := Convex.ne_of_not_euclideanRay_subset hy hray_yz
    have hnx := Convex.norm_sub_boundaryExitPt_left_pos hopen hconv hx hz hray
    have hny : 0 < ‖y - Convex.boundaryExitPt Ω x z‖ :=
      hb_xy ▸ Convex.norm_sub_boundaryExitPt_right_pos hopen hconv hx hy hray_xy
    have hnz := Convex.norm_sub_boundaryExitPt_right_pos hopen hconv hx hz hray
    rw [funkDist_of_not_euclideanRay_subset hxy_ne hray_xy,
      funkDist_of_not_euclideanRay_subset hyz_ne hray_yz,
      funkDist_of_not_euclideanRay_subset hxz_ne hray, hb_xy, hb_yz,
      ← Real.log_mul (div_pos hnx hny).ne' (div_pos hny hnz).ne',
      div_mul_div_cancel₀ hny.ne']

/-- Segment additivity of the Funk weak metric: if $\Omega \subseteq E$ is open and convex,
$x, z \in \Omega$, and $y \in [x, z]$, then $F_\Omega(x, y) + F_\Omega(y, z) = F_\Omega(x, z)$. -/
theorem funkDist_add_of_mem_segment {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y z : E} (hx : x ∈ Ω) (hz : z ∈ Ω) (hy : y ∈ segment ℝ x z) :
    funkDist Ω x y + funkDist Ω y z = funkDist Ω x z := by
  rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  exact funkDist_affine_comb_add hopen hconv hx hz ⟨hb, by linarith⟩

/-- Clamped affine segment parametrization $\mathbb{R} \to \Omega$ joining $x$ to $y$ on $[a, b]$
when $a < b$ (clamped to $[x, y] \subseteq \Omega$ outside $[a, b]$) and constant at $x$ when
$b \le a$. -/
noncomputable def affineFunkSegment {Ω : Set E} (hconv : Convex ℝ Ω) (a b : ℝ) (x y : Ω)
    (t : ℝ) : Ω :=
  let s : ℝ := if a < b then max 0 (min 1 ((t - a) / (b - a))) else 0
  ⟨(1 - s) • x.1 + s • y.1, by
    have hs0 : 0 ≤ s := by
      dsimp only [s]; split_ifs with hab
      · exact le_max_left 0 _
      · exact le_rfl
    have hs1 : s ≤ 1 := by
      dsimp only [s]; split_ifs with hab
      · exact max_le zero_le_one (min_le_left 1 _)
      · exact zero_le_one
    exact hconv x.2 y.2 (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)⟩

lemma affineFunkSegment_def {Ω : Set E} (hconv : Convex ℝ Ω) (a b : ℝ) (x y : Ω) (t : ℝ) :
    (affineFunkSegment hconv a b x y t).1 =
      (1 - (if a < b then max 0 (min 1 ((t - a) / (b - a))) else 0)) • x.1 +
        (if a < b then max 0 (min 1 ((t - a) / (b - a))) else 0) • y.1 := rfl

/-- When $b \le a$, `affineFunkSegment hconv a b x y` is the constant curve at $x$. -/
theorem affineFunkSegment_of_ge {Ω : Set E} (hconv : Convex ℝ Ω) {a b : ℝ} (hba : b ≤ a)
    (x y : Ω) (t : ℝ) : affineFunkSegment hconv a b x y t = x := by
  ext; simp [affineFunkSegment_def, hba.not_gt]

/-- On $[a, b]$ with $a < b$, `affineFunkSegment` evaluates to the affine parametrization
$(1 - \frac{t - a}{b - a}) x + \frac{t - a}{b - a} y$. -/
@[simp, grind =]
theorem coe_affineFunkSegment_of_mem_Icc {Ω : Set E} (hconv : Convex ℝ Ω) {a b : ℝ} (hab : a < b)
    (x y : Ω) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (affineFunkSegment hconv a b x y t).1 =
      (1 - (t - a) / (b - a)) • x.1 + ((t - a) / (b - a)) • y.1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2])
  simp only [affineFunkSegment_def, hab, ↓reduceIte, min_eq_right h1, max_eq_right h0]

/-- Evaluation of `affineFunkSegment` at the left endpoint $a$ always equals $x$. -/
@[simp, grind =]
theorem affineFunkSegment_left {Ω : Set E} (hconv : Convex ℝ Ω) (a b : ℝ) (x y : Ω) :
    affineFunkSegment hconv a b x y a = x := by
  ext
  by_cases hab : a < b
  · simp [coe_affineFunkSegment_of_mem_Icc hconv hab x y ⟨le_rfl, hab.le⟩]
  · simp [affineFunkSegment_of_ge hconv (not_lt.mp hab)]

/-- When $a < b$, evaluation of `affineFunkSegment` at the right endpoint $b$ equals $y$. -/
@[simp, grind =]
theorem affineFunkSegment_right {Ω : Set E} (hconv : Convex ℝ Ω) {a b : ℝ} (hab : a < b)
    (x y : Ω) : affineFunkSegment hconv a b x y b = y := by
  ext
  rw [coe_affineFunkSegment_of_mem_Icc hconv hab x y ⟨hab.le, le_rfl⟩,
    div_self (sub_ne_zero.mpr hab.ne'), sub_self, zero_smul, one_smul, zero_add]

/-- Continuity of `affineFunkSegment` on $\mathbb{R}$. -/
theorem continuous_affineFunkSegment {Ω : Set E} (hconv : Convex ℝ Ω) (a b : ℝ) (x y : Ω) :
    Continuous (affineFunkSegment hconv a b x y) := by
  refine Continuous.subtype_mk ?_ _
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte]; fun_prop
  · simp only [hab, ↓reduceIte]; fun_prop

/-- Real-valued oriented additivity of `funkSubDist Ω` along `affineFunkSegment` for all ordered
parameters $t_1 \le t_2 \le t_3$ in $\mathbb{R}$. -/
theorem funkSubDist_affineFunkSegment_add {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (a b : ℝ) (x y : Ω) {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    funkSubDist Ω (affineFunkSegment hconv a b x y t₁) (affineFunkSegment hconv a b x y t₂) +
      funkSubDist Ω (affineFunkSegment hconv a b x y t₂) (affineFunkSegment hconv a b x y t₃) =
      funkSubDist Ω (affineFunkSegment hconv a b x y t₁) (affineFunkSegment hconv a b x y t₃) := by
  let s : ℝ → ℝ := fun t ↦ if a < b then max 0 (min 1 ((t - a) / (b - a))) else 0
  have hmono : Monotone s := fun u v huv ↦ by
    dsimp only [s]; split_ifs with hab
    · exact max_le_max_left 0 (min_le_min_left 1
        (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hab).le))
    · exact le_rfl
  have hs₁₂ : s t₁ ≤ s t₂ := hmono h₁₂
  have hs₂₃ : s t₂ ≤ s t₃ := hmono h₂₃
  set γ := affineFunkSegment hconv a b x y
  rcases (hs₁₂.trans hs₂₃).eq_or_lt with hseq | hslt
  · have hs₁ : s t₂ = s t₁ := le_antisymm (hs₂₃.trans_eq hseq.symm) hs₁₂
    have hγ₁₂ : γ t₂ = γ t₁ := by ext; simp [γ, affineFunkSegment_def, s, hs₁]
    have hγ₁₃ : γ t₃ = γ t₁ := by ext; simp [γ, affineFunkSegment_def, s, hseq.symm]
    rw [hγ₁₂, hγ₁₃, funkSubDist_apply, funkDist_self, zero_add]
  · set θ : ℝ := (s t₂ - s t₁) / (s t₃ - s t₁)
    have hden : 0 < s t₃ - s t₁ := sub_pos.mpr hslt
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs₁₂) hden.le, (div_le_one hden).mpr (by linarith)⟩
    have hcomb : (γ t₂).1 = (1 - θ) • (γ t₁).1 + θ • (γ t₃).1 := by
      have h1 : (1 - θ) * (1 - s t₁) + θ * (1 - s t₃) = 1 - s t₂ := by
        dsimp only [θ]; field_simp [hden.ne']; ring
      have h2 : (1 - θ) * s t₁ + θ * s t₃ = s t₂ := by
        dsimp only [θ]; field_simp [hden.ne']; ring
      change (1 - s t₂) • x.1 + s t₂ • y.1 =
        (1 - θ) • ((1 - s t₁) • x.1 + s t₁ • y.1) + θ • ((1 - s t₃) • x.1 + s t₃ • y.1)
      rw [← h1, ← h2]; module
    simp only [funkSubDist_apply]
    rw [hcomb]
    exact funkDist_affine_comb_add hopen hconv (γ t₁).2 (γ t₃).2 hθ

/-- Every clamped affine segment `affineFunkSegment hconv a b x y` is a weak geodesic for
`funkEDist Ω` on every parameter set $I \subseteq \mathbb{R}$. -/
theorem isWeakGeodesicOn_affineFunkSegment {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (I : Set ℝ) (a b : ℝ) (x y : Ω) :
    IsWeakGeodesicOn (funkEDist Ω) I (affineFunkSegment hconv a b x y) := by
  have hfun : funkEDist Ω = fun u v ↦ ENNReal.ofReal (funkSubDist Ω u v) := rfl
  rw [hfun, isWeakGeodesicOn_ofReal_iff (d := funkSubDist Ω)
    (fun u v ↦ funkDist_nonneg hopen hconv u.2 v.2)]
  exact fun _ _ _ _ _ _ h₁₂ h₂₃ ↦ funkSubDist_affineFunkSegment_add hopen hconv a b x y h₁₂ h₂₃

/-- For $a < b$ and any $x, y \in \Omega$, `affineFunkSegment hconv a b x y` is a weak geodesic
segment in $(\Omega, F_\Omega)$ from $x$ to $y$ on $[a, b]$. -/
theorem isWeakGeodesicSegment_affineFunkSegment_of_lt {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {a b : ℝ} (hab : a < b) (x y : Ω) :
    IsWeakGeodesicSegment (funkEDist Ω) (affineFunkSegment hconv a b x y) a b x y :=
  ⟨hab.le, affineFunkSegment_left hconv a b x y, affineFunkSegment_right hconv hab x y,
    isWeakGeodesicOn_affineFunkSegment hopen hconv (Set.Icc a b) a b x y⟩

/-- For $a \le b$ and $x, y \in \Omega$ (with $x = y$ when $a = b$), `affineFunkSegment` is a weak
geodesic segment in $(\Omega, F_\Omega)$ from $x$ to $y$ on $[a, b]$. -/
theorem isWeakGeodesicSegment_affineFunkSegment {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {a b : ℝ} (hab : a ≤ b) {x y : Ω} (hxy : a = b → x = y) :
    IsWeakGeodesicSegment (funkEDist Ω) (affineFunkSegment hconv a b x y) a b x y := by
  rcases hab.eq_or_lt with rfl | hlt
  · obtain rfl := hxy rfl
    exact ⟨le_rfl, affineFunkSegment_left hconv a a x x, affineFunkSegment_left hconv a a x x,
      isWeakGeodesicOn_affineFunkSegment hopen hconv (Set.Icc a a) a a x x⟩
  · exact isWeakGeodesicSegment_affineFunkSegment_of_lt hopen hconv hlt x y

/-- Every open convex subset $\Omega \subseteq E$ is a geodesic weak metric space under
`funkEDist Ω`: every ordered pair $x, y \in \Omega$ is joined on $[0, 1]$ by a continuous weak
geodesic segment. -/
theorem exists_isWeakGeodesicSegment_funkEDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (x y : Ω) :
    ∃ γ : ℝ → Ω, Continuous γ ∧ IsWeakGeodesicSegment (funkEDist Ω) γ 0 1 x y :=
  ⟨affineFunkSegment hconv 0 1 x y, continuous_affineFunkSegment hconv 0 1 x y,
    isWeakGeodesicSegment_affineFunkSegment_of_lt hopen hconv zero_lt_one x y⟩

end CollinearAndAffineGeodesics

/-! ### 2. Boundary-Segment Non-Uniqueness -/

section BoundarySegmentNonUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-piece affine path in $\Omega$ on $[0, 2]$ joining $x$ to $y$ on $[0, 1]$ and $y$ to $z$ on
$[1, 2]$. -/
noncomputable def piecewiseAffineFunkSegment {Ω : Set E} (hconv : Convex ℝ Ω)
    (x y z : Ω) (t : ℝ) : Ω :=
  if t ≤ 1 then affineFunkSegment hconv 0 1 x y t
  else affineFunkSegment hconv 1 2 y z t

lemma piecewiseAffineFunkSegment_def {Ω : Set E} (hconv : Convex ℝ Ω)
    (x y z : Ω) (t : ℝ) :
    piecewiseAffineFunkSegment hconv x y z t =
      if t ≤ 1 then affineFunkSegment hconv 0 1 x y t
      else affineFunkSegment hconv 1 2 y z t := rfl

/-- On $(-\infty, 1]$, `piecewiseAffineFunkSegment` agrees with
`affineFunkSegment hconv 0 1 x y`. -/
theorem piecewiseAffineFunkSegment_of_le_one {Ω : Set E} (hconv : Convex ℝ Ω)
    (x y z : Ω) {t : ℝ} (ht : t ≤ 1) :
    piecewiseAffineFunkSegment hconv x y z t = affineFunkSegment hconv 0 1 x y t := by
  simp only [piecewiseAffineFunkSegment_def, ht, ↓reduceIte]

/-- On $[1, \infty)$, `piecewiseAffineFunkSegment` agrees with `affineFunkSegment hconv 1 2 y z`. -/
theorem piecewiseAffineFunkSegment_of_one_le {Ω : Set E} (hconv : Convex ℝ Ω)
    (x y z : Ω) {t : ℝ} (ht : 1 ≤ t) :
    piecewiseAffineFunkSegment hconv x y z t = affineFunkSegment hconv 1 2 y z t := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp only [piecewiseAffineFunkSegment_def, le_rfl, ↓reduceIte]; rw [
      affineFunkSegment_right hconv zero_lt_one x y,
      affineFunkSegment_left hconv 1 2 y z]
  · simp only [piecewiseAffineFunkSegment_def, hlt.not_ge, ↓reduceIte]

@[simp, grind =]
theorem piecewiseAffineFunkSegment_zero {Ω : Set E} (hconv : Convex ℝ Ω) (x y z : Ω) :
    piecewiseAffineFunkSegment hconv x y z 0 = x := by
  rw [piecewiseAffineFunkSegment_of_le_one hconv x y z zero_le_one,
    affineFunkSegment_left hconv 0 1 x y]

@[simp, grind =]
theorem piecewiseAffineFunkSegment_one {Ω : Set E} (hconv : Convex ℝ Ω) (x y z : Ω) :
    piecewiseAffineFunkSegment hconv x y z 1 = y := by
  rw [piecewiseAffineFunkSegment_of_one_le hconv x y z le_rfl,
    affineFunkSegment_left hconv 1 2 y z]

@[simp, grind =]
theorem piecewiseAffineFunkSegment_two {Ω : Set E} (hconv : Convex ℝ Ω) (x y z : Ω) :
    piecewiseAffineFunkSegment hconv x y z 2 = z := by
  rw [piecewiseAffineFunkSegment_of_one_le hconv x y z one_le_two,
    affineFunkSegment_right hconv one_lt_two y z]

/-- Compatibility of `piecewiseAffineFunkSegment` with `IntervalPath.concat` of $[0, 1]$ and
$[1, 2]$ affine segments. -/
theorem piecewiseAffineFunkSegment_eq_concat {Ω : Set E} (hconv : Convex ℝ Ω) (x y z : Ω) :
    piecewiseAffineFunkSegment hconv x y z =
      ((IntervalPath.mk 0 1 zero_le_one (affineFunkSegment hconv 0 1 x y)).concat
        (IntervalPath.mk 1 2 one_le_two (affineFunkSegment hconv 1 2 y z))).toFun := by
  ext t
  rw [piecewiseAffineFunkSegment_def, IntervalPath.concat_toFun]
  split_ifs with ht
  · rfl
  · simp [sub_add_cancel]

/-- Whenever $F_\Omega(x, y) + F_\Omega(y, z) = F_\Omega(x, z)$, the piecewise affine concatenation
`piecewiseAffineFunkSegment hconv x y z` on $[0, 2]$ is a weak geodesic segment from $x$ to $z$. -/
theorem isWeakGeodesicSegment_piecewiseAffineFunkSegment_of_add_eq {Ω : Set E}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {x y z : Ω}
    (hadd : funkDist Ω x.1 y.1 + funkDist Ω y.1 z.1 = funkDist Ω x.1 z.1) :
    IsWeakGeodesicSegment (funkEDist Ω) (piecewiseAffineFunkSegment hconv x y z) 0 2 x z := by
  have hfun : funkEDist Ω = fun u v ↦ ENNReal.ofReal (funkSubDist Ω u v) := rfl
  rw [hfun, isWeakGeodesicSegment_ofReal_iff (d := funkSubDist Ω)
    (fun u v ↦ funkDist_nonneg hopen hconv u.2 v.2)]
  set γ := piecewiseAffineFunkSegment hconv x y z
  refine ⟨by norm_num, piecewiseAffineFunkSegment_zero hconv x y z,
    piecewiseAffineFunkSegment_two hconv x y z, ?_⟩
  have hleft : ∀ u v : ℝ, u ≤ v → v ≤ 1 →
      funkSubDist Ω (γ u) (γ v) =
        funkSubDist Ω (affineFunkSegment hconv 0 1 x y u) (affineFunkSegment hconv 0 1 x y v) :=
    fun u v huv hv1 ↦ by
      dsimp only [γ]
      rw [piecewiseAffineFunkSegment_of_le_one hconv x y z (huv.trans hv1),
        piecewiseAffineFunkSegment_of_le_one hconv x y z hv1]
  have hright : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      funkSubDist Ω (γ u) (γ v) =
        funkSubDist Ω (affineFunkSegment hconv 1 2 y z u) (affineFunkSegment hconv 1 2 y z v) :=
    fun u v hu1 huv ↦ by
      dsimp only [γ]
      rw [piecewiseAffineFunkSegment_of_one_le hconv x y z hu1,
        piecewiseAffineFunkSegment_of_one_le hconv x y z (hu1.trans huv)]
  have hcross : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 1 ≤ v → v ≤ 2 →
      funkSubDist Ω (γ u) y + funkSubDist Ω y (γ v) = funkSubDist Ω (γ u) (γ v) := by
    intro u v hu0 hu1 hv1 hv2
    have h01 : funkSubDist Ω x (γ u) + funkSubDist Ω (γ u) y = funkSubDist Ω x y := by
      have h := funkSubDist_affineFunkSegment_add hopen hconv 0 1 x y hu0 hu1
      simpa [γ, piecewiseAffineFunkSegment_of_le_one hconv x y z hu1] using h
    have h12 : funkSubDist Ω y (γ v) + funkSubDist Ω (γ v) z = funkSubDist Ω y z := by
      have h := funkSubDist_affineFunkSegment_add hopen hconv 1 2 y z hv1 hv2
      simpa [γ, piecewiseAffineFunkSegment_of_one_le hconv x y z hv1,
        affineFunkSegment_right hconv one_lt_two y z] using h
    have htri1 : funkSubDist Ω (γ u) (γ v) ≤ funkSubDist Ω (γ u) y + funkSubDist Ω y (γ v) :=
      funkDist_triangle hopen hconv (γ u).2 y.2 (γ v).2
    have htri2 : funkSubDist Ω x z ≤
        funkSubDist Ω x (γ u) + funkSubDist Ω (γ u) (γ v) + funkSubDist Ω (γ v) z := by
      have h1 := funkDist_triangle hopen hconv x.2 (γ v).2 z.2
      have h2 := funkDist_triangle hopen hconv x.2 (γ u).2 (γ v).2
      simp only [funkSubDist_apply]
      linarith
    have hxy_yz : funkSubDist Ω x y + funkSubDist Ω y z = funkSubDist Ω x z := hadd
    linarith
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃
  rcases le_or_gt t₃ 1 with ht₃1 | ht₃1
  · rw [hleft t₁ t₂ h₁₂ (h₂₃.trans ht₃1), hleft t₂ t₃ h₂₃ ht₃1,
      hleft t₁ t₃ (h₁₂.trans h₂₃) ht₃1]
    exact funkSubDist_affineFunkSegment_add hopen hconv 0 1 x y h₁₂ h₂₃
  · rcases le_or_gt 1 t₁ with ht₁1 | ht₁1
    · rw [hright t₁ t₂ ht₁1 h₁₂, hright t₂ t₃ (ht₁1.trans h₁₂) h₂₃,
        hright t₁ t₃ ht₁1 (h₁₂.trans h₂₃)]
      exact funkSubDist_affineFunkSegment_add hopen hconv 1 2 y z h₁₂ h₂₃
    · rcases le_or_gt t₂ 1 with ht₂1 | ht₂1
      · have hc₂₃ := hcross t₂ t₃ ht₂.1 ht₂1 ht₃1.le ht₃.2
        have hc₁₃ := hcross t₁ t₃ ht₁.1 ht₁1.le ht₃1.le ht₃.2
        have h₁₂_eq : funkSubDist Ω (γ t₁) (γ t₂) + funkSubDist Ω (γ t₂) y =
            funkSubDist Ω (γ t₁) y := by
          have h := funkSubDist_affineFunkSegment_add hopen hconv 0 1 x y h₁₂ ht₂1
          simpa [γ, piecewiseAffineFunkSegment_of_le_one hconv x y z (h₁₂.trans ht₂1),
            piecewiseAffineFunkSegment_of_le_one hconv x y z ht₂1] using h
        linarith
      · have hc₁₂ := hcross t₁ t₂ ht₁.1 ht₁1.le ht₂1.le ht₂.2
        have hc₁₃ := hcross t₁ t₃ ht₁.1 ht₁1.le ht₃1.le ht₃.2
        have h₂₃_eq : funkSubDist Ω y (γ t₂) + funkSubDist Ω (γ t₂) (γ t₃) =
            funkSubDist Ω y (γ t₃) := by
          have h := funkSubDist_affineFunkSegment_add hopen hconv 1 2 y z ht₂1.le h₂₃
          simpa [γ, piecewiseAffineFunkSegment_of_one_le hconv x y z ht₂1.le,
            piecewiseAffineFunkSegment_of_one_le hconv x y z (ht₂1.le.trans h₂₃)] using h
        linarith

private lemma funkDist_eq_log_div_of_ray_inter_frontier_segment {Ω : Set E}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {p q : E} (hseg : segment ℝ p q ⊆ frontier Ω)
    {f : E →L[ℝ] ℝ} {s : ℝ} (hf : ∀ w ∈ Ω, f w < s) (hseg_eq : ∀ b ∈ segment ℝ p q, f b = s)
    {u v : E} (hu : u ∈ Ω) (hv : v ∈ Ω)
    (hinter : (Convex.euclideanRay u v ∩ segment ℝ p q).Nonempty) :
    funkDist Ω u v = Real.log ((s - f u) / (s - f v)) := by
  obtain ⟨b, hb_ray, hb_seg⟩ := hinter
  have hfb : f b = s := hseg_eq b hb_seg
  have hb_not_mem : b ∉ Ω := fun hbΩ ↦ (hf b hbΩ).ne hfb
  have hray : ¬ (Convex.euclideanRay u v ⊆ Ω) := fun hsub ↦ hb_not_mem (hsub hb_ray)
  have huv : u ≠ v := Convex.ne_of_not_euclideanRay_subset hu hray
  have hb_fr : b ∈ frontier Ω := hseg hb_seg
  have hb_exit : b = Convex.boundaryExitPt Ω u v :=
    mem_singleton_iff.mp
      (Convex.euclideanRay_inter_frontier_eq_singleton hopen hconv hu hv hray ▸ ⟨hb_ray, hb_fr⟩)
  set r := (Convex.radialExtent Ω u (v - u)).toReal
  have hr1 : 1 < r := Convex.one_lt_toReal_radialExtent_sub hopen hconv hu hv hray
  have hs_eq : s = f u + r * (f v - f u) := by
    rw [← hfb, hb_exit, Convex.boundaryExitPt_def, map_add, map_smul, map_sub, smul_eq_mul]
  have hu_pos : 0 < s - f u := sub_pos.mpr (hf u hu)
  have hdiff_ne : f v - f u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, add_zero] at hs_eq; linarith
  have hquot : r / (r - 1) = (s - f u) / (s - f v) := by
    rw [show s - f u = r * (f v - f u) by linarith,
      show s - f v = (r - 1) * (f v - f u) by linarith, mul_div_mul_right _ _ hdiff_ne]
  rw [funkDist_of_not_euclideanRay_subset huv hray, Convex.norm_sub_boundaryExitPt_left,
    Convex.norm_sub_boundaryExitPt_right hopen hconv hu hv hray,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv.symm)), hquot]

/-- Boundary-segment Funk additivity: if $[p, q] \subseteq \partial\Omega$ for open convex $\Omega$
and $x, y, z \in \Omega$ satisfy $R(x, z) \cap [p, q] \ne \emptyset$,
$R(x, y) \cap [p, q] \ne \emptyset$, and $R(y, z) \cap [p, q] \ne \emptyset$, then
$F_\Omega(x, y) + F_\Omega(y, z) = F_\Omega(x, z)$. -/
theorem funkDist_add_eq_of_ray_inter_frontier_segment {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {p q x y z : E} (hseg : segment ℝ p q ⊆ frontier Ω)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hxz : (Convex.euclideanRay x z ∩ segment ℝ p q).Nonempty)
    (hxy : (Convex.euclideanRay x y ∩ segment ℝ p q).Nonempty)
    (hyz : (Convex.euclideanRay y z ∩ segment ℝ p q).Nonempty) :
    funkDist Ω x y + funkDist Ω y z = funkDist Ω x z := by
  set m : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm_seg : m ∈ segment ℝ p q := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_fr : m ∈ frontier Ω := hseg hm_seg
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen (hopen.interior_eq ▸ hm_fr.2)
  set s := f m
  have hle_cl : ∀ w ∈ closure Ω, f w ≤ s :=
    closure_minimal (fun w hw ↦ (hf w hw).le) (isClosed_le f.continuous continuous_const)
  have hfp_le : f p ≤ s := hle_cl p (hseg (left_mem_segment ℝ p q)).1
  have hfq_le : f q ≤ s := hle_cl q (hseg (right_mem_segment ℝ p q)).1
  have hfm : s = (1 / 2 : ℝ) * f p + (1 / 2 : ℝ) * f q := by
    dsimp [s, m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hfp : f p = s := by linarith
  have hfq : f q = s := by linarith
  have hseg_eq : ∀ b ∈ segment ℝ p q, f b = s := by
    rintro b ⟨a₁, a₂, _, _, ha₁₂, rfl⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfp, hfq, ← add_mul, ha₁₂, one_mul]
  have hx_pos : 0 < s - f x := sub_pos.mpr (hf x hx)
  have hy_pos : 0 < s - f y := sub_pos.mpr (hf y hy)
  have hz_pos : 0 < s - f z := sub_pos.mpr (hf z hz)
  rw [funkDist_eq_log_div_of_ray_inter_frontier_segment hopen hconv hseg hf hseg_eq hx hy hxy,
    funkDist_eq_log_div_of_ray_inter_frontier_segment hopen hconv hseg hf hseg_eq hy hz hyz,
    funkDist_eq_log_div_of_ray_inter_frontier_segment hopen hconv hseg hf hseg_eq hx hz hxz,
    ← Real.log_mul (div_pos hx_pos hy_pos).ne' (div_pos hy_pos hz_pos).ne',
    div_mul_div_cancel₀ hy_pos.ne']

/-- When $x, y, z \in \Omega$ have rays $R(x, z), R(x, y), R(y, z)$ meeting a boundary segment
$[p, q] \subseteq \partial\Omega$, the piecewise affine path $[x, y] * [y, z]$ on $[0, 2]$ is a
weak geodesic segment in $(\Omega, F_\Omega)$ from $x$ to $z$. -/
theorem isWeakGeodesicSegment_piecewiseAffineFunkSegment_of_ray_inter_frontier_segment
    {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {p q x y z : E}
    (hseg : segment ℝ p q ⊆ frontier Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hxz : (Convex.euclideanRay x z ∩ segment ℝ p q).Nonempty)
    (hxy : (Convex.euclideanRay x y ∩ segment ℝ p q).Nonempty)
    (hyz : (Convex.euclideanRay y z ∩ segment ℝ p q).Nonempty) :
    IsWeakGeodesicSegment (funkEDist Ω)
      (piecewiseAffineFunkSegment hconv ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩) 0 2 ⟨x, hx⟩ ⟨z, hz⟩ :=
  isWeakGeodesicSegment_piecewiseAffineFunkSegment_of_add_eq hopen hconv
    (funkDist_add_eq_of_ray_inter_frontier_segment hopen hconv hseg hx hy hz hxz hxy hyz)

private lemma affine_comb_mem_affineSpan_pair {F : Type*} [AddCommGroup F] [Module ℝ F]
    {u v : F} (t : ℝ) : (1 - t) • u + t • v ∈ affineSpan ℝ ({u, v} : Set F) := by
  have heq : (1 - t) • u + t • v = AffineMap.lineMap u v t :=
    (AffineMap.lineMap_apply_module u v t).symm
  rw [heq]
  exact AffineMap.lineMap_mem_affineSpan_pair t u v

private lemma notMem_affineSpan_frontier_segment {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {p q x : E} (hseg : segment ℝ p q ⊆ frontier Ω) (hx : x ∈ Ω) :
    x ∉ affineSpan ℝ ({p, q} : Set E) := by
  intro hx_aff
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx_aff
  rw [AffineMap.lineMap_apply_module] at ht
  have hx_int : x ∈ interior Ω := hopen.interior_eq.symm ▸ hx
  have hp_fr : p ∈ frontier Ω := hseg (left_mem_segment ℝ p q)
  have hq_fr : q ∈ frontier Ω := hseg (right_mem_segment ℝ p q)
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hden : 0 < 1 - t := by linarith
    have hp_open : p ∈ openSegment ℝ x q := by
      refine ⟨1 / (1 - t), -t / (1 - t), div_pos one_pos hden, div_pos (by linarith) hden,
        by field_simp [hden.ne']; ring, ?_⟩
      rw [← ht, smul_add, smul_smul, smul_smul, div_mul_cancel₀ 1 hden.ne', one_smul]
      have hq_coeff : 1 / (1 - t) * t + -t / (1 - t) = 0 := by field_simp [hden.ne']; ring
      rw [add_assoc, ← add_smul, hq_coeff, zero_smul, add_zero]
    exact hp_fr.2 (hconv.openSegment_interior_closure_subset_interior hx_int hq_fr.1 hp_open)
  · rw [sub_zero, one_smul, zero_smul, add_zero] at ht
    exact hp_fr.2 (ht ▸ hx_int)
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hx_seg : x ∈ segment ℝ p q :=
        ⟨1 - t, t, sub_nonneg.mpr ht1, ht0.le, sub_add_cancel 1 t, ht⟩
      exact (hseg hx_seg).2 hx_int
    · have hq_open : q ∈ openSegment ℝ x p := by
        refine ⟨1 / t, (t - 1) / t, div_pos one_pos ht0, div_pos (sub_pos.mpr ht1) ht0,
          by field_simp [ht0.ne']; ring, ?_⟩
        rw [← ht, smul_add, smul_smul, smul_smul, div_mul_cancel₀ 1 ht0.ne', one_smul]
        have hp_coeff : 1 / t * (1 - t) + (t - 1) / t = 0 := by field_simp [ht0.ne']; ring
        calc
          (1 / t * (1 - t)) • p + q + ((t - 1) / t) • p
              = (1 / t * (1 - t) + (t - 1) / t) • p + q := by rw [add_smul]; abel
          _ = q := by rw [hp_coeff, zero_smul, zero_add]
      exact hq_fr.2 (hconv.openSegment_interior_closure_subset_interior hx_int hp_fr.1 hq_open)

/-- Existence of non-affine Funk geodesic segments when $\partial\Omega$ contains a nontrivial
segment $[p, q]$ ($p \ne q$): for every $x \in \Omega$, setting
$b = \frac{1}{2} p + \frac{1}{2} q$ and $z = \frac{1}{2} x + \frac{1}{2} b \in \Omega$, there
exists $y \in \Omega$ non-collinear with $x, z$ such that the piecewise affine path
$[x, y] * [y, z]$ on $[0, 2]$ is a weak geodesic segment in $(\Omega, F_\Omega)$ whose trace is not
contained in $[x, z]$. -/
theorem exists_nonAffine_funkGeodesicSegment_of_segment_subset_frontier {Ω : Set E}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {p q : E} (hpq : p ≠ q)
    (hseg : segment ℝ p q ⊆ frontier Ω) {x : E} (hx : x ∈ Ω) :
    let z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
    ∃ (hz : z ∈ Ω) (y : E) (hy : y ∈ Ω),
      y ∉ affineSpan ℝ ({x, z} : Set E) ∧
        ¬ Collinear ℝ ({x, y, z} : Set E) ∧
        IsWeakGeodesicSegment (funkEDist Ω)
          (piecewiseAffineFunkSegment hconv ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩) 0 2 ⟨x, hx⟩ ⟨z, hz⟩ ∧
        ¬ ((Subtype.val ∘ piecewiseAffineFunkSegment hconv ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩) ''
            Set.Icc 0 2 ⊆ segment ℝ x z) := by
  intro z
  have hx_int : x ∈ interior Ω := hopen.interior_eq.symm ▸ hx
  set b : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hb_seg : b ∈ segment ℝ p q := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hb_fr : b ∈ frontier Ω := hseg hb_seg
  have hz : z ∈ Ω := interior_subset <|
    hconv.openSegment_interior_closure_subset_interior hx_int hb_fr.1
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  set b' : E := (3 / 4 : ℝ) • p + (1 / 4 : ℝ) • q
  have hb'_seg : b' ∈ segment ℝ p q := ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, rfl⟩
  have hb'_fr : b' ∈ frontier Ω := hseg hb'_seg
  set y : E := (3 / 4 : ℝ) • x + (1 / 4 : ℝ) • b'
  have hy : y ∈ Ω := interior_subset <|
    hconv.openSegment_interior_closure_subset_interior hx_int hb'_fr.1
      ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, rfl⟩
  have hray_xz : (Convex.euclideanRay x z ∩ segment ℝ p q).Nonempty :=
    ⟨b, ⟨2, by norm_num, by dsimp [z]; module⟩, hb_seg⟩
  have hray_xy : (Convex.euclideanRay x y ∩ segment ℝ p q).Nonempty :=
    ⟨b', ⟨4, by norm_num, by dsimp [y]; module⟩, hb'_seg⟩
  have hray_yz : (Convex.euclideanRay y z ∩ segment ℝ p q).Nonempty :=
    ⟨(3 / 8 : ℝ) • p + (5 / 8 : ℝ) • q,
      ⟨3, by norm_num, by dsimp [y, z, b, b']; module⟩,
      ⟨3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num, rfl⟩⟩
  have hx_not_aff : x ∉ affineSpan ℝ ({p, q} : Set E) :=
    notMem_affineSpan_frontier_segment hopen hconv hseg hx
  have hy_not_aff : y ∉ affineSpan ℝ ({x, z} : Set E) := by
    intro hy_aff
    obtain ⟨c, hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy_aff
    rw [AffineMap.lineMap_apply_module] at hc
    have hrel : b' - x = (2 * c) • (b - x) := by
      have h4 : (4 : ℝ) • (y - x) = (4 : ℝ) • (((1 - c) • x + c • z) - x) := by rw [hc]
      have hlhs : (4 : ℝ) • (y - x) = b' - x := by dsimp [y]; module
      have hrhs : (4 : ℝ) • (((1 - c) • x + c • z) - x) = (2 * c) • (b - x) := by
        dsimp [z]; module
      rwa [hlhs, hrhs] at h4
    by_cases hc1 : 2 * c = 1
    · rw [hc1, one_smul, sub_left_inj] at hrel
      apply hpq
      have hsub : (1 / 4 : ℝ) • (p - q) = b' - b := by dsimp [b, b']; module
      rw [hrel, sub_self] at hsub
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
    · have hden : 1 - 2 * c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      have hx_eq : x = (1 - (-2 * c / (1 - 2 * c))) • b' + (-2 * c / (1 - 2 * c)) • b := by
        have h1 : 1 - (-2 * c / (1 - 2 * c)) = 1 / (1 - 2 * c) := by field_simp [hden]; ring
        rw [h1]
        have h2 : (1 - 2 * c) • x = b' - (2 * c) • b := by
          calc
            (1 - 2 * c) • x = (2 * c) • (b - x) - (b' - x) + b' - (2 * c) • b := by module
            _ = b' - (2 * c) • b := by rw [hrel, sub_self, zero_add]
        calc
          x = (1 / (1 - 2 * c)) • ((1 - 2 * c) • x) := by
            rw [smul_smul, div_mul_cancel₀ 1 hden, one_smul]
          _ = (1 / (1 - 2 * c)) • (b' - (2 * c) • b) := by rw [h2]
          _ = (1 / (1 - 2 * c)) • b' + (-2 * c / (1 - 2 * c)) • b := by
            rw [smul_sub, smul_smul]; ring_nf; module
      have hb_aff : b ∈ affineSpan ℝ ({p, q} : Set E) := by
        have h : b = (1 - (1 / 2 : ℝ)) • p + (1 / 2 : ℝ) • q := by dsimp [b]; norm_num
        rw [h]; exact affine_comb_mem_affineSpan_pair (1 / 2)
      have hb'_aff : b' ∈ affineSpan ℝ ({p, q} : Set E) := by
        have h : b' = (1 - (1 / 4 : ℝ)) • p + (1 / 4 : ℝ) • q := by dsimp [b']; norm_num
        rw [h]; exact affine_comb_mem_affineSpan_pair (1 / 4)
      have hx_in : x ∈ affineSpan ℝ ({b', b} : Set E) :=
        hx_eq ▸ affine_comb_mem_affineSpan_pair (-2 * c / (1 - 2 * c))
      exact hx_not_aff ((affineSpan_pair_le_of_mem_of_mem hb'_aff hb_aff) hx_in)
  have hxz_ne : x ≠ z := fun hxz_eq ↦ by
    have hb_eq : b = x := by
      have h2 : (2 : ℝ) • (z - x) = b - x := by dsimp [z]; module
      rw [← hxz_eq, sub_self, smul_zero] at h2
      exact sub_eq_zero.mp h2.symm
    exact hb_fr.2 (hb_eq ▸ hx_int)
  have hncol : ¬ Collinear ℝ ({x, y, z} : Set E) := fun hcol ↦
    hy_not_aff (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxz_ne)
  have hnot_sub : ¬ ((Subtype.val ∘ piecewiseAffineFunkSegment hconv ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩) ''
      Set.Icc 0 2 ⊆ segment ℝ x z) := by
    intro hsub
    have hy_img : y ∈ (Subtype.val ∘ piecewiseAffineFunkSegment hconv ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩) ''
        Set.Icc 0 2 := ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
    rcases hsub hy_img with ⟨a₁, a₂, _, _, ha₁₂, hcomb⟩
    have ha₁_eq : a₁ = 1 - a₂ := by linarith
    rw [ha₁_eq] at hcomb
    exact hy_not_aff (hcomb ▸ affine_comb_mem_affineSpan_pair a₂)
  exact ⟨hz, y, hy, hy_not_aff, hncol,
    isWeakGeodesicSegment_piecewiseAffineFunkSegment_of_ray_inter_frontier_segment
      hopen hconv hseg hx hy hz hray_xz hray_xy hray_yz,
    hnot_sub⟩

end BoundarySegmentNonUniqueness

/-! ### 3. Strict Triangle Inequality at Exposed Boundary Points -/

section StrictTriangleInequality

/-- Three points $x, y, z \in \Omega$ in a real vector space are collinear if and only if they all
lie on a single compact affine segment $[u, v]$ with endpoints $u, v \in \Omega$. -/
theorem collinear_triple_iff_exists_segment_subset {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Ω : Set F} {x y z : F} (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω) :
    Collinear ℝ ({x, y, z} : Set F) ↔ ∃ u ∈ Ω, ∃ v ∈ Ω, ({x, y, z} : Set F) ⊆ segment ℝ u v := by
  refine ⟨fun hcol ↦ ?_, fun ⟨u, _, v, _, hsub⟩ ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (collinear_iff_of_mem (k := ℝ) (by simp : x ∈ ({x, y, z} : Set F))).mp hcol
    obtain ⟨ry, rfl⟩ := hw y (by simp)
    obtain ⟨rz, rfl⟩ := hw z (by simp)
    set tmin : ℝ := min 0 (min ry rz)
    set tmax : ℝ := max 0 (max ry rz)
    have hmem_Ω : ∀ r : ℝ, (r = 0 ∨ r = ry ∨ r = rz) → r • w +ᵥ x ∈ Ω := by
      rintro r (rfl | rfl | rfl)
      · simpa using hx
      · exact hy
      · exact hz
    have htmin_choice : tmin = 0 ∨ tmin = ry ∨ tmin = rz := by
      rcases min_choice 0 (min ry rz) with h0 | hm
      · exact Or.inl h0
      · rcases min_choice ry rz with hry | hrz
        · exact Or.inr (Or.inl (hm.trans hry))
        · exact Or.inr (Or.inr (hm.trans hrz))
    have htmax_choice : tmax = 0 ∨ tmax = ry ∨ tmax = rz := by
      rcases max_choice 0 (max ry rz) with h0 | hm
      · exact Or.inl h0
      · rcases max_choice ry rz with hry | hrz
        · exact Or.inr (Or.inl (hm.trans hry))
        · exact Or.inr (Or.inr (hm.trans hrz))
    refine ⟨tmin • w +ᵥ x, hmem_Ω tmin htmin_choice, tmax • w +ᵥ x, hmem_Ω tmax htmax_choice, ?_⟩
    have hseg_of_bounds : ∀ r : ℝ, tmin ≤ r → r ≤ tmax →
        r • w +ᵥ x ∈ segment ℝ (tmin • w +ᵥ x) (tmax • w +ᵥ x) := fun r hlo hhi ↦ by
      rcases (hlo.trans hhi).eq_or_lt with heq | hlt
      · have hr_eq : r = tmin := le_antisymm (hhi.trans_eq heq.symm) hlo
        rw [hr_eq, heq]; exact left_mem_segment ℝ _ _
      · set θ : ℝ := (r - tmin) / (tmax - tmin)
        have hden : 0 < tmax - tmin := sub_pos.mpr hlt
        refine ⟨1 - θ, θ, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
          div_nonneg (sub_nonneg.mpr hlo) hden.le, sub_add_cancel 1 θ, ?_⟩
        simp only [vadd_eq_add]
        have hc : (1 - θ) * tmin + θ * tmax = r := by dsimp [θ]; field_simp [hden.ne']; ring
        rw [← hc]; module
    rintro p (rfl | rfl | rfl)
    · simpa using hseg_of_bounds 0 (min_le_left _ _) (le_max_left _ _)
    · exact hseg_of_bounds ry ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact hseg_of_bounds rz ((min_le_right _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
  · have haff : ∀ p : F, p ∈ segment ℝ u v → p ∈ affineSpan ℝ ({u, v} : Set F) := by
      rintro p ⟨a, b, _, _, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      exact affine_comb_mem_affineSpan_pair b
    exact collinear_triple_of_mem_affineSpan_pair
      (haff x (hsub (by simp))) (haff y (hsub (by simp))) (haff z (hsub (by simp)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma strict_log_lower_bound_of_exposed {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {ν b : E} {s : ℝ} (hpos : ∀ w ∈ Ω, 0 < s - ⟪ν, w⟫)
    (huniq_cl : ∀ w ∈ closure Ω, s - ⟪ν, w⟫ = 0 → w = b)
    {u v : E} (hu : u ∈ Ω) (hv : v ∈ Ω) (hh : s - ⟪ν, v⟫ < s - ⟪ν, u⟫)
    (hnot_line : ∀ t : ℝ, u + t • (v - u) ≠ b) :
    Real.log ((s - ⟪ν, u⟫) / (s - ⟪ν, v⟫)) < funkDist Ω u v := by
  set hu_val := s - ⟪ν, u⟫
  set hv_val := s - ⟪ν, v⟫
  have hu0 : 0 < hu_val := hpos u hu
  have hv0 : 0 < hv_val := hpos v hv
  have hdiff : 0 < hu_val - hv_val := sub_pos.mpr hh
  set tD : ℝ := hu_val / (hu_val - hv_val)
  have htD1 : 1 < tD := (one_lt_div hdiff).mpr (by linarith)
  set w' : E := u + tD • (v - u)
  have hw'_zero : s - ⟪ν, w'⟫ = 0 := by
    dsimp [w', tD, hu_val, hv_val]
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    have hmul : (s - ⟪ν, u⟫) / (s - ⟪ν, u⟫ - (s - ⟪ν, v⟫)) * (⟪ν, v⟫ - ⟪ν, u⟫) =
        s - ⟪ν, u⟫ := by
      have heq : ⟪ν, v⟫ - ⟪ν, u⟫ = s - ⟪ν, u⟫ - (s - ⟪ν, v⟫) := by ring
      rw [heq, div_mul_cancel₀ _ hdiff.ne']
    linarith
  have hw'_not_cl : w' ∉ closure Ω := fun hcl ↦ hnot_line tD (huniq_cl w' hcl hw'_zero)
  have hray_uv : ¬ (Convex.euclideanRay u v ⊆ Ω) := fun hsub ↦
    hw'_not_cl (subset_closure (hsub ⟨tD, zero_le_one.trans htD1.le, rfl⟩))
  have huv_ne : u ≠ v := Convex.ne_of_not_euclideanRay_subset hu hray_uv
  set ruv := (Convex.radialExtent Ω u (v - u)).toReal
  have hruv1 : 1 < ruv := Convex.one_lt_toReal_radialExtent_sub hopen hconv hu hv hray_uv
  have hruv_pos : 0 < ruv := zero_lt_one.trans hruv1
  have hexit_cl : u + ruv • (v - u) ∈ closure Ω :=
    (Convex.boundaryExitPt_mem_frontier hopen hconv hu hv hray_uv).1
  have hruv_lt : ruv < tD := by
    by_contra hle; push Not at hle
    have hw'_comb : (1 - tD / ruv) • u + (tD / ruv) • (u + ruv • (v - u)) = w' := by
      dsimp [w']
      rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hruv_pos.ne']; abel
    have hw'_in : w' ∈ closure Ω :=
      hw'_comb ▸ hconv.closure (subset_closure hu) hexit_cl
        (sub_nonneg.mpr ((div_le_one hruv_pos).mpr hle))
        (div_nonneg (zero_le_one.trans htD1.le) hruv_pos.le) (sub_add_cancel 1 (tD / ruv))
    exact hw'_not_cl hw'_in
  have htD_sub : 0 < tD - 1 := sub_pos.mpr htD1
  have hruv_sub : 0 < ruv - 1 := sub_pos.mpr hruv1
  have hquot_tD : hu_val / hv_val = tD / (tD - 1) := by
    have hsub : tD - 1 = hv_val / (hu_val - hv_val) := by
      dsimp [tD]; rw [div_sub_one hdiff.ne']; ring_nf
    rw [hsub, div_div_div_cancel_right₀ hdiff.ne']
  have hquot_lt : tD / (tD - 1) < ruv / (ruv - 1) := by
    have h1 : tD / (tD - 1) = 1 + (tD - 1)⁻¹ := by field_simp [htD_sub.ne']; ring
    have h2 : ruv / (ruv - 1) = 1 + (ruv - 1)⁻¹ := by field_simp [hruv_sub.ne']; ring
    rw [h1, h2]
    exact add_lt_add_right ((inv_lt_inv₀ htD_sub hruv_sub).mpr (by linarith)) 1
  rw [funkDist_of_not_euclideanRay_subset huv_ne hray_uv, Convex.norm_sub_boundaryExitPt_left,
    Convex.norm_sub_boundaryExitPt_right hopen hconv hu hv hray_uv,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv_ne.symm)), hquot_tD]
  exact Real.log_lt_log (div_pos (zero_lt_one.trans htD1) htD_sub) hquot_lt

/-- Strict triangle inequality at exposed boundary exit points: if $\Omega \subseteq E$ is open and
convex, $x, z \in \Omega$ satisfy $R(x, z) \not\subseteq \Omega$, and the exit point
$b = a^+(x, z)$ admits a support hyperplane $D$ of $\Omega$ at $b$ with
$\partial\Omega \cap D = \{b\}$, then $F_\Omega(x, z) < F_\Omega(x, y) + F_\Omega(y, z)$ for every
$y \in \Omega \setminus \mathrm{aff}(x, z)$. -/
theorem funkDist_lt_add_of_isSupportHyperplaneAt_unique_inter {Ω : Set E}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {x y z : E} {D : AffineSubspace ℝ E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω) (hray : ¬ (Convex.euclideanRay x z ⊆ Ω))
    (hD : Convex.IsSupportHyperplaneAt Ω D (Convex.boundaryExitPt Ω x z))
    (hinter : frontier Ω ∩ (D : Set E) = {Convex.boundaryExitPt Ω x z})
    (hy_aff : y ∉ affineSpan ℝ ({x, z} : Set E)) :
    funkDist Ω x z < funkDist Ω x y + funkDist Ω y z := by
  set b := Convex.boundaryExitPt Ω x z
  obtain ⟨⟨_, ν, s, hν_ne, rfl, hle_ri⟩, _, hb_D⟩ := hD
  have hb_eq : ⟪ν, b⟫ = s := hb_D
  have hlt_Ω : ∀ w ∈ Ω, ⟪ν, w⟫ < s := fun w hw ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen w hw
    have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν_ne
    set δ := ε / (2 * ‖ν‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hν_pos)
    have hw' : w + δ • ν ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
      calc
        δ * ‖ν‖ = ε / 2 := by dsimp [δ]; field_simp [hν_pos.ne']
        _ < ε := half_lt_self hε
    have hle := hle_ri _ (interior_subset_intrinsicInterior (hopen.interior_eq.symm ▸ hw'))
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    linarith [mul_pos hδ (sq_pos_of_pos hν_pos)]
  have hpos : ∀ w ∈ Ω, 0 < s - ⟪ν, w⟫ := fun w hw ↦ sub_pos.mpr (hlt_Ω w hw)
  have huniq_cl : ∀ w ∈ closure Ω, s - ⟪ν, w⟫ = 0 → w = b := fun w hw_cl hw0 ↦ by
    have hw_eq : ⟪ν, w⟫ = s := by linarith
    have hw_not_Ω : w ∉ Ω := fun hwΩ ↦ (hlt_Ω w hwΩ).ne hw_eq
    have hw_fr : w ∈ frontier Ω := ⟨hw_cl, hopen.interior_eq.symm ▸ hw_not_Ω⟩
    exact mem_singleton_iff.mp (hinter ▸ ⟨hw_fr, hw_eq⟩)
  have hxz_ne : x ≠ z := Convex.ne_of_not_euclideanRay_subset hx hray
  set r := (Convex.radialExtent Ω x (z - x)).toReal
  have hr1 : 1 < r := Convex.one_lt_toReal_radialExtent_sub hopen hconv hx hz hray
  have hb_ray : s = ⟪ν, x⟫ + r * (⟪ν, z⟫ - ⟪ν, x⟫) := by
    rw [← hb_eq]; dsimp [b]; rw [Convex.boundaryExitPt_def, inner_add_right,
      real_inner_smul_right, inner_sub_right]
  have hx_val_pos : 0 < s - ⟪ν, x⟫ := hpos x hx
  have hz_val_pos : 0 < s - ⟪ν, z⟫ := hpos z hz
  have hy_val_pos : 0 < s - ⟪ν, y⟫ := hpos y hy
  have hdiff_zx : 0 < ⟪ν, z⟫ - ⟪ν, x⟫ := by
    have hmul : r * (⟪ν, z⟫ - ⟪ν, x⟫) = s - ⟪ν, x⟫ := by linarith
    exact pos_of_mul_pos_right (hmul ▸ hx_val_pos) (zero_le_one.trans hr1.le)
  have hzx_lt : s - ⟪ν, z⟫ < s - ⟪ν, x⟫ := by linarith
  have hxz_funk : funkDist Ω x z = Real.log ((s - ⟪ν, x⟫) / (s - ⟪ν, z⟫)) := by
    have hquot : r / (r - 1) = (s - ⟪ν, x⟫) / (s - ⟪ν, z⟫) := by
      rw [show s - ⟪ν, x⟫ = r * (⟪ν, z⟫ - ⟪ν, x⟫) by linarith,
        show s - ⟪ν, z⟫ = (r - 1) * (⟪ν, z⟫ - ⟪ν, x⟫) by linarith,
        mul_div_mul_right _ _ hdiff_zx.ne']
    rw [funkDist_of_not_euclideanRay_subset hxz_ne hray, Convex.norm_sub_boundaryExitPt_left,
      Convex.norm_sub_boundaryExitPt_right hopen hconv hx hz hray,
      mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxz_ne.symm)), hquot]
  have hnot_xy : ∀ t : ℝ, x + t • (y - x) ≠ b := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [zero_smul, add_zero] at ht; exact (hlt_Ω x hx).ne (ht ▸ hb_eq)
    · have hy_eq : y = (1 - r / t) • x + (r / t) • z := by
        have hsub : t • (y - x) = r • (z - x) := by
          calc
            t • (y - x) = (x + t • (y - x)) - x := by abel
            _ = b - x := by rw [ht]
            _ = r • (z - x) := by dsimp [b, r]; rw [Convex.boundaryExitPt_def]; abel
        calc
          y = x + t⁻¹ • (t • (y - x)) := by rw [inv_smul_smul₀ ht0]; abel
          _ = x + t⁻¹ • (r • (z - x)) := by rw [hsub]
          _ = (1 - r / t) • x + (r / t) • z := by rw [smul_smul, div_eq_inv_mul]; module
      exact hy_aff (hy_eq ▸ affine_comb_mem_affineSpan_pair (r / t))
  have hnot_yz : ∀ t : ℝ, y + t • (z - y) ≠ b := fun t ht ↦ by
    rcases eq_or_ne t 1 with rfl | ht1
    · have hzb : z = b := by simpa using ht
      exact (hlt_Ω z hz).ne (hzb ▸ hb_eq)
    · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      have hy_eq : y = (1 - (r - t) / (1 - t)) • x + ((r - t) / (1 - t)) • z := by
        have h1 : 1 - (r - t) / (1 - t) = (1 - r) / (1 - t) := by field_simp [h1t]; ring
        rw [h1]
        have hlin : (1 - t) • y = (1 - r) • x + (r - t) • z := by
          calc
            (1 - t) • y = (y + t • (z - y)) - t • z := by module
            _ = b - t • z := by rw [ht]
            _ = (x + r • (z - x)) - t • z := rfl
            _ = (1 - r) • x + (r - t) • z := by module
        calc
          y = (1 - t)⁻¹ • ((1 - t) • y) := by rw [inv_smul_smul₀ h1t]
          _ = (1 - t)⁻¹ • ((1 - r) • x + (r - t) • z) := by rw [hlin]
          _ = ((1 - r) / (1 - t)) • x + ((r - t) / (1 - t)) • z := by
            rw [smul_add, smul_smul, smul_smul]; ring_nf
      exact hy_aff (hy_eq ▸ affine_comb_mem_affineSpan_pair ((r - t) / (1 - t)))
  rw [hxz_funk]
  rcases le_or_gt (s - ⟪ν, y⟫) (s - ⟪ν, z⟫) with hyz_le | hzy_lt
  · have hxy_lt := strict_log_lower_bound_of_exposed hopen hconv hpos huniq_cl hx hy
      (hyz_le.trans_lt hzx_lt) hnot_xy
    have hlog_le : Real.log ((s - ⟪ν, x⟫) / (s - ⟪ν, z⟫)) ≤
        Real.log ((s - ⟪ν, x⟫) / (s - ⟪ν, y⟫)) :=
      Real.log_le_log (div_pos hx_val_pos hz_val_pos)
        (div_le_div_of_nonneg_left hx_val_pos.le hy_val_pos hyz_le)
    linarith [funkDist_nonneg hopen hconv hy hz]
  · rcases le_or_gt (s - ⟪ν, x⟫) (s - ⟪ν, y⟫) with hxy_le | hyx_lt
    · have hyz_lt := strict_log_lower_bound_of_exposed hopen hconv hpos huniq_cl hy hz
        (hzx_lt.trans_le hxy_le) hnot_yz
      have hlog_le : Real.log ((s - ⟪ν, x⟫) / (s - ⟪ν, z⟫)) ≤
          Real.log ((s - ⟪ν, y⟫) / (s - ⟪ν, z⟫)) :=
        Real.log_le_log (div_pos hx_val_pos hz_val_pos)
          (div_le_div_of_nonneg_right hxy_le hz_val_pos.le)
      linarith [funkDist_nonneg hopen hconv hx hy]
    · have hxy_lt := strict_log_lower_bound_of_exposed hopen hconv hpos huniq_cl hx hy
        hyx_lt hnot_xy
      have hyz_lt := strict_log_lower_bound_of_exposed hopen hconv hpos huniq_cl hy hz
        hzy_lt hnot_yz
      have hlog_add : Real.log ((s - ⟪ν, x⟫) / (s - ⟪ν, z⟫)) =
          Real.log ((s - ⟪ν, x⟫) / (s - ⟪ν, y⟫)) + Real.log ((s - ⟪ν, y⟫) / (s - ⟪ν, z⟫)) := by
        rw [← Real.log_mul (div_pos hx_val_pos hy_val_pos).ne' (div_pos hy_val_pos hz_val_pos).ne',
          div_mul_div_cancel₀ hy_val_pos.ne']
      linarith

private lemma not_euclideanRay_subset_of_isBounded {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set F} (hbdd : Bornology.IsBounded Ω) {x z : F} (hxz : x ≠ z) :
    ¬ (Convex.euclideanRay x z ⊆ Ω) := by
  intro hray
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x
  have hzx : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz.symm)
  set t : ℝ := (|R| + 1) / ‖z - x‖
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hzx.le
  have hmem := hR (hray ⟨t, ht0, rfl⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hzx.ne'] at hmem
  linarith [le_abs_self R]

/-- Strict triangle inequality on bounded strictly convex domains: in a finite-dimensional real
inner product space, if $\Omega$ is bounded and strictly convex, then every non-collinear triple
$x, y, z \in \Omega$ satisfies $F_\Omega(x, z) < F_\Omega(x, y) + F_\Omega(y, z)$. -/
theorem funkDist_lt_add_of_not_collinear [FiniteDimensional ℝ E] {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {x y z : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hncol : ¬ Collinear ℝ ({x, y, z} : Set E)) :
    funkDist Ω x z < funkDist Ω x y + funkDist Ω y z := by
  have hxz : x ≠ z := ne₁₃_of_not_collinear hncol
  have hray : ¬ (Convex.euclideanRay x z ⊆ Ω) := not_euclideanRay_subset_of_isBounded hbdd hxz
  set b := Convex.boundaryExitPt Ω x z
  have hb_fr : b ∈ frontier Ω := Convex.boundaryExitPt_mem_frontier hsc.isOpen hsc.convex hx hz hray
  obtain ⟨D, hD⟩ := Convex.exists_isSupportHyperplaneAt_of_mem_frontier hsc.convex hb_fr
  obtain ⟨b₀, hb₀_mem, hb₀_uniq⟩ :=
    (Convex.isStrictlyConvexDomain_iff_unique_frontier_inter hsc.isOpen hsc.convex).mp hsc D
      hD.isSupportHyperplane
  have hb_eq_b₀ : b = b₀ := hb₀_uniq b ⟨hb_fr, hD.mem_affineSubspace⟩
  have hinter : frontier Ω ∩ (D : Set E) = {b} := by
    ext w; simp only [mem_singleton_iff]
    exact ⟨fun hw ↦ (hb₀_uniq w hw).trans hb_eq_b₀.symm,
      fun hw ↦ hw ▸ ⟨hb_fr, hD.mem_affineSubspace⟩⟩
  have hy_aff : y ∉ affineSpan ℝ ({x, z} : Set E) := fun hmem ↦ by
    have hset : ({x, y, z} : Set E) = {y, x, z} := Set.insert_comm x y {z}
    exact hncol (hset ▸ collinear_insert_of_mem_affineSpan_pair hmem)
  exact funkDist_lt_add_of_isSupportHyperplaneAt_unique_inter hsc.isOpen hsc.convex hx hy hz hray
    hD hinter hy_aff

/-- Segment-exclusion form of the strict triangle inequality on bounded strictly convex domains:
if no segment $[u, v]$ with $u, v \in \Omega$ contains $\{x, y, z\}$, then
$F_\Omega(x, z) < F_\Omega(x, y) + F_\Omega(y, z)$. -/
theorem funkDist_lt_add_of_not_subset_segment [FiniteDimensional ℝ E] {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {x y z : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hseg : ¬ ∃ u ∈ Ω, ∃ v ∈ Ω, ({x, y, z} : Set E) ⊆ segment ℝ u v) :
    funkDist Ω x z < funkDist Ω x y + funkDist Ω y z :=
  funkDist_lt_add_of_not_collinear hsc hbdd hx hy hz
    (fun hcol ↦ hseg ((collinear_triple_iff_exists_segment_subset hx hy hz).mp hcol))

end StrictTriangleInequality

/-! ### 4. Uniqueness of Geodesic Segments and Equivalence of Convexities -/

section GeodesicUniquenessAndConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Monotone affine reparametrization theorem for Funk geodesic segments on bounded strictly convex
domains: for every weak geodesic segment $\gamma : [a, b] \to \Omega$ from $x$ to $z$, there exists
a monotone function $s : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ taking values in $[0, 1]$ with
$s(a) = 0$, $s(b) = 1$ when $a < b$, and $\gamma(t) = (1 - s(t)) x + s(t) z$ for all
$t \in [a, b]$. -/
theorem exists_monotoneOn_param_of_isWeakGeodesicSegment_funkEDist {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {a b : ℝ} {x z : Ω} {γ : ℝ → Ω}
    (hγ : IsWeakGeodesicSegment (funkEDist Ω) γ a b x z) :
    ∃ s : ℝ → ℝ, MonotoneOn s (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, s t ∈ Set.Icc (0 : ℝ) 1) ∧
      s a = 0 ∧ (a < b → s b = 1) ∧
      ∀ t ∈ Set.Icc a b, (γ t).1 = (1 - s t) • x.1 + s t • z.1 := by
  have hwm : IsWeakMetric (funkSubDist Ω) := isWeakMetric_funkSubDist hsc.isOpen hsc.convex hbdd
  have hab : a ≤ b := hγ.le
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun _ ↦ 0, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
      rfl, fun hlt ↦ False.elim (lt_irrefl a hlt), fun t ht ↦ ?_⟩
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    simp [hγ.apply_left]
  · rcases eq_or_ne x z with rfl | hxz
    · have hconst : ∀ t ∈ Set.Icc a b, γ t = x := fun t ht ↦ by
        have hadd := hγ.edist_add_edist ht
        rw [(isWeakEMetric_funkEDist hsc.isOpen hsc.convex).self x, add_eq_zero] at hadd
        exact ((isStronglySeparating_funkEDist hsc.isOpen hsc.convex hbdd).eq_of_eq_zero
          hadd.1).symm
      set s : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hab_lt
      refine ⟨s, fun t₁ _ t₂ _ h₁₂ ↦ div_le_div_of_nonneg_right (by linarith) hba.le,
        fun t ht ↦ ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le,
          (div_le_one hba).mpr (by linarith [ht.2])⟩,
        by simp [s], fun _ ↦ div_self hba.ne', fun t ht ↦ ?_⟩
      rw [hconst t ht, sub_smul, one_smul]; abel
    · have hxz_val : x.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hxz
      have hnz_sq : 0 < ‖z.1 - x.1‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz_val.symm))
      set s : ℝ → ℝ := fun t ↦ ⟪(γ t).1 - x.1, z.1 - x.1⟫ / ‖z.1 - x.1‖ ^ 2
      have hγ_add_real : ∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
          t₃ ∈ Set.Icc a b → t₁ ≤ t₂ → t₂ ≤ t₃ →
          funkDist Ω (γ t₁).1 (γ t₂).1 + funkDist Ω (γ t₂).1 (γ t₃).1 =
            funkDist Ω (γ t₁).1 (γ t₃).1 :=
        (isWeakGeodesicOn_ofReal_iff (d := funkSubDist Ω)
          (fun u v ↦ funkDist_nonneg hsc.isOpen hsc.convex u.2 v.2)).mp hγ.isWeakGeodesicOn
      have hparam : ∀ t ∈ Set.Icc a b, (γ t).1 = (1 - s t) • x.1 + s t • z.1 := by
        intro t ht
        have hadd : funkDist Ω x.1 (γ t).1 + funkDist Ω (γ t).1 z.1 = funkDist Ω x.1 z.1 := by
          simpa [hγ.apply_left, hγ.apply_right] using
            hγ_add_real ⟨le_rfl, hab⟩ ht ⟨hab, le_rfl⟩ ht.1 ht.2
        have hcol : Collinear ℝ ({x.1, (γ t).1, z.1} : Set E) := by
          by_contra hncol
          linarith [funkDist_lt_add_of_not_collinear hsc hbdd x.2 (γ t).2 z.2 hncol]
        have haff : (γ t).1 ∈ affineSpan ℝ ({x.1, z.1} : Set E) :=
          hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxz_val
        obtain ⟨c, hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp haff
        rw [AffineMap.lineMap_apply_module] at hc
        have hst_eq : s t = c := by
          dsimp [s]
          have hsub : (γ t).1 - x.1 = c • (z.1 - x.1) := by rw [← hc]; module
          rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq,
            mul_div_cancel_right₀ _ hnz_sq.ne']
        rw [hst_eq, hc]
      have hs_bounds : ∀ t ∈ Set.Icc a b, s t ∈ Set.Icc (0 : ℝ) 1 := by
        intro t ht
        have hadd : funkDist Ω x.1 (γ t).1 + funkDist Ω (γ t).1 z.1 = funkDist Ω x.1 z.1 := by
          simpa [hγ.apply_left, hγ.apply_right] using
            hγ_add_real ⟨le_rfl, hab⟩ ht ⟨hab, le_rfl⟩ ht.1 ht.2
        have hpt := hparam t ht
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          set θ : ℝ := (-s t) / (1 - s t)
          have hden : 0 < 1 - s t := by linarith
          have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
          have hx_comb : x.1 = (1 - θ) • (γ t).1 + θ • z.1 := by
            rw [hpt]
            have h1 : (1 - θ) * (1 - s t) = 1 := by dsimp [θ]; field_simp [hden.ne']; ring
            have h2 : (1 - θ) * s t + θ = 0 := by dsimp [θ]; field_simp [hden.ne']; ring
            rw [smul_add, smul_smul, smul_smul, h1, one_smul, add_assoc, ← add_smul, h2,
              zero_smul, add_zero]
          have hcol_add : funkDist Ω (γ t).1 x.1 + funkDist Ω x.1 z.1 =
              funkDist Ω (γ t).1 z.1 := by
            have h := funkDist_affine_comb_add hsc.isOpen hsc.convex (γ t).2 z.2 hθ
            rwa [← hx_comb] at h
          have h0_le : funkSubDist Ω x (γ t) ≤ 0 := by
            rw [funkSubDist_apply]
            linarith [funkDist_nonneg hsc.isOpen hsc.convex (γ t).2 x.2]
          have hxeq : x = γ t := hwm.eq_of_eq_zero
            (le_antisymm h0_le (funkDist_nonneg hsc.isOpen hsc.convex x.2 (γ t).2))
          have hs0 : s t = 0 := by dsimp [s]; rw [← hxeq, sub_self, inner_zero_left, zero_div]
          linarith
        · by_contra hgt; push Not at hgt
          have hst_pos : 0 < s t := zero_lt_one.trans hgt
          set θ : ℝ := 1 / s t
          have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg zero_le_one hst_pos.le, (div_le_one hst_pos).mpr hgt.le⟩
          have hz_comb : z.1 = (1 - θ) • x.1 + θ • (γ t).1 := by
            rw [hpt]
            have h1 : (1 - θ) + θ * (1 - s t) = 0 := by dsimp [θ]; field_simp [hst_pos.ne']; ring
            have h2 : θ * s t = 1 := div_mul_cancel₀ 1 hst_pos.ne'
            rw [smul_add, smul_smul, smul_smul, h2, one_smul, ← add_assoc, ← add_smul, h1,
              zero_smul, zero_add]
          have hcol_add : funkDist Ω x.1 z.1 + funkDist Ω z.1 (γ t).1 =
              funkDist Ω x.1 (γ t).1 := by
            have h := funkDist_affine_comb_add hsc.isOpen hsc.convex x.2 (γ t).2 hθ
            rwa [← hz_comb] at h
          have h0_le : funkSubDist Ω (γ t) z ≤ 0 := by
            rw [funkSubDist_apply]
            linarith [funkDist_nonneg hsc.isOpen hsc.convex z.2 (γ t).2]
          have hzeq : γ t = z := hwm.eq_of_eq_zero
            (le_antisymm h0_le (funkDist_nonneg hsc.isOpen hsc.convex (γ t).2 z.2))
          have hs1 : s t = 1 := by
            dsimp [s]; rw [hzeq, real_inner_self_eq_norm_sq, div_self hnz_sq.ne']
          linarith
      have hmono : MonotoneOn s (Set.Icc a b) := by
        intro t₁ ht₁ t₂ ht₂ h₁₂
        by_contra hlt; push Not at hlt
        have hs₁ := hs_bounds t₁ ht₁
        have hs₂ := hs_bounds t₂ ht₂
        have hden : 0 < 1 - s t₂ := by linarith [hs₁.2]
        set θ : ℝ := (s t₁ - s t₂) / (1 - s t₂)
        have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith [hs₁.2])⟩
        have hcomb : (γ t₁).1 = (1 - θ) • (γ t₂).1 + θ • z.1 := by
          rw [hparam t₁ ht₁, hparam t₂ ht₂]
          have h1 : (1 - θ) * (1 - s t₂) = 1 - s t₁ := by dsimp [θ]; field_simp [hden.ne']; ring
          have h2 : (1 - θ) * s t₂ + θ = s t₁ := by dsimp [θ]; field_simp [hden.ne']; ring
          rw [smul_add, smul_smul, smul_smul, h1, add_assoc, ← add_smul, h2]
        have hcol_add : funkDist Ω (γ t₂).1 (γ t₁).1 + funkDist Ω (γ t₁).1 z.1 =
            funkDist Ω (γ t₂).1 z.1 := by
          have h := funkDist_affine_comb_add hsc.isOpen hsc.convex (γ t₂).2 z.2 hθ
          rwa [← hcomb] at h
        have hgeo_add : funkDist Ω (γ t₁).1 (γ t₂).1 + funkDist Ω (γ t₂).1 z.1 =
            funkDist Ω (γ t₁).1 z.1 := by
          simpa [hγ.apply_right] using hγ_add_real ht₁ ht₂ ⟨hab, le_rfl⟩ h₁₂ ht₂.2
        have h0_le : funkSubDist Ω (γ t₁) (γ t₂) ≤ 0 := by
          rw [funkSubDist_apply]
          linarith [funkDist_nonneg hsc.isOpen hsc.convex (γ t₂).2 (γ t₁).2]
        have heq₁₂ : γ t₁ = γ t₂ := hwm.eq_of_eq_zero
          (le_antisymm h0_le (funkDist_nonneg hsc.isOpen hsc.convex (γ t₁).2 (γ t₂).2))
        have hseq : s t₁ = s t₂ := by dsimp [s]; rw [heq₁₂]
        linarith
      refine ⟨s, hmono, hs_bounds, ?_, fun _ ↦ ?_, hparam⟩
      · dsimp [s]; rw [hγ.apply_left, sub_self, inner_zero_left, zero_div]
      · dsimp [s]; rw [hγ.apply_right, real_inner_self_eq_norm_sq, div_self hnz_sq.ne']

/-- Trace inclusion: on a bounded strictly convex domain, every weak geodesic segment $\gamma$ from
$x$ to $z$ on $[a, b]$ maps $[a, b]$ into the affine segment $[x, z]$. -/
theorem image_coe_subset_segment_of_isWeakGeodesicSegment_funkEDist {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {a b : ℝ} {x z : Ω} {γ : ℝ → Ω}
    (hγ : IsWeakGeodesicSegment (funkEDist Ω) γ a b x z) :
    (Subtype.val ∘ γ) '' Set.Icc a b ⊆ segment ℝ x.1 z.1 := by
  obtain ⟨s, _, hs_Icc, _, _, hparam⟩ :=
    exists_monotoneOn_param_of_isWeakGeodesicSegment_funkEDist hsc hbdd hγ
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨1 - s t, s t, sub_nonneg.mpr (hs_Icc t ht).2, (hs_Icc t ht).1, sub_add_cancel 1 (s t),
    (hparam t ht).symm⟩

/-- Trace equality for continuous geodesic segments: on a bounded strictly convex domain, every
continuous weak geodesic segment $\gamma$ on $[a, b]$ from $x$ to $z$ has trace equal to
$[x, z]$. -/
theorem image_coe_eq_segment_of_isWeakGeodesicSegment_funkEDist {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {a b : ℝ} {x z : Ω} {γ : ℝ → Ω}
    (hγ : IsWeakGeodesicSegment (funkEDist Ω) γ a b x z)
    (hcont : ContinuousOn γ (Set.Icc a b)) :
    (Subtype.val ∘ γ) '' Set.Icc a b = segment ℝ x.1 z.1 := by
  refine Subset.antisymm
    (image_coe_subset_segment_of_isWeakGeodesicSegment_funkEDist hsc hbdd hγ) ?_
  rcases hγ.le.eq_or_lt with rfl | hab_lt
  · have hxz : x = z := hγ.apply_left.symm.trans hγ.apply_right
    rw [← hxz, segment_same]
    exact singleton_subset_iff.mpr ⟨a, ⟨le_rfl, le_rfl⟩, by simp [hγ.apply_left]⟩
  · rcases eq_or_ne x z with rfl | hxz
    · rw [segment_same]
      exact singleton_subset_iff.mpr ⟨a, ⟨le_rfl, hab_lt.le⟩, by simp [hγ.apply_left]⟩
    · obtain ⟨s, _, _, hsa, hsb, hparam⟩ :=
        exists_monotoneOn_param_of_isWeakGeodesicSegment_funkEDist hsc hbdd hγ
      have hxz_val : x.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hxz
      have hnz_sq : ‖z.1 - x.1‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxz_val.symm))
      have hs_eq : Set.EqOn s
          (fun t ↦ ⟪(γ t).1 - x.1, z.1 - x.1⟫ / ‖z.1 - x.1‖ ^ 2) (Set.Icc a b) := fun t ht ↦ by
        have hsub : (γ t).1 - x.1 = s t • (z.1 - x.1) := by rw [hparam t ht]; module
        dsimp only
        rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hnz_sq]
      have hs_cont : ContinuousOn s (Set.Icc a b) := by
        refine ContinuousOn.congr ?_ hs_eq
        exact (((continuous_subtype_val.comp_continuousOn hcont).sub continuousOn_const).inner
          continuousOn_const).div_const _
      rintro w ⟨u, v, hu, hv, huv, rfl⟩
      have hv_Icc : v ∈ Set.Icc (s a) (s b) := by
        rw [hsa, hsb hab_lt]; exact ⟨hv, by linarith⟩
      obtain ⟨t, ht, hst⟩ := intermediate_value_Icc hab_lt.le hs_cont hv_Icc
      have hu_eq : u = 1 - v := by linarith
      exact ⟨t, ht, by simp only [Function.comp_apply, hparam t ht, hst, hu_eq]⟩

/-- Equivalence of Euclidean convexity and Funk weak geodesic convexity on bounded strictly convex
domains: for any $Y \subseteq \Omega$, `Subtype.val '' Y` is affine-convex in $E$ if and only if
$Y$ is weakly geodesically convex in $(\Omega, F_\Omega)$. -/
theorem convex_image_val_iff_isWeakGeodesicallyConvex_funkEDist {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω) (Y : Set Ω) :
    Convex ℝ (Subtype.val '' Y) ↔ IsWeakGeodesicallyConvex (funkEDist Ω) Y := by
  refine ⟨fun hconvY x z hx hz a b γ hγ t ht ↦ ?_, fun hgeo ↦ ?_⟩
  · have hmem_seg : (γ t).1 ∈ segment ℝ x.1 z.1 :=
      image_coe_subset_segment_of_isWeakGeodesicSegment_funkEDist hsc hbdd hγ ⟨t, ht, rfl⟩
    rcases hconvY.segment_subset ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩ hmem_seg with ⟨w, hwY, hw_eq⟩
    exact Subtype.ext hw_eq ▸ hwY
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ u v hu hv huv
    have hv1 : v ≤ 1 := by linarith
    have hu_eq : u = 1 - v := by linarith
    have hseg := isWeakGeodesicSegment_affineFunkSegment_of_lt hsc.isOpen hsc.convex
      (zero_lt_one : (0 : ℝ) < 1) x z
    refine ⟨affineFunkSegment hsc.convex 0 1 x z v, hgeo hx hz hseg ⟨hv, hv1⟩, ?_⟩
    rw [coe_affineFunkSegment_of_mem_Icc hsc.convex zero_lt_one x z ⟨hv, hv1⟩]
    simp [hu_eq]

/-- Set-level equivalence of Euclidean convexity and Funk weak geodesic convexity for subsets
$S \subseteq \Omega$ of a bounded strictly convex domain $\Omega$. -/
theorem convex_iff_isWeakGeodesicallyConvex_preimage_funkEDist {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {S : Set E} (hS : S ⊆ Ω) :
    Convex ℝ S ↔ IsWeakGeodesicallyConvex (funkEDist Ω) ((Subtype.val : Ω → E) ⁻¹' S) := by
  have himg : Subtype.val '' ((Subtype.val : Ω → E) ⁻¹' S) = S := by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hS]
  have hiff := convex_image_val_iff_isWeakGeodesicallyConvex_funkEDist hsc hbdd
    ((Subtype.val : Ω → E) ⁻¹' S)
  rwa [himg] at hiff

end GeodesicUniquenessAndConvexity

end Metric

end
