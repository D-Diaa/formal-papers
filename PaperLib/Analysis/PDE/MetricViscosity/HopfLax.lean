/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Half-Line Convex Duality and Metric Hopf–Lax Evolutions

Half-line Legendre–Fenchel duality on $[0, \infty)$, metric and Eikonal Hopf–Lax evolutions,
finite speed of propagation, geodesic semigroup regularity, and power-to-Eikonal approximation.

## Main declarations

- `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian`,
  `PaperLib.MetricViscosity.powerHamiltonian`,
  `PaperLib.MetricViscosity.isCoerciveConvexHamiltonian_powerHamiltonian`,
  `PaperLib.MetricViscosity.not_isCoerciveConvexHamiltonian_id`,
  `PaperLib.MetricViscosity.not_isCoerciveConvexHamiltonian_sq_sub`.
- `PaperLib.MetricViscosity.halfLineLegendre`,
  `PaperLib.MetricViscosity.halfLineLegendre_powerHamiltonian`,
  `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.exists_nonneg_halfLineLegendre_eq`,
`PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.isCoerciveConvexHamiltonian_halfLineLegendre`
  and `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.halfLineLegendre_halfLineLegendre`.
- `PaperLib.MetricViscosity.metricHopfLax`, `PaperLib.MetricViscosity.metricSupHopfLax`,
  `PaperLib.MetricViscosity.eikonalInfHopfLax`, `PaperLib.MetricViscosity.eikonalSupHopfLax`,
  `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.exists_propagationSpeed`.
- `PaperLib.MetricViscosity.IsGeodesicSpace.exists_dist_le_and_dist_le`,
  `PaperLib.MetricViscosity.eikonalInfHopfLax_add`,
  `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.metricHopfLax_add`,
  `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.lipschitzWith_metricHopfLax`,
  `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.abs_metricHopfLax_sub_time_le`,
  `PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian.continuousOn_metricHopfLax`.
- `PaperLib.MetricViscosity.powerPropagationSpeed`,
  `PaperLib.MetricViscosity.tendsto_metricHopfLax_powerHamiltonian`,
  `PaperLib.MetricViscosity.abs_metricHopfLax_powerHamiltonian_sub_eikonalInfHopfLax_le`,
  `PaperLib.MetricViscosity.eventually_forall_abs_metricHopfLax_powerHamiltonian_sub_le`
  (and supremal duals).

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser Boston, 1997, doi:10.1007/978-0-8176-4755-1.
- P. Cannarsa and C. Sinestrari, *Semiconcave Functions, Hamilton—Jacobi Equations, and Optimal
  Control*, Birkhäuser Boston, 2004, doi:10.1007/b138356.
- M. G. Crandall, L. C. Evans, and P. L. Lions, *Some properties of viscosity solutions of
  Hamilton-Jacobi equations*, Trans. Amer. Math. Soc. **282** (1984), no. 2, 487–502,
  doi:10.1090/s0002-9947-1984-0732102-x.
- M. G. Crandall and P.-L. Lions, *Viscosity solutions of Hamilton-Jacobi equations*, Trans. Amer.
  Math. Soc. **277** (1983), no. 1, 1–42, doi:10.1090/s0002-9947-1983-0690039-8.
- Y. Giga, N. Hamamuki, and A. Nakayasu, *Eikonal equations in metric spaces*, Trans. Amer. Math.
  Soc. **367** (2014), no. 1, 49–66, doi:10.1090/s0002-9947-2014-05893-5.
- N. Gozlan, C. Roberto, and P.-M. Samson, *Hamilton Jacobi equations on metric spaces and
  transport entropy inequalities*, Rev. Mat. Iberoam. **30** (2014), no. 1, 133–163,
  doi:10.4171/rmi/772.
- C. Villani, *Optimal Transport*, Springer Berlin Heidelberg, 2008, doi:10.1007/978-3-540-71050-9.
-/

public section
namespace PaperLib.MetricViscosity
open TauCeti
open Filter Metric Set
open scoped NNReal Topology

private lemma mul_div_le_mul_of_div_le {t c d r : ℝ} (ht : 0 < t) (h : c * (d / t) ≤ r) :
    c * d ≤ t * r := by
  have : t * (c * (d / t)) = c * d := by field_simp
  linarith [mul_le_mul_of_nonneg_left h ht.le]

private lemma linear_lower_tri {X : Type*} [PseudoMetricSpace X] {u₀ : X → ℝ} {x₀ : X} {A B : ℝ}
    (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y) (x y : X) :
    -A - max B 0 * dist x x₀ - max B 0 * dist x y ≤ u₀ y := by
  linarith [hgrow y, mul_le_mul_of_nonneg_right (le_max_left B 0) (dist_nonneg (x := y) (y := x₀)),
    mul_le_mul_of_nonneg_left (dist_comm x y ▸ dist_triangle y x x₀) (le_max_right B 0)]

private lemma sub_le_mul_dist {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) (x y : X) : u₀ x - u₀ y ≤ (K : ℝ) * dist x y :=
  (le_abs_self _).trans (Real.dist_eq (u₀ x) (u₀ y) ▸ hu₀.dist_le_mul x y)

private lemma linear_lower_of_lip {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) (x₀ y : X) : -(-u₀ x₀) - (K : ℝ) * dist y x₀ ≤ u₀ y := by
  linarith [dist_comm x₀ y ▸ sub_le_mul_dist hu₀ x₀ y]

private lemma sSup_image_neg_eq_neg_sInf {α : Type*} (s : Set α) (f g : α → ℝ)
    (h : ∀ y ∈ s, g y = -f y) : sSup (g '' s) = -sInf (f '' s) := by
  rw [← Real.sSup_neg]; refine congrArg sSup (Set.ext fun r ↦ ?_)
  simp only [Set.mem_neg, mem_image]; exact ⟨fun ⟨y, hy, _⟩ ↦ ⟨y, hy, by linarith [h y hy]⟩,
    fun ⟨y, hy, _⟩ ↦ ⟨y, hy, by linarith [h y hy]⟩⟩

private lemma exists_geodesic_at_dist {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    (x y : X) {r : ℝ} (hr0 : 0 ≤ r) (hry : r < dist x y) :
    ∃ z : X, dist x z = r ∧ dist z y = dist x y - r := by
  have hd : 0 < dist x y := lt_of_le_of_lt hr0 hry
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have hs : r / dist x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr0 hd.le, (div_le_one hd).mpr hry.le⟩
  exact ⟨γ (r / dist x y), by rw [hγ.dist_source_apply hs, div_mul_cancel₀ _ hd.ne'],
    by rw [hγ.dist_apply_target hs]; field_simp⟩

private lemma exists_geodesic_split {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    (x y : X) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ z : X, dist x z = t / (s + t) * dist x y ∧ dist z y = s / (s + t) * dist x y := by
  have hst : 0 < s + t := add_pos hs ht
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have hr : t / (s + t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.le hst.le, (div_le_one hst).mpr (by linarith)⟩
  exact ⟨γ (t / (s + t)), hγ.dist_source_apply hr,
    by rw [hγ.dist_apply_target hr]; congr 1; field_simp; ring⟩

private lemma lipschitzWith_of_sub_le {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {f : X → ℝ}
    (h : ∀ x y : X, f x - f y ≤ (K : ℝ) * dist x y) : LipschitzWith K f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [dist_comm y x ▸ h y x], h x y⟩

/-! ### Coercive monotone convex Hamiltonians on `[0, ∞)` -/

section CoerciveHamiltonian

/-- A *coercive convex Hamiltonian* on $[0, \infty)$ is convex, continuous, and non-decreasing on
$[0, \infty)$, vanishes at $0$, and satisfies $H(p) / p \to \infty$ as $p \to \infty$. -/
structure IsCoerciveConvexHamiltonian (H : ℝ → ℝ) : Prop where
  /-- Convexity on `[0, ∞)`. -/
  convexOn : ConvexOn ℝ (Ici 0) H
  /-- Continuity on `[0, ∞)`. -/
  continuousOn : ContinuousOn H (Ici 0)
  /-- Normalization `H 0 = 0`. -/
  map_zero : H 0 = 0
  /-- Monotonicity on `[0, ∞)`. -/
  monotoneOn : MonotoneOn H (Ici 0)
  /-- Superlinear growth `H p / p → ∞` as `p → ∞`. -/
  tendsto_div_atTop : Tendsto (fun p : ℝ ↦ H p / p) atTop atTop

/-- Every coercive convex Hamiltonian is nonnegative on $[0, \infty)$. -/
theorem IsCoerciveConvexHamiltonian.nonneg {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H)
    {p : ℝ} (hp : 0 ≤ p) : 0 ≤ H p :=
  hH.map_zero ▸ hH.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) hp hp

/-- Superlinear coercivity yields a threshold $R \ge 0$ beyond which $c p < H(p)$. -/
theorem IsCoerciveConvexHamiltonian.exists_ge_mul_lt {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) (c : ℝ) : ∃ R ≥ 0, ∀ p > R, c * p < H p := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hH.tendsto_div_atTop.eventually_ge_atTop (c + 1))
  refine ⟨max R₀ 0, le_max_right _ _, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := lt_of_le_of_lt (le_max_right _ _) hp
  linarith [(le_div_iff₀ hp0).mp (hR₀ p (le_trans (le_max_left _ _) hp.le))]

/-- The normalized power Hamiltonian $H_\alpha(p) = \max(p, 0)^\alpha / \alpha$. -/
noncomputable def powerHamiltonian (α p : ℝ) : ℝ := (max p 0) ^ α / α

theorem powerHamiltonian_def (α p : ℝ) : powerHamiltonian α p = (max p 0) ^ α / α := by rfl

@[simp, grind =] theorem powerHamiltonian_of_nonneg (α : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    powerHamiltonian α p = p ^ α / α := by rw [powerHamiltonian_def, max_eq_left hp]

@[simp, grind =] theorem powerHamiltonian_of_nonpos {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : p ≤ 0) :
    powerHamiltonian α p = 0 := by
  rw [powerHamiltonian_def, max_eq_right hp, Real.zero_rpow hα.ne', zero_div]

/-- For every $\alpha > 1$, `powerHamiltonian α` is a coercive convex Hamiltonian. -/
theorem isCoerciveConvexHamiltonian_powerHamiltonian {α : ℝ} (hα : 1 < α) :
    IsCoerciveConvexHamiltonian (powerHamiltonian α) where
  convexOn := ((by simpa only [div_eq_inv_mul, smul_eq_mul] using
      (convexOn_rpow hα.le).smul (inv_nonneg.mpr (zero_lt_one.trans hα).le) :
      ConvexOn ℝ (Ici 0) fun p : ℝ ↦ p ^ α / α)).congr
      fun _ hp ↦ (powerHamiltonian_of_nonneg α hp).symm
  continuousOn := (((continuous_id.max continuous_const).rpow_const
    fun _ ↦ Or.inr (zero_lt_one.trans hα).le).div_const α).continuousOn
  map_zero := powerHamiltonian_of_nonpos (zero_lt_one.trans hα) le_rfl
  monotoneOn _ ha _ hb hab := by
    rw [powerHamiltonian_of_nonneg α ha, powerHamiltonian_of_nonneg α hb]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow ha hab (zero_lt_one.trans hα).le) (zero_lt_one.trans hα).le
  tendsto_div_atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα)).atTop_div_const (zero_lt_one.trans hα)).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      rw [powerHamiltonian_of_nonneg α hp.le, div_div, mul_comm α p, ← div_div,
        Real.rpow_sub hp, Real.rpow_one]

/-- Non-vacuity witness: coercive convex Hamiltonians exist (`powerHamiltonian 2`). -/
theorem exists_isCoerciveConvexHamiltonian : ∃ H : ℝ → ℝ, IsCoerciveConvexHamiltonian H :=
  ⟨powerHamiltonian 2, isCoerciveConvexHamiltonian_powerHamiltonian one_lt_two⟩

/-- Sharpness witness: the linear Hamiltonian $p \mapsto p$ fails superlinear coercivity. -/
theorem not_isCoerciveConvexHamiltonian_id : ¬ IsCoerciveConvexHamiltonian (fun p : ℝ ↦ p) := by
  intro hH; obtain ⟨R, hR⟩ := eventually_atTop.mp (hH.tendsto_div_atTop.eventually_ge_atTop (2 : ℝ))
  have h1 := hR (max R 1) (le_max_left _ _)
  rw [div_self (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'] at h1; linarith

/-- Sharpness witness: $p \mapsto p^2 - p$ fails monotonicity on $[0, \infty)$. -/
theorem not_isCoerciveConvexHamiltonian_sq_sub :
    ¬ IsCoerciveConvexHamiltonian (fun p : ℝ ↦ p ^ 2 - p) := fun hH ↦ by
  have h := hH.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 / 2 : ℝ) ∈ Ici 0)
    (by norm_num); norm_num at h

end CoerciveHamiltonian

/-! ### Half-line Legendre–Fenchel conjugate -/

section HalfLineLegendre

/-- The half-line Legendre–Fenchel conjugate $L(q) = \sup_{p \ge 0} (p q - H(p))$. -/
noncomputable def halfLineLegendre (H : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup ((fun p : ℝ ↦ p * q - H p) '' Ici 0)

theorem halfLineLegendre_def (H : ℝ → ℝ) (q : ℝ) :
    halfLineLegendre H q = sSup ((fun p : ℝ ↦ p * q - H p) '' Ici 0) := by rfl

private theorem exists_isGreatest_mul_sub {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H)
    (q : ℝ) : ∃ p ≥ 0, IsGreatest ((fun r : ℝ ↦ r * q - H r) '' Ici 0) (p * q - H p) := by
  by_cases hq : q ≤ 0
  · refine ⟨0, le_rfl, ⟨0, le_rfl, rfl⟩, fun _ ⟨r, hr, h⟩ ↦ h ▸ ?_⟩
    rw [zero_mul, hH.map_zero, sub_self]
    linarith [mul_nonpos_of_nonneg_of_nonpos hr hq, hH.nonneg hr]
  · obtain ⟨R₀, hR₀, hlt⟩ := hH.exists_ge_mul_lt q
    set R : ℝ := R₀ + 1; have hR : 0 ≤ R := by linarith
    obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
      ((continuousOn_id.mul continuousOn_const).sub (hH.continuousOn.mono Icc_subset_Ici_self))
    refine ⟨p, hp.1, ⟨p, hp.1, rfl⟩, fun _ ⟨r, hr, h⟩ ↦ h ▸ ?_⟩
    by_cases hrR : r ≤ R; · exact hmax ⟨hr, hrR⟩
    have h0 : 0 * q - H 0 ≤ p * q - H p := hmax ⟨le_rfl, hR⟩
    rw [zero_mul, hH.map_zero, sub_self] at h0; linarith [hlt r (by linarith [not_le.mp hrR])]

/-- Boundedness above of the half-line Legendre–Fenchel supremum set. -/
theorem IsCoerciveConvexHamiltonian.bddAbove_image_mul_sub {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) (q : ℝ) :
    BddAbove ((fun p : ℝ ↦ p * q - H p) '' Ici 0) :=
  let ⟨_, _, hgr⟩ := exists_isGreatest_mul_sub hH q; hgr.bddAbove

/-- Attainment of `halfLineLegendre H q` at some $p \ge 0$ for every $q \in \mathbb{R}$. -/
theorem IsCoerciveConvexHamiltonian.exists_nonneg_halfLineLegendre_eq {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) (q : ℝ) : ∃ p ≥ 0, halfLineLegendre H q = p * q - H p :=
  let ⟨p, hp, hgr⟩ := exists_isGreatest_mul_sub hH q; ⟨p, hp, hgr.csSup_eq⟩

/-- **Fenchel–Young inequality** on $[0, \infty)$: $p q \le H(p) + L(q)$. -/
theorem IsCoerciveConvexHamiltonian.mul_le_add_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    p * q ≤ H p + halfLineLegendre H q := by
  linarith [show p * q - H p ≤ halfLineLegendre H q from
    le_csSup (hH.bddAbove_image_mul_sub q) ⟨p, hp, rfl⟩]

theorem IsCoerciveConvexHamiltonian.halfLineLegendre_le_iff {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) (q c : ℝ) :
    halfLineLegendre H q ≤ c ↔ ∀ p ≥ 0, p * q - H p ≤ c := by
  rw [halfLineLegendre_def, csSup_le_iff (hH.bddAbove_image_mul_sub q) ⟨_, 0, le_rfl, rfl⟩]
  simp only [mem_image, mem_Ici, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Nonnegativity of `halfLineLegendre H` on $\mathbb{R}$. -/
theorem IsCoerciveConvexHamiltonian.halfLineLegendre_nonneg {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) (q : ℝ) : 0 ≤ halfLineLegendre H q := by
  linarith [hH.mul_le_add_halfLineLegendre le_rfl q, hH.map_zero]

/-- Vanishing of `halfLineLegendre H` on $(-\infty, 0]$. -/
theorem IsCoerciveConvexHamiltonian.halfLineLegendre_eq_zero_of_nonpos {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {q : ℝ} (hq : q ≤ 0) : halfLineLegendre H q = 0 :=
  le_antisymm ((hH.halfLineLegendre_le_iff q 0).mpr fun p hp ↦ by
      linarith [mul_nonpos_of_nonneg_of_nonpos hp hq, hH.nonneg hp]) (hH.halfLineLegendre_nonneg q)

/-- Monotonicity of `halfLineLegendre H` on $\mathbb{R}$. -/
theorem IsCoerciveConvexHamiltonian.monotone_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) : Monotone (halfLineLegendre H) := fun q₁ q₂ hq ↦
  (hH.halfLineLegendre_le_iff q₁ _).mpr fun p hp ↦ by
    linarith [mul_le_mul_of_nonneg_left hq hp, hH.mul_le_add_halfLineLegendre hp q₂]

/-- Global convexity of `halfLineLegendre H` on $\mathbb{R}$. -/
theorem IsCoerciveConvexHamiltonian.convexOn_univ_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) : ConvexOn ℝ univ (halfLineLegendre H) :=
  ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ by
    simp only [smul_eq_mul, hH.halfLineLegendre_le_iff]; intro p hp
    have hH1 : (a + b) * H p = H p := by rw [hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hH.mul_le_add_halfLineLegendre hp q₁) ha,
      mul_le_mul_of_nonneg_left (hH.mul_le_add_halfLineLegendre hp q₂) hb]⟩

/-- Convexity of `halfLineLegendre H` on $[0, \infty)$. -/
theorem IsCoerciveConvexHamiltonian.convexOn_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) : ConvexOn ℝ (Ici 0) (halfLineLegendre H) :=
  hH.convexOn_univ_halfLineLegendre.subset (subset_univ _) (convex_Ici 0)

/-- Global continuity of `halfLineLegendre H` on $\mathbb{R}$. -/
theorem IsCoerciveConvexHamiltonian.continuous_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) : Continuous (halfLineLegendre H) :=
  continuousOn_univ.mp (hH.convexOn_univ_halfLineLegendre.continuousOn isOpen_univ)

/-- Continuity of `halfLineLegendre H` on $[0, \infty)$. -/
theorem IsCoerciveConvexHamiltonian.continuousOn_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) : ContinuousOn (halfLineLegendre H) (Ici 0) :=
  hH.continuous_halfLineLegendre.continuousOn

/-- Superlinear coercivity of `halfLineLegendre H`: $L(q) / q \to \infty$ as $q \to \infty$. -/
theorem IsCoerciveConvexHamiltonian.tendsto_halfLineLegendre_div_atTop {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) :
    Tendsto (fun q : ℝ ↦ halfLineLegendre H q / q) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ let p : ℝ := max M 0 + 1
    ⟨max 1 (H p), fun q hq ↦ (le_div_iff₀
      (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hq))).mpr (by
        have hp : 0 ≤ p := by positivity
        have hpM : M + 1 ≤ p := by linarith [le_max_left M 0]
        have hq0 : 1 ≤ q := le_trans (le_max_left _ _) hq
        nlinarith [hH.mul_le_add_halfLineLegendre hp q, le_trans (le_max_right 1 (H p)) hq])⟩

/-- The conjugate of a coercive convex Hamiltonian is again a coercive convex Hamiltonian. -/
theorem IsCoerciveConvexHamiltonian.isCoerciveConvexHamiltonian_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) : IsCoerciveConvexHamiltonian (halfLineLegendre H) :=
  ⟨hH.convexOn_halfLineLegendre, hH.continuousOn_halfLineLegendre,
    hH.halfLineLegendre_eq_zero_of_nonpos le_rfl, hH.monotone_halfLineLegendre.monotoneOn _,
    hH.tendsto_halfLineLegendre_div_atTop⟩

/-- **Fenchel–Moreau biconjugation** on $[0, \infty)$: $L^*(p) = H(p)$ for all $p \ge 0$. -/
theorem IsCoerciveConvexHamiltonian.halfLineLegendre_halfLineLegendre {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {p : ℝ} (hp : 0 ≤ p) :
    halfLineLegendre (halfLineLegendre H) p = H p := by
  have hL := hH.isCoerciveConvexHamiltonian_halfLineLegendre
  refine le_antisymm ((hL.halfLineLegendre_le_iff p _).mpr fun q _ ↦ by
    linarith [hH.mul_le_add_halfLineLegendre hp q]) ?_
  by_contra hlt; push Not at hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
  obtain ⟨q, c, haff, hval⟩ := hH.convexOn.exists_affine_le_of_lt_real hp ha2 isClosed_Ici
    hH.continuousOn.lowerSemicontinuousOn
  by_cases hq : 0 ≤ q
  · linarith [(hH.halfLineLegendre_le_iff q (-c)).mpr fun y hy ↦ by linarith [haff y hy],
      hL.mul_le_add_halfLineLegendre hq p]
  · linarith [haff 0 (le_rfl : (0 : ℝ) ∈ Ici 0), hH.map_zero,
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) hp, hL.halfLineLegendre_nonneg p]

/-- Explicit conjugate of `powerHamiltonian α` for $\alpha > 1$ and $q \ge 0$. -/
theorem halfLineLegendre_powerHamiltonian {α : ℝ} (hα : 1 < α) {q : ℝ} (hq : 0 ≤ q) :
    halfLineLegendre (powerHamiltonian α) q = (α - 1) / α * q ^ (α / (α - 1)) := by
  have hH := isCoerciveConvexHamiltonian_powerHamiltonian hα
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  set β : ℝ := α / (α - 1)
  have hconj : α.HolderConjugate β :=
    Real.holderConjugate_iff.mpr ⟨hα, by dsimp [β]; field_simp; ring⟩
  have hcoef : q ^ β / β = (α - 1) / α * q ^ β := by dsimp [β]; field_simp
  refine le_antisymm ((hH.halfLineLegendre_le_iff q _).mpr fun p hp ↦ by
    rw [powerHamiltonian_of_nonneg α hp, ← hcoef]
    linarith [Real.young_inequality_of_nonneg hp hq hconj]) ?_
  rcases eq_or_lt_of_le hq with rfl | hq0
  · rw [Real.zero_rpow (div_pos hα0 hα1).ne', mul_zero,
      hH.halfLineLegendre_eq_zero_of_nonpos le_rfl]
  · let p : ℝ := q ^ (1 / (α - 1)); have hp : 0 ≤ p := Real.rpow_nonneg hq0.le _
    have hfy := hH.mul_le_add_halfLineLegendre hp q; rw [powerHamiltonian_of_nonneg α hp] at hfy
    have hpq : p * q = q ^ β := by
      dsimp [p, β]; rw [← Real.rpow_add_one hq0.ne']; congr 1; field_simp; ring
    have hpα : p ^ α = q ^ β := by dsimp [p, β]; rw [← Real.rpow_mul hq0.le]; congr 1; ring
    rw [hpq, hpα] at hfy; linarith [show q ^ β - q ^ β / α = (α - 1) / α * q ^ β by field_simp]

@[simp, grind =] theorem halfLineLegendre_powerHamiltonian_of_nonpos {α : ℝ} (hα : 1 < α) {q : ℝ}
    (hq : q ≤ 0) : halfLineLegendre (powerHamiltonian α) q = 0 :=
  (isCoerciveConvexHamiltonian_powerHamiltonian hα).halfLineLegendre_eq_zero_of_nonpos hq

end HalfLineLegendre

/-! ### Metric Hopf–Lax and Eikonal evolutions -/

section HopfLaxDefs
variable {X : Type*} [PseudoMetricSpace X]

/-- Infimal metric Hopf–Lax evolution $\inf_{y \in X} \{ u_0(y) + t \, L(d(x, y)/t) \}$. -/
noncomputable def metricHopfLax (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) (t : ℝ) : ℝ :=
  if 0 < t then sInf (range fun y : X ↦ u₀ y + t * halfLineLegendre H (dist x y / t)) else u₀ x

theorem metricHopfLax_def (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) (t : ℝ) : metricHopfLax H u₀ x t =
    if 0 < t then sInf (range fun y : X ↦ u₀ y + t * halfLineLegendre H (dist x y / t))
    else u₀ x := by rfl

@[simp, grind =] theorem metricHopfLax_of_nonpos (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) {t : ℝ}
    (ht : t ≤ 0) : metricHopfLax H u₀ x t = u₀ x := by
  rw [metricHopfLax_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr ht)

theorem metricHopfLax_of_pos (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    metricHopfLax H u₀ x t =
      sInf (range fun y : X ↦ u₀ y + t * halfLineLegendre H (dist x y / t)) := by
  rw [metricHopfLax_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

/-- Supremal metric Hopf–Lax evolution $\sup_{y \in X} \{ u_0(y) - t \, L(d(x, y)/t) \}$. -/
noncomputable def metricSupHopfLax (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) (t : ℝ) : ℝ :=
  if 0 < t then sSup (range fun y : X ↦ u₀ y - t * halfLineLegendre H (dist x y / t)) else u₀ x

theorem metricSupHopfLax_def (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) (t : ℝ) : metricSupHopfLax H u₀ x t =
    if 0 < t then sSup (range fun y : X ↦ u₀ y - t * halfLineLegendre H (dist x y / t))
    else u₀ x := by rfl

@[simp, grind =] theorem metricSupHopfLax_of_nonpos (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) {t : ℝ}
    (ht : t ≤ 0) : metricSupHopfLax H u₀ x t = u₀ x := by
  rw [metricSupHopfLax_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr ht)

theorem metricSupHopfLax_of_pos (H : ℝ → ℝ) (u₀ : X → ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    metricSupHopfLax H u₀ x t =
      sSup (range fun y : X ↦ u₀ y - t * halfLineLegendre H (dist x y / t)) := by
  rw [metricSupHopfLax_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

@[simp, grind =] theorem metricSupHopfLax_eq_neg_metricHopfLax_neg (H : ℝ → ℝ) (u₀ : X → ℝ)
    (x : X) (t : ℝ) : metricSupHopfLax H u₀ x t = -metricHopfLax H (fun y ↦ -u₀ y) x t := by
  by_cases ht : 0 < t
  · rw [metricSupHopfLax_of_pos H u₀ x ht, metricHopfLax_of_pos H _ x ht, ← image_univ,
      ← image_univ]
    exact sSup_image_neg_eq_neg_sInf univ _ _ fun _ _ ↦ by ring
  · rw [metricSupHopfLax_of_nonpos H u₀ x (le_of_not_gt ht),
      metricHopfLax_of_nonpos H _ x (le_of_not_gt ht), neg_neg]

/-- Infimal Eikonal Hopf–Lax evolution $\inf_{y \in \overline{B}_t(x)} u_0(y)$ for $t > 0$. -/
noncomputable def eikonalInfHopfLax (u₀ : X → ℝ) (x : X) (t : ℝ) : ℝ :=
  if 0 < t then sInf (u₀ '' closedBall x t) else u₀ x

theorem eikonalInfHopfLax_def (u₀ : X → ℝ) (x : X) (t : ℝ) :
    eikonalInfHopfLax u₀ x t = if 0 < t then sInf (u₀ '' closedBall x t) else u₀ x := by rfl

@[simp, grind =] theorem eikonalInfHopfLax_of_nonpos (u₀ : X → ℝ) (x : X) {t : ℝ} (ht : t ≤ 0) :
    eikonalInfHopfLax u₀ x t = u₀ x := by
  rw [eikonalInfHopfLax_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr ht)

theorem eikonalInfHopfLax_of_pos (u₀ : X → ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    eikonalInfHopfLax u₀ x t = sInf (u₀ '' closedBall x t) := by
  rw [eikonalInfHopfLax_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

/-- Supremal Eikonal Hopf–Lax evolution $\sup_{y \in \overline{B}_t(x)} u_0(y)$ for $t > 0$. -/
noncomputable def eikonalSupHopfLax (u₀ : X → ℝ) (x : X) (t : ℝ) : ℝ :=
  if 0 < t then sSup (u₀ '' closedBall x t) else u₀ x

theorem eikonalSupHopfLax_def (u₀ : X → ℝ) (x : X) (t : ℝ) :
    eikonalSupHopfLax u₀ x t = if 0 < t then sSup (u₀ '' closedBall x t) else u₀ x := by rfl

@[simp, grind =] theorem eikonalSupHopfLax_of_nonpos (u₀ : X → ℝ) (x : X) {t : ℝ} (ht : t ≤ 0) :
    eikonalSupHopfLax u₀ x t = u₀ x := by
  rw [eikonalSupHopfLax_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr ht)

theorem eikonalSupHopfLax_of_pos (u₀ : X → ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    eikonalSupHopfLax u₀ x t = sSup (u₀ '' closedBall x t) := by
  rw [eikonalSupHopfLax_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

@[simp, grind =] theorem eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg (u₀ : X → ℝ) (x : X)
    (t : ℝ) : eikonalSupHopfLax u₀ x t = -eikonalInfHopfLax (fun y ↦ -u₀ y) x t := by
  by_cases ht : 0 < t
  · rw [eikonalSupHopfLax_of_pos u₀ x ht, eikonalInfHopfLax_of_pos _ x ht]
    exact sSup_image_neg_eq_neg_sInf (closedBall x t) _ _ fun _ _ ↦ by ring
  · rw [eikonalSupHopfLax_of_nonpos u₀ x (le_of_not_gt ht),
      eikonalInfHopfLax_of_nonpos _ x (le_of_not_gt ht), neg_neg]

/-- Nontrivial witness: on $\mathbb{R}$, `eikonalInfHopfLax id x t = x - t` for $t \ge 0$. -/
theorem eikonalInfHopfLax_id_real (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    eikonalInfHopfLax (fun y : ℝ ↦ y) x t = x - t := by
  rcases eq_or_lt_of_le ht with rfl | ht0; · simp
  rw [eikonalInfHopfLax_of_pos _ x ht0]
  have hlb : ∀ r ∈ (fun y : ℝ ↦ y) '' closedBall x t, x - t ≤ r := by
    rintro _ ⟨y, hy, rfl⟩; rw [mem_closedBall, Real.dist_eq, abs_le] at hy; linarith
  refine le_antisymm (csInf_le ⟨x - t, hlb⟩ ⟨x - t, ?_, rfl⟩)
    (le_csInf ⟨x, x, mem_closedBall_self ht0.le, rfl⟩ hlb)
  rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]

end HopfLaxDefs

/-! ### Boundedness, initial comparison, and finite speed of propagation -/

section BoundsAndPropagation
variable {X : Type*} [PseudoMetricSpace X]

private lemma linear_lower_hopfLax_term {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H)
    {u₀ : X → ℝ} {x₀ : X} {A B : ℝ} (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y)
    (x y : X) {t : ℝ} (ht : 0 < t) :
    -A - max B 0 * dist x x₀ - t * H (max B 0) ≤ u₀ y + t * halfLineLegendre H (dist x y / t) := by
  linarith [mul_div_le_mul_of_div_le ht
    (hH.mul_le_add_halfLineLegendre (le_max_right B 0) (dist x y / t)), linear_lower_tri hgrow x y]

/-- Boundedness below of the Hopf–Lax infimum set under linear lower growth of $u_0$. -/
theorem IsCoerciveConvexHamiltonian.bddBelow_range_hopfLax_of_linear_lower {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {u₀ : X → ℝ} {x₀ : X} {A B : ℝ}
    (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y) (x : X) {t : ℝ} (ht : 0 < t) :
    BddBelow (range fun y : X ↦ u₀ y + t * halfLineLegendre H (dist x y / t)) :=
  ⟨-A - max B 0 * dist x x₀ - t * H (max B 0),
    fun _ ⟨y, hy⟩ ↦ hy ▸ linear_lower_hopfLax_term hH hgrow x y ht⟩

/-- Boundedness below of the Hopf–Lax infimum set for $K$-Lipschitz initial data. -/
theorem IsCoerciveConvexHamiltonian.bddBelow_range_hopfLax_of_lipschitzWith {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {t : ℝ} (ht : 0 < t) :
    BddBelow (range fun y : X ↦ u₀ y + t * halfLineLegendre H (dist x y / t)) :=
  hH.bddBelow_range_hopfLax_of_linear_lower (linear_lower_of_lip hu₀ x) x ht

/-- Boundedness above of the supremal Hopf–Lax supremum set for $K$-Lipschitz initial data. -/
theorem IsCoerciveConvexHamiltonian.bddAbove_range_supHopfLax_of_lipschitzWith {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {t : ℝ} (ht : 0 < t) :
    BddAbove (range fun y : X ↦ u₀ y - t * halfLineLegendre H (dist x y / t)) :=
  let ⟨m, hm⟩ := hH.bddBelow_range_hopfLax_of_lipschitzWith hu₀.neg x ht
  ⟨-m, fun _ ⟨y, hy⟩ ↦ hy ▸ by have h := hm ⟨y, rfl⟩; dsimp only [Pi.neg_apply] at h; linarith⟩

/-- Boundedness below of `u₀ '' closedBall x t` under linear lower growth of $u_0$. -/
theorem bddBelow_image_closedBall_of_linear_lower {u₀ : X → ℝ} {x₀ : X} {A B : ℝ}
    (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y) (x : X) (t : ℝ) :
    BddBelow (u₀ '' closedBall x t) :=
  ⟨-A - max B 0 * (t + dist x x₀), fun _ ⟨y, hy, h⟩ ↦ h ▸ by
    rw [mem_closedBall, dist_comm] at hy
    linarith [linear_lower_tri hgrow x y, mul_le_mul_of_nonneg_left hy (le_max_right B 0)]⟩

private lemma metricHopfLax_le_add {H : ℝ → ℝ} {u₀ : X → ℝ} {x : X} {t : ℝ} (ht : 0 < t)
    (hbdd : BddBelow (range fun y : X ↦ u₀ y + t * halfLineLegendre H (dist x y / t))) (y : X) :
    metricHopfLax H u₀ x t ≤ u₀ y + t * halfLineLegendre H (dist x y / t) := by
  rw [metricHopfLax_of_pos H u₀ x ht]; exact csInf_le hbdd ⟨y, rfl⟩

private lemma eikonalInfHopfLax_le_of_mem {u₀ : X → ℝ} {x y : X} {t : ℝ} (ht : 0 < t)
    (hbdd : BddBelow (u₀ '' closedBall x t)) (hy : y ∈ closedBall x t) :
    eikonalInfHopfLax u₀ x t ≤ u₀ y := by
  rw [eikonalInfHopfLax_of_pos u₀ x ht]; exact csInf_le hbdd ⟨y, hy, rfl⟩

/-- The infimal Hopf–Lax evolution is bounded above by the initial datum $u_0(x)$. -/
theorem IsCoerciveConvexHamiltonian.metricHopfLax_le_initial {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {u₀ : X → ℝ} (x : X) (t : ℝ)
    (hbdd : 0 < t → BddBelow (range fun y : X ↦ u₀ y + t * halfLineLegendre H (dist x y / t))) :
    metricHopfLax H u₀ x t ≤ u₀ x := by
  by_cases ht : 0 < t
  · simpa only [dist_self, zero_div, hH.halfLineLegendre_eq_zero_of_nonpos le_rfl, mul_zero,
      add_zero] using metricHopfLax_le_add ht (hbdd ht) x
  · rw [metricHopfLax_of_nonpos H u₀ x (le_of_not_gt ht)]

private lemma linear_lower_metricHopfLax {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H)
    {u₀ : X → ℝ} {x₀ : X} {A B : ℝ} (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    -A - max B 0 * dist x x₀ - t * H (max B 0) ≤ metricHopfLax H u₀ x t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simpa only [metricHopfLax_of_nonpos H u₀ x le_rfl, zero_mul, sub_zero, dist_self, mul_zero]
      using linear_lower_tri hgrow x x
  · rw [metricHopfLax_of_pos H u₀ x ht0]
    exact le_csInf ⟨_, x, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ linear_lower_hopfLax_term hH hgrow x y ht0

private lemma hopfLax_outside_ball_ge {H : ℝ → ℝ} {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    {V : ℝ} (hVL : ∀ v > V, (K : ℝ) * v ≤ halfLineLegendre H v) {x y : X} {t : ℝ} (ht : 0 < t)
    (hmem : y ∉ closedBall x (V * t)) :
    u₀ x ≤ u₀ y + t * halfLineLegendre H (dist x y / t) := by
  have hgt : V * t < dist x y := not_le.mp (dist_comm y x ▸ mem_closedBall.not.mp hmem)
  linarith [mul_div_le_mul_of_div_le ht (hVL _ ((lt_div_iff₀ ht).mpr hgt)), sub_le_mul_dist hu₀ x y]

/-- **Finite speed of propagation** for an explicit speed $V \ge 0$ with $K v \le L(v)$. -/
theorem IsCoerciveConvexHamiltonian.metricHopfLax_eq_sInf_closedBall {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    {V : ℝ} (hV : 0 ≤ V) (hVL : ∀ v > V, (K : ℝ) * v ≤ halfLineLegendre H v)
    (x : X) {t : ℝ} (ht : 0 < t) :
    metricHopfLax H u₀ x t = sInf ((fun y : X ↦
      u₀ y + t * halfLineLegendre H (dist x y / t)) '' closedBall x (V * t)) := by
  let f : X → ℝ := fun y ↦ u₀ y + t * halfLineLegendre H (dist x y / t)
  have hbdd := hH.bddBelow_range_hopfLax_of_lipschitzWith hu₀ x ht
  have hx : x ∈ closedBall x (V * t) := mem_closedBall_self (mul_nonneg hV ht.le)
  rw [metricHopfLax_of_pos H u₀ x ht]
  refine le_antisymm (csInf_le_csInf hbdd ⟨f x, x, hx, rfl⟩ (image_subset_range _ _))
    (le_csInf ⟨_, x, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ ?_)
  by_cases hmem : y ∈ closedBall x (V * t)
  · exact csInf_le (hbdd.mono (image_subset_range _ _)) ⟨y, hmem, rfl⟩
  · refine (csInf_le (hbdd.mono (image_subset_range _ _)) ⟨x, hx, rfl⟩).trans ?_
    simpa only [f, dist_self, zero_div, hH.halfLineLegendre_eq_zero_of_nonpos le_rfl, mul_zero,
      add_zero] using hopfLax_outside_ball_ge hu₀ hVL ht hmem

/-- **Finite speed of propagation** for `metricHopfLax` ($V \ge 0$ depends only on $H$ and $K$). -/
theorem IsCoerciveConvexHamiltonian.exists_propagationSpeed {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) (K : ℝ≥0) :
    ∃ V ≥ 0, ∀ {Y : Type*} [PseudoMetricSpace Y] {u₀ : Y → ℝ}, LipschitzWith K u₀ →
      ∀ x : Y, ∀ t : ℝ, 0 < t → metricHopfLax H u₀ x t =
        sInf ((fun y : Y ↦ u₀ y + t * halfLineLegendre H (dist x y / t)) '' closedBall x (V * t)) :=
  let ⟨V, hV, hVL⟩ := hH.isCoerciveConvexHamiltonian_halfLineLegendre.exists_ge_mul_lt (K : ℝ)
  ⟨V, hV, fun hu₀ x _ ht ↦
    hH.metricHopfLax_eq_sInf_closedBall hu₀ hV (fun v hv ↦ (hVL v hv).le) x ht⟩

/-- **Finite speed of propagation** for `metricSupHopfLax` ($V \ge 0$ depends only on $H, K$). -/
theorem IsCoerciveConvexHamiltonian.exists_propagationSpeed_metricSupHopfLax {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) (K : ℝ≥0) :
    ∃ V ≥ 0, ∀ {Y : Type*} [PseudoMetricSpace Y] {u₀ : Y → ℝ}, LipschitzWith K u₀ →
      ∀ x : Y, ∀ t : ℝ, 0 < t → metricSupHopfLax H u₀ x t =
        sSup ((fun y : Y ↦ u₀ y - t * halfLineLegendre H (dist x y / t)) '' closedBall x (V * t)) :=
  let ⟨V, hV, hprop⟩ := hH.exists_propagationSpeed K
  ⟨V, hV, fun {Y} _ {u₀} hu₀ x t ht ↦ by
    have hneg : LipschitzWith K (fun y : Y ↦ -u₀ y) := hu₀.neg
    rw [metricSupHopfLax_eq_neg_metricHopfLax_neg, hprop hneg x t ht]
    exact (sSup_image_neg_eq_neg_sInf (closedBall x (V * t)) _ _ fun _ _ ↦ by ring).symm⟩

/-- Attainment of `metricHopfLax` on a proper space for LSC data with linear lower growth. -/
theorem IsCoerciveConvexHamiltonian.exists_metricHopfLax_eq_of_lowerSemicontinuous
    [ProperSpace X] {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {u₀ : X → ℝ}
    (hlsc : LowerSemicontinuous u₀) {x₀ : X} {A B : ℝ}
    (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y) (x : X) {t : ℝ} (ht : 0 < t) :
    ∃ y : X, metricHopfLax H u₀ x t = u₀ y + t * halfLineLegendre H (dist x y / t) := by
  set B' : ℝ := max B 0
  obtain ⟨V, _, hVL⟩ := hH.isCoerciveConvexHamiltonian_halfLineLegendre.exists_ge_mul_lt (B' + 1)
  set R : ℝ := max (V * t) (max (u₀ x + A + B' * dist x x₀) 0)
  have hR : 0 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  let f : X → ℝ := fun y ↦ u₀ y + t * halfLineLegendre H (dist x y / t)
  have hg : Continuous fun y : X ↦ t * halfLineLegendre H (dist x y / t) :=
    continuous_const.mul (hH.continuous_halfLineLegendre.comp
      ((continuous_const.dist continuous_id).div_const t))
  have hf : LowerSemicontinuousOn f (closedBall x R) :=
    (hlsc.add hg.lowerSemicontinuous).lowerSemicontinuousOn _
  obtain ⟨y₀, _, hmin⟩ := hf.exists_isMinOn ⟨x, mem_closedBall_self hR⟩ (isCompact_closedBall x R)
  refine ⟨y₀, le_antisymm
    (metricHopfLax_le_add ht (hH.bddBelow_range_hopfLax_of_linear_lower hgrow x ht) y₀) ?_⟩
  rw [metricHopfLax_of_pos H u₀ x ht]; refine le_csInf ⟨_, x, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ ?_
  by_cases hmem : y ∈ closedBall x R; · exact hmin hmem
  have hd : R < dist x y := not_le.mp (dist_comm y x ▸ mem_closedBall.not.mp hmem)
  refine (hmin (mem_closedBall_self hR)).trans ?_
  simp only [f, dist_self, zero_div, hH.halfLineLegendre_eq_zero_of_nonpos le_rfl, mul_zero,
    add_zero]
  linarith [mul_div_le_mul_of_div_le ht (hVL _ ((lt_div_iff₀ ht).mpr
    (lt_of_le_of_lt (le_max_left _ _) hd))).le, linear_lower_tri hgrow x y,
    (le_max_left (u₀ x + A + B' * dist x x₀) 0).trans (le_max_right (V * t) _)]

/-- Attainment of `metricHopfLax` inside `closedBall x (V * t)` on a proper space. -/
theorem IsCoerciveConvexHamiltonian.exists_mem_closedBall_metricHopfLax_eq [ProperSpace X]
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {V : ℝ} (hV : 0 ≤ V)
    (hVL : ∀ v > V, (K : ℝ) * v ≤ halfLineLegendre H v) (x : X) {t : ℝ} (ht : 0 < t) :
    ∃ y ∈ closedBall x (V * t),
      metricHopfLax H u₀ x t = u₀ y + t * halfLineLegendre H (dist x y / t) := by
  obtain ⟨y, hy⟩ := hH.exists_metricHopfLax_eq_of_lowerSemicontinuous
    hu₀.continuous.lowerSemicontinuous (linear_lower_of_lip hu₀ x) x ht
  by_cases hmem : y ∈ closedBall x (V * t); · exact ⟨y, hmem, hy⟩
  refine ⟨x, mem_closedBall_self (mul_nonneg hV ht.le), ?_⟩
  simp only [dist_self, zero_div, hH.halfLineLegendre_eq_zero_of_nonpos le_rfl, mul_zero, add_zero]
  exact le_antisymm (hH.metricHopfLax_le_initial x t
    (hH.bddBelow_range_hopfLax_of_lipschitzWith hu₀ x))
    (hy ▸ hopfLax_outside_ball_ge hu₀ hVL ht hmem)

end BoundsAndPropagation

/-! ### Geodesic separation, semigroup dynamic programming, and regularity -/

section SemigroupAndRegularity
variable {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]

/-- **Geodesic separation**: $\exists w$ with $d(x, w) \le d(y, z)$ and $d(w, z) \le d(x, y)$. -/
theorem IsGeodesicSpace.exists_dist_le_and_dist_le (x y z : X) :
    ∃ w : X, dist x w ≤ dist y z ∧ dist w z ≤ dist x y := by
  by_cases h : dist x z ≤ dist y z
  · exact ⟨z, h, by simpa only [dist_self] using dist_nonneg⟩
  · obtain ⟨w, hxw, hwz⟩ := exists_geodesic_at_dist x z dist_nonneg (not_le.mp h)
    exact ⟨w, hxw.le, by linarith [dist_triangle x y z]⟩

/-- **Dynamic programming semigroup identity** for `metricHopfLax` in a geodesic space. -/
theorem IsCoerciveConvexHamiltonian.metricHopfLax_add {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {u₀ : X → ℝ} {x₀ : X} {A B : ℝ}
    (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y) (x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    metricHopfLax H u₀ x (s + t) = metricHopfLax H (fun z ↦ metricHopfLax H u₀ z s) x t := by
  rcases eq_or_lt_of_le hs with rfl | hs0; · simp
  rcases eq_or_lt_of_le ht with rfl | ht0; · simp
  have hst : 0 < s + t := add_pos hs0 ht0
  have hgrow_s : ∀ z : X, -(A + s * H (max B 0)) - max B 0 * dist z x₀ ≤
      metricHopfLax H u₀ z s := fun z ↦ by linarith [linear_lower_metricHopfLax hH hgrow z hs0.le]
  refine le_antisymm ?_ ?_
  · rw [metricHopfLax_of_pos H _ x ht0]; refine le_csInf ⟨_, x, rfl⟩ fun _ ⟨z, hz⟩ ↦ hz ▸ ?_
    rw [← sub_le_iff_le_add, metricHopfLax_of_pos H u₀ z hs0]
    refine le_csInf ⟨_, z, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ ?_
    have htri : dist x y / (s + t) ≤ (s / (s + t)) * (dist z y / s) +
        (t / (s + t)) * (dist x z / t) :=
      (show (s / (s + t)) * (dist z y / s) + (t / (s + t)) * (dist x z / t) =
          (dist x z + dist z y) / (s + t) by field_simp; ring).symm ▸
        div_le_div_of_nonneg_right (dist_triangle x z y) hst.le
    have hL := hH.convexOn_univ_halfLineLegendre.2 (mem_univ (dist z y / s))
      (mem_univ (dist x z / t)) (div_nonneg hs0.le hst.le) (div_nonneg ht0.le hst.le)
      (by field_simp)
    simp only [smul_eq_mul] at hL
    linarith [mul_le_mul_of_nonneg_left ((hH.monotone_halfLineLegendre htri).trans hL) hst.le,
      show (s + t) * (s / (s + t) * halfLineLegendre H (dist z y / s) +
          t / (s + t) * halfLineLegendre H (dist x z / t)) =
        s * halfLineLegendre H (dist z y / s) + t * halfLineLegendre H (dist x z / t) by field_simp,
      metricHopfLax_le_add hst (hH.bddBelow_range_hopfLax_of_linear_lower hgrow x hst) y]
  · rw [metricHopfLax_of_pos H u₀ x hst]; refine le_csInf ⟨_, x, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ ?_
    obtain ⟨z, hxz, hzy⟩ := exists_geodesic_split x y hs0 ht0
    have h1 := metricHopfLax_le_add ht0 (hH.bddBelow_range_hopfLax_of_linear_lower hgrow_s x ht0) z
    have h2 := metricHopfLax_le_add hs0 (hH.bddBelow_range_hopfLax_of_linear_lower hgrow z hs0) y
    rw [show dist x z / t = dist x y / (s + t) by rw [hxz]; field_simp] at h1
    rw [show dist z y / s = dist x y / (s + t) by rw [hzy]; field_simp] at h2; linarith

/-- Dynamic programming semigroup identity for `metricSupHopfLax` with $K$-Lipschitz data. -/
theorem IsCoerciveConvexHamiltonian.metricSupHopfLax_add_of_lipschitzWith {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    metricSupHopfLax H u₀ x (s + t) =
      metricSupHopfLax H (fun z ↦ metricSupHopfLax H u₀ z s) x t := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  simp only [metricSupHopfLax_eq_neg_metricHopfLax_neg, neg_neg]
  exact congrArg Neg.neg (hH.metricHopfLax_add (linear_lower_of_lip hneg x) x hs ht)

/-- **Spatial Lipschitz preservation** for `metricHopfLax` in a geodesic space. -/
theorem IsCoerciveConvexHamiltonian.lipschitzWith_metricHopfLax {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (t : ℝ) : LipschitzWith K (fun x : X ↦ metricHopfLax H u₀ x t) := by
  by_cases ht : 0 < t
  · refine lipschitzWith_of_sub_le fun a b ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', metricHopfLax_of_pos H u₀ b ht]
    refine le_csInf ⟨_, b, rfl⟩ fun _ ⟨z, hz⟩ ↦ hz ▸ ?_
    obtain ⟨w, haw, hwz⟩ := IsGeodesicSpace.exists_dist_le_and_dist_le a b z
    linarith [metricHopfLax_le_add ht (hH.bddBelow_range_hopfLax_of_lipschitzWith hu₀ a ht) w,
      mul_le_mul_of_nonneg_left
        (hH.monotone_halfLineLegendre (div_le_div_of_nonneg_right haw ht.le)) ht.le,
      sub_le_mul_dist hu₀ w z, mul_le_mul_of_nonneg_left hwz K.coe_nonneg]
  · simpa only [metricHopfLax_of_nonpos H u₀ _ (le_of_not_gt ht)] using hu₀

/-- Spatial Lipschitz preservation for `metricSupHopfLax` in a geodesic space. -/
theorem IsCoerciveConvexHamiltonian.lipschitzWith_metricSupHopfLax {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (t : ℝ) : LipschitzWith K (fun x : X ↦ metricSupHopfLax H u₀ x t) := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  exact (funext fun x ↦ metricSupHopfLax_eq_neg_metricHopfLax_neg H u₀ x t) ▸
    (hH.lipschitzWith_metricHopfLax hneg t).neg

/-- **Temporal $H(K)$-Lipschitz regularity** of `metricHopfLax` in a geodesic space. -/
theorem IsCoerciveConvexHamiltonian.abs_metricHopfLax_sub_time_le {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |metricHopfLax H u₀ x t - metricHopfLax H u₀ x s| ≤ H K * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm t s]; exact this hs ht (le_of_not_ge hst)
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  have hlip := hH.lipschitzWith_metricHopfLax hu₀ s
  have hsem : metricHopfLax H u₀ x t =
      metricHopfLax H (fun z ↦ metricHopfLax H u₀ z s) x (t - s) := by
    simpa only [add_sub_cancel] using hH.metricHopfLax_add (linear_lower_of_lip hu₀ x) x hs hd
  have hge := linear_lower_metricHopfLax hH (linear_lower_of_lip hlip x) x hd
  rw [dist_self, mul_zero, sub_zero, neg_neg, max_eq_left K.coe_nonneg] at hge
  have hle := hH.metricHopfLax_le_initial x (t - s)
    (hH.bddBelow_range_hopfLax_of_lipschitzWith hlip x)
  rw [hsem, abs_of_nonneg hd, abs_le]
  exact ⟨by linarith, by linarith [mul_nonneg (hH.nonneg K.coe_nonneg) hd]⟩

/-- Joint continuity of `(x, t) ↦ metricHopfLax H u₀ x t` on $X \times [0, \infty)$. -/
theorem IsCoerciveConvexHamiltonian.continuousOn_metricHopfLax {H : ℝ → ℝ}
    (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) :
    ContinuousOn (fun p : X × ℝ ↦ metricHopfLax H u₀ p.1 p.2) (univ ×ˢ Ici 0) := by
  have hHK : 0 ≤ H K := hH.nonneg K.coe_nonneg
  refine (LipschitzOnWith.of_dist_le_mul (K := K + Real.toNNReal (H K)) fun p hp q hq ↦
    ?_).continuousOn
  have hsp := (hH.lipschitzWith_metricHopfLax hu₀ p.2).dist_le_mul p.1 q.1
  have htm : dist (metricHopfLax H u₀ q.1 p.2) (metricHopfLax H u₀ q.1 q.2) ≤
      H K * dist p.2 q.2 := by
    rw [Real.dist_eq, Real.dist_eq]; exact hH.abs_metricHopfLax_sub_time_le hu₀ q.1 hp.2 hq.2
  rw [NNReal.coe_add, Real.coe_toNNReal _ hHK, Prod.dist_eq, add_mul]
  linarith [dist_triangle (metricHopfLax H u₀ p.1 p.2) (metricHopfLax H u₀ q.1 p.2)
    (metricHopfLax H u₀ q.1 q.2), mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1)
      (dist p.2 q.2)) K.coe_nonneg,
    mul_le_mul_of_nonneg_left (le_max_right (dist p.1 q.1) (dist p.2 q.2)) hHK]

/-- **Dynamic programming semigroup identity** for `eikonalInfHopfLax` in a geodesic space. -/
theorem eikonalInfHopfLax_add {u₀ : X → ℝ} {x₀ : X} {A B : ℝ}
    (hgrow : ∀ y : X, -A - B * dist y x₀ ≤ u₀ y) (x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    eikonalInfHopfLax u₀ x (s + t) = eikonalInfHopfLax (fun z ↦ eikonalInfHopfLax u₀ z s) x t := by
  rcases eq_or_lt_of_le hs with rfl | hs0; · simp
  rcases eq_or_lt_of_le ht with rfl | ht0; · simp
  have hst : 0 < s + t := add_pos hs0 ht0
  have hgrow_s : ∀ z : X, -(A + max B 0 * s) - max B 0 * dist z x₀ ≤
      eikonalInfHopfLax u₀ z s := fun z ↦ by
    rw [eikonalInfHopfLax_of_pos u₀ z hs0]
    refine le_csInf ⟨u₀ z, z, mem_closedBall_self hs0.le, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ ?_
    rw [mem_closedBall, dist_comm] at hy
    linarith [linear_lower_tri hgrow z y, mul_le_mul_of_nonneg_left hy (le_max_right B 0)]
  refine le_antisymm ?_ ?_
  · rw [eikonalInfHopfLax_of_pos _ x ht0]
    refine le_csInf ⟨_, x, mem_closedBall_self ht0.le, rfl⟩ fun _ ⟨z, hz, h⟩ ↦ h ▸ ?_
    dsimp only; rw [eikonalInfHopfLax_of_pos u₀ z hs0]
    refine le_csInf ⟨_, z, mem_closedBall_self hs0.le, rfl⟩ fun _ ⟨y, hy, h'⟩ ↦ h' ▸ ?_
    exact eikonalInfHopfLax_le_of_mem hst
      (bddBelow_image_closedBall_of_linear_lower hgrow x (s + t)) (mem_closedBall.mpr (by
        linarith [dist_triangle y z x, mem_closedBall.mp hz, mem_closedBall.mp hy]))
  · rw [eikonalInfHopfLax_of_pos u₀ x hst]
    refine le_csInf ⟨_, x, mem_closedBall_self hst.le, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ ?_
    rw [mem_closedBall, dist_comm] at hy
    obtain ⟨z, hxz, hzy⟩ := exists_geodesic_split x y hs0 ht0
    refine (eikonalInfHopfLax_le_of_mem ht0 (bddBelow_image_closedBall_of_linear_lower hgrow_s x t)
      ?_).trans (eikonalInfHopfLax_le_of_mem hs0
        (bddBelow_image_closedBall_of_linear_lower hgrow z s) ?_)
    · rw [mem_closedBall, dist_comm, hxz]
      exact (mul_le_mul_of_nonneg_left hy (div_nonneg ht0.le hst.le)).trans_eq
        (div_mul_cancel₀ t hst.ne')
    · rw [mem_closedBall, dist_comm, hzy]
      exact (mul_le_mul_of_nonneg_left hy (div_nonneg hs0.le hst.le)).trans_eq
        (div_mul_cancel₀ s hst.ne')

/-- Dynamic programming semigroup identity for `eikonalSupHopfLax` with $K$-Lipschitz data. -/
theorem eikonalSupHopfLax_add_of_lipschitzWith {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    eikonalSupHopfLax u₀ x (s + t) =
      eikonalSupHopfLax (fun z ↦ eikonalSupHopfLax u₀ z s) x t := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  simp only [eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg, neg_neg]
  exact congrArg Neg.neg (eikonalInfHopfLax_add (linear_lower_of_lip hneg x) x hs ht)

/-- Spatial Lipschitz preservation for `eikonalInfHopfLax` in a geodesic space. -/
theorem lipschitzWith_eikonalInfHopfLax {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (t : ℝ) : LipschitzWith K (fun x : X ↦ eikonalInfHopfLax u₀ x t) := by
  by_cases ht : 0 < t
  · refine lipschitzWith_of_sub_le fun a b ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', eikonalInfHopfLax_of_pos u₀ b ht]
    refine le_csInf ⟨_, b, mem_closedBall_self ht.le, rfl⟩ fun _ ⟨z, hz, h⟩ ↦ h ▸ ?_
    obtain ⟨w, haw, hwz⟩ := IsGeodesicSpace.exists_dist_le_and_dist_le a b z
    have hw : w ∈ closedBall a t := mem_closedBall.mpr
      ((dist_comm w a ▸ haw).trans (dist_comm b z ▸ mem_closedBall.mp hz))
    linarith [eikonalInfHopfLax_le_of_mem ht
      (bddBelow_image_closedBall_of_linear_lower (linear_lower_of_lip hu₀ a) a t) hw,
      sub_le_mul_dist hu₀ w z, mul_le_mul_of_nonneg_left hwz K.coe_nonneg]
  · simpa only [eikonalInfHopfLax_of_nonpos u₀ _ (le_of_not_gt ht)] using hu₀

/-- Spatial Lipschitz preservation for `eikonalSupHopfLax` in a geodesic space. -/
theorem lipschitzWith_eikonalSupHopfLax {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (t : ℝ) : LipschitzWith K (fun x : X ↦ eikonalSupHopfLax u₀ x t) := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  exact (funext fun x ↦ eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg u₀ x t) ▸
    (lipschitzWith_eikonalInfHopfLax hneg t).neg

/-- Temporal $K$-Lipschitz estimate for `eikonalInfHopfLax` in a geodesic space. -/
theorem abs_eikonalInfHopfLax_sub_time_le {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |eikonalInfHopfLax u₀ x t - eikonalInfHopfLax u₀ x s| ≤ (K : ℝ) * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm t s]; exact this hs ht (le_of_not_ge hst)
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsem : eikonalInfHopfLax u₀ x t =
      eikonalInfHopfLax (fun z ↦ eikonalInfHopfLax u₀ z s) x (t - s) := by
    simpa only [add_sub_cancel] using eikonalInfHopfLax_add (linear_lower_of_lip hu₀ x) x hs hd
  have hlip := lipschitzWith_eikonalInfHopfLax hu₀ s
  rw [hsem, abs_of_nonneg hd]; rcases eq_or_lt_of_le hd with hd0 | hd0
  · rw [eikonalInfHopfLax_of_nonpos _ x hd0.ge, ← hd0, mul_zero, sub_self, abs_zero]
  · have hge : eikonalInfHopfLax u₀ x s - (K : ℝ) * (t - s) ≤
        eikonalInfHopfLax (fun z ↦ eikonalInfHopfLax u₀ z s) x (t - s) := by
      rw [eikonalInfHopfLax_of_pos _ x hd0]
      refine le_csInf ⟨_, x, mem_closedBall_self hd0.le, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ ?_
      linarith [sub_le_mul_dist hlip x y,
        mul_le_mul_of_nonneg_left (dist_comm x y ▸ mem_closedBall.mp hy) K.coe_nonneg]
    have hle := eikonalInfHopfLax_le_of_mem hd0
      (bddBelow_image_closedBall_of_linear_lower (linear_lower_of_lip hlip x) x (t - s))
      (mem_closedBall_self hd)
    rw [abs_le]; exact ⟨by linarith, by linarith [mul_nonneg K.coe_nonneg hd]⟩

end SemigroupAndRegularity

/-! ### Power-Hamiltonian to Eikonal approximation -/

section PowerToEikonal
variable {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]

/-- Propagation speed $V_\alpha(K) = (\frac{\alpha}{\alpha - 1} K)^{\alpha - 1}$ for $H_\alpha$. -/
noncomputable def powerPropagationSpeed (α : ℝ) (K : ℝ≥0) : ℝ :=
  (α / (α - 1) * (K : ℝ)) ^ (α - 1)

theorem powerPropagationSpeed_def (α : ℝ) (K : ℝ≥0) :
    powerPropagationSpeed α K = (α / (α - 1) * (K : ℝ)) ^ (α - 1) := by rfl

/-- Nonnegativity of `powerPropagationSpeed α K` for $\alpha > 1$. -/
theorem powerPropagationSpeed_nonneg {α : ℝ} (hα : 1 < α) (K : ℝ≥0) :
    0 ≤ powerPropagationSpeed α K :=
  Real.rpow_nonneg (mul_nonneg (div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le)
    K.coe_nonneg) _

private lemma mul_le_halfLineLegendre_power {α : ℝ} (hα : 1 < α) (K : ℝ≥0) {v : ℝ}
    (hv : powerPropagationSpeed α K < v) :
    (K : ℝ) * v ≤ halfLineLegendre (powerHamiltonian α) v := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hv0 : 0 < v := lt_of_le_of_lt (powerPropagationSpeed_nonneg hα K) hv
  have hnn : 0 ≤ α / (α - 1) * (K : ℝ) := mul_nonneg (div_nonneg hα0.le hα1.le) K.coe_nonneg
  have hpow : α / (α - 1) * (K : ℝ) ≤ v ^ (1 / (α - 1)) := by
    simpa only [powerPropagationSpeed_def, ← Real.rpow_mul hnn, mul_one_div_cancel hα1.ne',
      Real.rpow_one] using Real.rpow_le_rpow (powerPropagationSpeed_nonneg hα K) hv.le
      (div_nonneg zero_le_one hα1.le)
  have hsplit : v ^ (α / (α - 1)) = v ^ (1 / (α - 1)) * v := by
    rw [← Real.rpow_add_one hv0.ne']; congr 1; field_simp; ring
  rw [halfLineLegendre_powerHamiltonian hα hv0.le, hsplit]
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (div_nonneg hα1.le hα0.le)) hv0.le,
    show (α - 1) / α * (α / (α - 1) * (K : ℝ)) * v = (K : ℝ) * v by field_simp]

/-- Error bound between `metricHopfLax (powerHamiltonian α) u₀` and `eikonalInfHopfLax u₀`. -/
theorem abs_metricHopfLax_powerHamiltonian_sub_eikonalInfHopfLax_le {α : ℝ} (hα : 1 < α)
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    |metricHopfLax (powerHamiltonian α) u₀ x t - eikonalInfHopfLax u₀ x t| ≤
      max ((α - 1) / α) ((K : ℝ) * max (powerPropagationSpeed α K - 1) 0) * t := by
  rcases eq_or_lt_of_le ht with rfl | ht0; · simp
  have hH := isCoerciveConvexHamiltonian_powerHamiltonian hα
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  set V : ℝ := powerPropagationSpeed α K; have hV : 0 ≤ V := powerPropagationSpeed_nonneg hα K
  have hbdd := bddBelow_image_closedBall_of_linear_lower (linear_lower_of_lip hu₀ x) x t
  have hup : metricHopfLax (powerHamiltonian α) u₀ x t - eikonalInfHopfLax u₀ x t ≤
      (α - 1) / α * t := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', eikonalInfHopfLax_of_pos u₀ x ht0]
    refine le_csInf ⟨_, x, mem_closedBall_self ht0.le, rfl⟩ fun _ ⟨b, hb, h⟩ ↦ h ▸ ?_
    have hrat : 0 ≤ dist x b / t := div_nonneg dist_nonneg ht0.le
    have hev := metricHopfLax_le_add ht0 (hH.bddBelow_range_hopfLax_of_lipschitzWith hu₀ x ht0) b
    rw [halfLineLegendre_powerHamiltonian hα hrat] at hev
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hrat ((div_le_one ht0).mpr (dist_comm x b ▸ mem_closedBall.mp hb))
        (div_pos hα0 hα1).le) (div_nonneg hα1.le hα0.le)) ht0.le]
  have hlo : -((K : ℝ) * max (V - 1) 0 * t) ≤
      metricHopfLax (powerHamiltonian α) u₀ x t - eikonalInfHopfLax u₀ x t := by
    rw [hH.metricHopfLax_eq_sInf_closedBall hu₀ hV
      (fun _ hv ↦ mul_le_halfLineLegendre_power hα K hv) x ht0, le_sub_iff_add_le]
    refine le_csInf ⟨_, x, mem_closedBall_self (mul_nonneg hV ht0.le), rfl⟩
      fun _ ⟨a, ha, h⟩ ↦ h ▸ ?_
    have hL0 : 0 ≤ t * halfLineLegendre (powerHamiltonian α) (dist x a / t) :=
      mul_nonneg ht0.le (hH.halfLineLegendre_nonneg _)
    rw [mem_closedBall, dist_comm] at ha
    by_cases hxa : dist x a ≤ t
    · linarith [eikonalInfHopfLax_le_of_mem ht0 hbdd (mem_closedBall.mpr (dist_comm a x ▸ hxa)),
        mul_nonneg (mul_nonneg K.coe_nonneg (le_max_right (V - 1) 0)) ht0.le]
    · obtain ⟨b, hxb, hba⟩ := exists_geodesic_at_dist x a ht0.le (not_le.mp hxa)
      have hba' : dist b a ≤ max (V - 1) 0 * t := hba ▸
        (show dist x a - t ≤ (V - 1) * t by linarith).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le)
      linarith [eikonalInfHopfLax_le_of_mem ht0 hbdd (mem_closedBall.mpr (dist_comm b x ▸ hxb.le)),
        sub_le_mul_dist hu₀ b a, mul_le_mul_of_nonneg_left hba' K.coe_nonneg]
  have hR := mul_le_mul_of_nonneg_right
    (le_max_right ((α - 1) / α) ((K : ℝ) * max (V - 1) 0)) ht0.le
  have hL := mul_le_mul_of_nonneg_right
    (le_max_left ((α - 1) / α) ((K : ℝ) * max (V - 1) 0)) ht0.le
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Dual bound between `metricSupHopfLax (powerHamiltonian α) u₀` and `eikonalSupHopfLax u₀`. -/
theorem abs_metricSupHopfLax_powerHamiltonian_sub_eikonalSupHopfLax_le {α : ℝ} (hα : 1 < α)
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    |metricSupHopfLax (powerHamiltonian α) u₀ x t - eikonalSupHopfLax u₀ x t| ≤
      max ((α - 1) / α) ((K : ℝ) * max (powerPropagationSpeed α K - 1) 0) * t := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  rw [metricSupHopfLax_eq_neg_metricHopfLax_neg, eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg]
  simpa only [neg_sub_neg, abs_sub_comm] using
    abs_metricHopfLax_powerHamiltonian_sub_eikonalInfHopfLax_le hα hneg x ht

private lemma tendsto_power_eikonal_error (K : ℝ≥0) :
    Tendsto (fun α : ℝ ↦ max ((α - 1) / α) ((K : ℝ) * max (powerPropagationSpeed α K - 1) 0))
      (𝓝[>] 1) (𝓝 0) := by
  have hleft : Tendsto (fun α : ℝ ↦ (α - 1) / α) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun α : ℝ ↦ (α - 1) / α) 1 :=
      (continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero
    simpa only [sub_self, zero_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun α : ℝ ↦ (K : ℝ) * max (powerPropagationSpeed α K - 1) 0)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hK : K = 0
    · subst hK; simp only [NNReal.coe_zero, zero_mul]; exact tendsto_const_nhds
    · have hK0 : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
      have hc : Continuous (fun α : ℝ ↦ α - 1) := continuous_id.sub continuous_const
      have hm : Continuous (fun α : ℝ ↦ α * (K : ℝ)) := continuous_id.mul continuous_const
      have hsub : Tendsto (fun α : ℝ ↦ α - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa only [sub_self] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have hnum : Tendsto (fun α : ℝ ↦ (α * (K : ℝ)) ^ (α - 1)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        have hp : ContinuousAt (fun α : ℝ ↦ (α * (K : ℝ)) ^ (α - 1)) 1 :=
          hm.continuousAt.rpow hc.continuousAt (Or.inl (mul_ne_zero one_ne_zero hK0.ne'))
        simpa only [sub_self, Real.rpow_zero] using hp.tendsto.mono_left nhdsWithin_le_nhds
      have hml : Tendsto (fun α : ℝ ↦ (α - 1) * Real.log (α - 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun α : ℝ ↦ (α - 1) * Real.log (α - 1)) (𝓝[>] (1 : ℝ))
            (𝓝 (0 * Real.log 0)) := (Real.continuous_mul_log.tendsto 0).comp hsub
        simpa only [zero_mul] using h0
      have hden : Tendsto (fun α : ℝ ↦ (α - 1) ^ (α - 1)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        have hexp : Tendsto (fun α : ℝ ↦ Real.exp ((α - 1) * Real.log (α - 1)))
            (𝓝[>] (1 : ℝ)) (𝓝 1) := by
          have h := (Real.continuous_exp.tendsto 0).comp hml; rwa [Real.exp_zero] at h
        refine hexp.congr' ?_; filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
        rw [Real.rpow_def_of_pos (sub_pos.mpr hα), mul_comm]
      have hV : Tendsto (fun α : ℝ ↦ powerPropagationSpeed α K) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        have hq : Tendsto (fun α : ℝ ↦ (α * (K : ℝ)) ^ (α - 1) / (α - 1) ^ (α - 1))
            (𝓝[>] (1 : ℝ)) (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
        rw [div_one] at hq; refine hq.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
        rw [powerPropagationSpeed_def,
          show α / (α - 1) * (K : ℝ) = α * (K : ℝ) / (α - 1) by ring,
          Real.div_rpow (mul_pos (zero_lt_one.trans hα) hK0).le (sub_pos.mpr hα).le]
      simpa only [sub_self, max_self, mul_zero] using (tendsto_const_nhds (x := (K : ℝ))).mul
        ((hV.sub_const 1).max (tendsto_const_nhds (x := (0 : ℝ))))
  simpa only [max_self] using hleft.max hright

/-- Uniform convergence on $X \times [0, T]$ of `metricHopfLax (powerHamiltonian α) u₀` as
$\alpha \to 1^+$. -/
theorem eventually_forall_abs_metricHopfLax_powerHamiltonian_sub_le {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {T ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝[>] (1 : ℝ), ∀ x : X, ∀ t ∈ Icc (0 : ℝ) T,
      |metricHopfLax (powerHamiltonian α) u₀ x t - eikonalInfHopfLax u₀ x t| ≤ ε := by
  have hrate : Tendsto (fun α : ℝ ↦
      max ((α - 1) / α) ((K : ℝ) * max (powerPropagationSpeed α K - 1) 0) * T)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_power_eikonal_error K).mul_const T
  filter_upwards [self_mem_nhdsWithin, hrate.eventually (gt_mem_nhds hε)] with α hα hlt x t ht
  linarith [abs_metricHopfLax_powerHamiltonian_sub_eikonalInfHopfLax_le hα hu₀ x ht.1,
    mul_le_mul_of_nonneg_left ht.2
      (le_max_of_le_left (div_nonneg (sub_pos.mpr hα).le (zero_lt_one.trans hα).le) :
        0 ≤ max ((α - 1) / α) ((K : ℝ) * max (powerPropagationSpeed α K - 1) 0))]

/-- Uniform convergence on $X \times [0, T]$ of `metricSupHopfLax (powerHamiltonian α) u₀` as
$\alpha \to 1^+$. -/
theorem eventually_forall_abs_metricSupHopfLax_powerHamiltonian_sub_le {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {T ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝[>] (1 : ℝ), ∀ x : X, ∀ t ∈ Icc (0 : ℝ) T,
      |metricSupHopfLax (powerHamiltonian α) u₀ x t - eikonalSupHopfLax u₀ x t| ≤ ε := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  filter_upwards [eventually_forall_abs_metricHopfLax_powerHamiltonian_sub_le hneg
    (T := T) hε] with α hα x t ht
  rw [metricSupHopfLax_eq_neg_metricHopfLax_neg, eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg]
  simpa only [neg_sub_neg, abs_sub_comm] using hα x t ht

/-- Pointwise convergence of `metricHopfLax (powerHamiltonian α) u₀ x t` to `eikonalInfHopfLax`. -/
theorem tendsto_metricHopfLax_powerHamiltonian {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun α : ℝ ↦ metricHopfLax (powerHamiltonian α) u₀ x t)
      (𝓝[>] 1) (𝓝 (eikonalInfHopfLax u₀ x t)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [eventually_forall_abs_metricHopfLax_powerHamiltonian_sub_le hu₀ (T := t)
      (half_pos hε)] with α hα
    rw [Real.dist_eq]; linarith [hα x t ⟨ht, le_rfl⟩]

/-- Pointwise convergence of `metricSupHopfLax (powerHamiltonian α) u₀ x t` as $\alpha \to 1^+$. -/
theorem tendsto_metricSupHopfLax_powerHamiltonian {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun α : ℝ ↦ metricSupHopfLax (powerHamiltonian α) u₀ x t)
      (𝓝[>] 1) (𝓝 (eikonalSupHopfLax u₀ x t)) := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  simpa only [metricSupHopfLax_eq_neg_metricHopfLax_neg,
    eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg] using
    (tendsto_metricHopfLax_powerHamiltonian hneg x ht).neg

end PowerToEikonal
end PaperLib.MetricViscosity
