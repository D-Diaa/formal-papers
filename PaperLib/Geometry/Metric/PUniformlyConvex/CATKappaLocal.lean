module

public import PaperLib.Geometry.Metric.CATKappa
public import PaperLib.Geometry.Metric.PUniformlyConvex.Proximal

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Local $2$-Uniform Convexity and Proximal Bridge on $\mathrm{CAT}(\kappa)$ Balls

Local convex geometry and variational theory on small balls in $\mathrm{CAT}(\kappa)$ spaces
($\kappa > 0$) under standard Lean axioms, following Ohta (2007) and Kuwae (2014):

1. **Ohta's constant**: `Metric.catKappaConst` on $(0, \pi / (4 \sqrt{\kappa}))$ with range
   $(0, 2)$, strict antitonicity, limit $2$ at $0^+$, and surjectivity onto $(0, 2)$.
2. **Spherical chord comparison and ball convexity**: chord comparison, geodesic convexity,
   induced geodesic / $\mathrm{CAT}(\kappa)$ structures on small balls, and hinge comparison.
3. **Local $2$-uniform convexity (Ohta 2007, Proposition 3.1)**: `IsPUniformlyConvexSpace` with
   constant `Metric.catKappaConst κ δ` on balls of radius $< \pi / (4\sqrt{\kappa})$.
4. **Symmetric perpendicularity (Kuwae 2014, Theorem 2.11)** on small-diameter spaces and balls.
5. **Local-to-global $2$-proximal bridge**: existence, uniqueness, closed-ball invariance,
   identification with `Metric.pProx`, and the four-point variational inequality near a minimizer.
6. **Witnesses**: evaluation on $\mathbb{R}$ and sharpness counterexamples on the unit circle.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Metric

/-! ### Private Trigonometric and Analytic Helpers -/

private lemma mul_cos_lt_sin {u : ℝ} (hu0 : 0 < u) (hu : u < Real.pi / 2) :
    u * Real.cos u < Real.sin u := by
  let h : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv (t : ℝ) : HasDerivAt h (t * Real.sin t) t :=
    ((Real.hasDerivAt_sin t).fun_sub
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
  have hmono : StrictMonoOn h (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    exact mul_pos ht.1
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos])))
  have h0 : h 0 < h u := hmono (left_mem_Icc.2 hu0.le) (right_mem_Icc.2 hu0.le) hu0
  dsimp only [h] at h0; simp only [Real.sin_zero, zero_mul, sub_zero] at h0; linarith

private lemma mul_cos_div_sin_lt_one {u : ℝ} (hu0 : 0 < u) (hu : u < Real.pi / 2) :
    u * Real.cos u / Real.sin u < 1 :=
  (div_lt_one (Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos]))).2
    (mul_cos_lt_sin hu0 hu)

private lemma strictAntiOn_mul_cos_div_sin :
    StrictAntiOn (fun u : ℝ ↦ u * Real.cos u / Real.sin u) (Ioo 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hsin : Real.sin u ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
    exact ((continuousAt_id.mul Real.continuous_cos.continuousAt).div
      Real.continuous_sin.continuousAt hsin).continuousWithinAt
  · rw [interior_Ioo] at hu
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hnum : HasDerivAt (fun t ↦ t * Real.cos t) (Real.cos u - u * Real.sin u) u :=
      ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cos u)).congr_deriv (by ring)
    have hderiv : HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
        ((Real.sin u * Real.cos u - u) / Real.sin u ^ 2) u := by
      convert hnum.fun_div (Real.hasDerivAt_sin u) hsin_pos.ne' using 1
      field_simp [hsin_pos.ne']
      rw [show Real.cos u ^ 2 = 1 - Real.sin u ^ 2 by linarith [Real.sin_sq_add_cos_sq u]]; ring
    rw [hderiv.deriv]
    exact div_neg_of_neg_of_pos
      (by linarith [Real.sin_lt (mul_pos two_pos hu.1), Real.sin_two_mul u])
      (sq_pos_of_pos hsin_pos)

private lemma sin_mul_nonneg_of_mem_Icc {L t : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.sin ((1 - t) * L) ∧ 0 ≤ Real.sin (t * L) :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht.2) hL0)
     ((mul_le_of_le_one_left hL0 (sub_le_self _ ht.1)).trans hL),
   Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.1 hL0)
     ((mul_le_of_le_one_left hL0 ht.2).trans hL)⟩

private lemma sin_le_sin_add_sin {L t : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sin L ≤ Real.sin ((1 - t) * L) + Real.sin (t * L) := by
  obtain ⟨h1, h2⟩ := sin_mul_nonneg_of_mem_Icc hL0 hL ht
  have hadd : Real.sin L =
      Real.sin ((1 - t) * L) * Real.cos (t * L) + Real.cos ((1 - t) * L) * Real.sin (t * L) := by
    conv_lhs => rw [show L = (1 - t) * L + t * L by ring, Real.sin_add]
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (t * L)) h1,
    mul_le_mul_of_nonneg_right (Real.cos_le_one ((1 - t) * L)) h2]

private lemma two_mul_lt_pi_div_two_sqrt {κ δ : ℝ} (hκ : 0 < κ)
    (hδ : δ < Real.pi / (4 * Real.sqrt κ)) : 2 * δ * Real.sqrt κ < Real.pi / 2 :=
  have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt κ)).1 hδ
  by linarith [show δ * (4 * Real.sqrt κ) = 4 * δ * Real.sqrt κ by ring]

private lemma two_mul_lt_pi_div_four_sqrt {κ δ : ℝ} (hκ : 0 < κ)
    (hδ : δ < Real.pi / (8 * Real.sqrt κ)) : 2 * δ < Real.pi / (4 * Real.sqrt κ) := by
  rw [lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt κ)]
  linarith [(lt_div_iff₀ (by positivity : 0 < 8 * Real.sqrt κ)).1 hδ]

/-! ### Section 1: Ohta's Local Uniform Convexity Constant -/

/-- Ohta's local $2$-uniform convexity constant on balls of radius $\delta$ in a
$\mathrm{CAT}(\kappa)$ space ($\kappa > 0$):
$C(\kappa, \delta) = 4 \delta \sqrt{\kappa} \tan(\pi / 2 - 2 \delta \sqrt{\kappa})$. -/
noncomputable def catKappaConst (κ δ : ℝ) : ℝ :=
  4 * δ * Real.sqrt κ * Real.tan (Real.pi / 2 - 2 * δ * Real.sqrt κ)

/-- Definitional equality for `Metric.catKappaConst`. -/
theorem catKappaConst_def (κ δ : ℝ) :
    catKappaConst κ δ = 4 * δ * Real.sqrt κ * Real.tan (Real.pi / 2 - 2 * δ * Real.sqrt κ) :=
  (rfl)

/-- Cotangent form of `Metric.catKappaConst`:
$C(\kappa, \delta) = 2 (2 \delta \sqrt{\kappa}) \cos(2 \delta \sqrt{\kappa}) /
\sin(2 \delta \sqrt{\kappa})$. -/
theorem catKappaConst_eq_two_mul_cos_div_sin (κ δ : ℝ) :
    catKappaConst κ δ =
      2 * (2 * δ * Real.sqrt κ) * Real.cos (2 * δ * Real.sqrt κ) /
        Real.sin (2 * δ * Real.sqrt κ) := by
  rw [catKappaConst_def, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub]; ring

private lemma catKappaConst_eq_two_mul_frac (κ δ : ℝ) :
    catKappaConst κ δ =
      2 * ((2 * δ * Real.sqrt κ) * Real.cos (2 * δ * Real.sqrt κ) /
        Real.sin (2 * δ * Real.sqrt κ)) := by
  rw [catKappaConst_eq_two_mul_cos_div_sin]; ring

/-- Positivity of `Metric.catKappaConst κ δ` for $\kappa > 0$ and
$0 < \delta < \pi / (4 \sqrt{\kappa})$. -/
theorem catKappaConst_pos {κ δ : ℝ} (hκ : 0 < κ) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (4 * Real.sqrt κ)) : 0 < catKappaConst κ δ := by
  set D : ℝ := 2 * δ * Real.sqrt κ
  have hD0 : 0 < D := mul_pos (mul_pos two_pos hδ0) (Real.sqrt_pos.2 hκ)
  have hD : D < Real.pi / 2 := two_mul_lt_pi_div_two_sqrt hκ hδ
  rw [catKappaConst_eq_two_mul_cos_div_sin]
  exact div_pos (mul_pos (mul_pos two_pos hD0)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hD⟩))
    (Real.sin_pos_of_pos_of_lt_pi hD0 (by linarith [Real.pi_pos]))

/-- Strict upper bound `Metric.catKappaConst κ δ < 2` for $\kappa > 0$ and
$0 < \delta < \pi / (4 \sqrt{\kappa})$. -/
theorem catKappaConst_lt_two {κ δ : ℝ} (hκ : 0 < κ) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (4 * Real.sqrt κ)) : catKappaConst κ δ < 2 := by
  have hD0 : 0 < 2 * δ * Real.sqrt κ := mul_pos (mul_pos two_pos hδ0) (Real.sqrt_pos.2 hκ)
  rw [catKappaConst_eq_two_mul_frac]
  linarith [mul_cos_div_sin_lt_one hD0 (two_mul_lt_pi_div_two_sqrt hκ hδ)]

/-- For fixed $\kappa > 0$, `Metric.catKappaConst κ` is strictly decreasing on
$(0, \pi / (4 \sqrt{\kappa}))$. -/
theorem strictAntiOn_catKappaConst {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (catKappaConst κ) (Ioo 0 (Real.pi / (4 * Real.sqrt κ))) := by
  have hs := Real.sqrt_pos.2 hκ
  intro a ha b hb hab
  have hanti := strictAntiOn_mul_cos_div_sin
    ⟨mul_pos (mul_pos two_pos ha.1) hs, two_mul_lt_pi_div_two_sqrt hκ ha.2⟩
    ⟨mul_pos (mul_pos two_pos hb.1) hs, two_mul_lt_pi_div_two_sqrt hκ hb.2⟩ (by nlinarith)
  rw [catKappaConst_eq_two_mul_frac, catKappaConst_eq_two_mul_frac]; linarith

/-- Right-hand limit at zero: `Metric.catKappaConst κ δ → 2` as $\delta \to 0^+$. -/
theorem tendsto_catKappaConst_nhdsGT_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (catKappaConst κ) (𝓝[>] 0) (𝓝 2) := by
  have hs := Real.sqrt_pos.2 hκ
  let u : ℝ → ℝ := fun δ ↦ 2 * δ * Real.sqrt κ
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa [u] using ((by fun_prop : Continuous u).tendsto 0).mono_left nhdsWithin_le_nhds,
       eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ (mul_pos (mul_pos two_pos hδ) hs).ne'⟩
  have hcos : Tendsto (fun δ ↦ Real.cos (u δ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [u] using ((by fun_prop : Continuous fun δ ↦ Real.cos (u δ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim : Tendsto (fun δ ↦ 2 * (Real.cos (u δ) / (Real.sin (u δ) / u δ)))
      (𝓝[>] 0) (𝓝 2) := by
    simpa using tendsto_const_nhds.mul
      (hcos.div (Real.tendsto_sin_div_nhdsNE_zero.comp hu_tendsto) one_ne_zero)
  refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ ?_)
  have hu0 : u δ ≠ 0 := (mul_pos (mul_pos two_pos hδ) hs).ne'
  rw [catKappaConst_eq_two_mul_cos_div_sin]; dsimp only [u]; field_simp [hu0]

/-- Surjectivity onto $(0, 2)$: for every $c \in (0, 2)$ and $\kappa > 0$, there exists
$\delta \in (0, \pi / (4 \sqrt{\kappa}))$ with `Metric.catKappaConst κ δ = c`. -/
theorem exists_catKappaConst_eq {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ δ ∈ Ioo 0 (Real.pi / (4 * Real.sqrt κ)), catKappaConst κ δ = c := by
  have hs := Real.sqrt_pos.2 hκ
  set R : ℝ := Real.pi / (4 * Real.sqrt κ)
  have hR : 0 < R := div_pos Real.pi_pos (by positivity)
  let F : ℝ → ℝ := fun δ ↦ if δ = 0 then 2 else catKappaConst κ δ
  have hF0 : F 0 = 2 := by dsimp only [F]; simp
  have hFR : F R = 0 := by
    simp only [F, hR.ne', ↓reduceIte, catKappaConst_def]
    rw [show Real.pi / 2 - 2 * R * Real.sqrt κ = 0 by dsimp only [R]; field_simp [hs.ne']; ring,
      Real.tan_zero, mul_zero]
  have hcont : ContinuousOn F (Icc 0 R) := by
    intro δ hδ
    rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
    · have hsub : Icc (0 : ℝ) R ⊆ insert (0 : ℝ) (Ioi 0) :=
        fun _ ht ↦ (eq_or_lt_of_le ht.1).imp Eq.symm id
      refine ContinuousWithinAt.mono ?_ hsub
      rw [ContinuousWithinAt, hF0, nhdsWithin_insert, tendsto_sup]
      refine ⟨hF0 ▸ tendsto_pure_nhds F 0, (tendsto_catKappaConst_nhdsGT_zero hκ).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by simp [F, ht.ne'])⟩
    · have hcos_ne : Real.cos (Real.pi / 2 - 2 * δ * Real.sqrt κ) ≠ 0 := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt κ)).1 hδ.2
        have hlt : 2 * δ * Real.sqrt κ ≤ Real.pi / 2 := by
          linarith [show δ * (4 * Real.sqrt κ) = 4 * δ * Real.sqrt κ by ring]
        have hlt2 : Real.pi / 2 - 2 * δ * Real.sqrt κ < Real.pi / 2 := by
          linarith [mul_pos (mul_pos two_pos hδ0) hs]
        rcases eq_or_lt_of_le (sub_nonneg.2 hlt) with heq | _
        · rw [← heq, Real.cos_zero]; exact one_ne_zero
        · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt2⟩).ne'
      have h2 := (Real.continuousAt_tan.2 hcos_ne).comp
        (f := fun t : ℝ ↦ Real.pi / 2 - 2 * t * Real.sqrt κ) (by fun_prop)
      have hcat_cont := ((by fun_prop : ContinuousAt (fun t : ℝ ↦ 4 * t * Real.sqrt κ) δ).mul
        h2).congr (Eventually.of_forall fun t ↦ (catKappaConst_def κ t).symm)
      exact (hcat_cont.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hδ0) fun t ht ↦ by simp [F, ht.ne'])).continuousWithinAt
  obtain ⟨δ, hδ_mem, hδ_eq⟩ :=
    intermediate_value_Ioo' hR.le hcont ⟨by rw [hFR]; exact hc0, by rw [hF0]; exact hc2⟩
  exact ⟨δ, hδ_mem, by simpa [F, hδ_mem.1.ne'] using hδ_eq⟩

/-! ### Section 2: Spherical Chord Comparison and Small-Ball Geodesic Convexity -/

private lemma edist_lt_catKappaDiameter_of_perim {κ : ℝ} {X : Type*} [PseudoMetricSpace X]
    {x y z : X} (hperim : edist x y + edist x z + edist y z < 2 * catKappaDiameter κ) :
    edist x y < catKappaDiameter κ ∧ edist x z < catKappaDiameter κ ∧
      edist y z < catKappaDiameter κ := by
  have hlt (a b c : X) (h : edist a b + edist a c + edist b c < 2 * catKappaDiameter κ) :
      edist a b < catKappaDiameter κ := by
    have ht := edist_triangle a c b; rw [edist_comm c b] at ht
    have h2 : 2 * edist a b ≤ edist a b + edist a c + edist b c := by
      rw [two_mul, add_assoc]; exact add_le_add le_rfl ht
    exact (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).1 (h2.trans_lt h)
  refine ⟨hlt x y z hperim, hlt x z y ?_, hlt y z x ?_⟩
  · rw [edist_comm z y]; exact lt_of_eq_of_lt (by ac_rfl) hperim
  · rw [edist_comm y x, edist_comm z x]; exact lt_of_eq_of_lt (by ac_rfl) hperim

private lemma dist_lt_pi_div_sqrt_of_edist_lt {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    {a b : X} (hab : edist a b < catKappaDiameter κ) : dist a b < Real.pi / Real.sqrt κ := by
  rw [catKappaDiameter_of_pos hκ, edist_dist] at hab
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).1 hab

private lemma perim_edist_lt_iff_dist_lt {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    {x y z : X} :
    edist x y + edist x z + edist y z < 2 * catKappaDiameter κ ↔
      dist x y + dist x z + dist y z < 2 * (Real.pi / Real.sqrt κ) := by
  rw [catKappaDiameter_of_pos hκ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity [Real.pi_pos, Real.sqrt_pos.2 hκ])

private lemma comparisonAngleK_subtype {X : Type*} [PseudoMetricSpace X] {S : Set X} (κ : ℝ)
    (p x y : ↥S) : comparisonAngleK κ p x y = comparisonAngleK κ p.1 x.1 y.1 := by
  symm; have h := comparisonAngleK_of_dist_eq_mul (Y := X) one_pos
    (fun u v ↦ by rw [one_mul, Subtype.dist_eq]) κ p x y; rwa [one_pow, one_mul] at h

/-- Spherical chord comparison inequality along any constant-speed minimizing geodesic segment
$\gamma$ from $x$ to $y$ in a $\mathrm{CAT}(\kappa)$ space ($\kappa > 0$) for any triangle
$(x, y, z)$ of perimeter strictly less than $2 D_\kappa$. -/
theorem cos_mul_dist_le_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (hcat : IsCATKappaSpace κ X) {γ : ℝ → X} {x y z : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y)
    (hperim : edist x y + edist x z + edist y z < 2 * catKappaDiameter κ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sin ((1 - t) * (Real.sqrt κ * dist x y)) * Real.cos (Real.sqrt κ * dist x z) +
        Real.sin (t * (Real.sqrt κ * dist x y)) * Real.cos (Real.sqrt κ * dist y z) ≤
      Real.sin (Real.sqrt κ * dist x y) * Real.cos (Real.sqrt κ * dist z (γ t)) := by
  by_cases hxy : x = y
  · subst hxy; simp [dist_self]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hγ.source, sub_zero, one_mul, zero_mul, Real.sin_zero, zero_mul, add_zero, dist_comm z x]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [hγ.target, sub_self, zero_mul, Real.sin_zero, zero_mul, zero_add, one_mul, dist_comm z y]
  have hs := Real.sqrt_pos.2 hκ
  have hsin_add (L : ℝ) : Real.sin ((1 - t) * L) =
      Real.sin L * Real.cos (t * L) - Real.cos L * Real.sin (t * L) := by
    rw [show (1 - t) * L = L - t * L by ring, Real.sin_sub]
  by_cases hxz : z = x
  · rw [hxz, dist_self, mul_zero, Real.cos_zero, mul_one, dist_comm y x, hγ.dist_source_apply ht,
      hsin_add (Real.sqrt κ * dist x y),
      show Real.sqrt κ * (t * dist x y) = t * (Real.sqrt κ * dist x y) by ring]; linarith
  by_cases hyz : z = y
  · have hsin_t : Real.sin (t * (Real.sqrt κ * dist x y)) =
        Real.sin (Real.sqrt κ * dist x y) * Real.cos ((1 - t) * (Real.sqrt κ * dist x y)) -
          Real.cos (Real.sqrt κ * dist x y) * Real.sin ((1 - t) * (Real.sqrt κ * dist x y)) := by
      rw [show t * (Real.sqrt κ * dist x y) =
          Real.sqrt κ * dist x y - (1 - t) * (Real.sqrt κ * dist x y) by ring, Real.sin_sub]
    rw [hyz, dist_self, mul_zero, Real.cos_zero, mul_one, dist_comm y (γ t),
      hγ.dist_apply_target ht, hsin_t,
      show Real.sqrt κ * ((1 - t) * dist x y) = (1 - t) * (Real.sqrt κ * dist x y) by ring]
    linarith
  set L : ℝ := Real.sqrt κ * dist x y; set a : ℝ := Real.sqrt κ * dist x z
  set b : ℝ := Real.sqrt κ * dist y z; have hL0 : 0 < L := mul_pos hs (dist_pos.2 hxy)
  obtain ⟨hed_xy, hed_xz, _⟩ := edist_lt_catKappaDiameter_of_perim hperim
  obtain ⟨σ, hσ⟩ := hcat.2.1 x z hed_xz
  have hang := hcat.2.2 x y z γ σ (Ne.symm hxy) hxz hγ hσ hperim
    t ⟨ht0, ht.2⟩ 1 ⟨zero_lt_one, le_rfl⟩
  rw [hσ.target] at hang
  have hdist_xy := dist_lt_pi_div_sqrt_of_edist_lt hκ hed_xy
  have hdist_xz := dist_lt_pi_div_sqrt_of_edist_lt hκ hed_xz
  have hdist_gt : dist x (γ t) < Real.pi / Real.sqrt κ := by
    rw [hγ.dist_source_apply ht]; exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hdist_xy
  have hperi_t : dist x (γ t) + dist x z + dist (γ t) z ≤ 2 * Real.pi / Real.sqrt κ := by
    have htri := dist_triangle (γ t) y z; rw [hγ.dist_apply_target ht] at htri
    rw [hγ.dist_source_apply ht, mul_div_assoc]
    linarith [(perim_edist_lt_iff_dist_lt hκ).1 hperim]
  have hperi_xyz : dist x y + dist x z + dist y z ≤ 2 * Real.pi / Real.sqrt κ := by
    rw [mul_div_assoc]; exact ((perim_edist_lt_iff_dist_lt hκ).1 hperim).le
  have hcos_gt := cos_mul_dist_eq_of_comparisonAngleK hκ hdist_gt hdist_xz hperi_t
  have hcos_xyz := cos_mul_dist_eq_of_comparisonAngleK hκ hdist_xy hdist_xz hperi_xyz
  have hcos_ang := Real.strictAntiOn_cos.antitoneOn
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
  have hpi {w : X} (hw : dist x w < Real.pi / Real.sqrt κ) : Real.sqrt κ * dist x w < Real.pi :=
    by rw [mul_comm]; exact (lt_div_iff₀ hs).1 hw
  have hL_lt_pi : L < Real.pi := hpi hdist_xy
  have ha_lt_pi : a < Real.pi := hpi hdist_xz
  have hsin_L := Real.sin_pos_of_pos_of_lt_pi hL0 hL_lt_pi
  have hsin_tL := Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hL0)
    ((mul_le_of_le_one_left hL0.le ht.2).trans_lt hL_lt_pi)
  have hsin_a := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs (dist_pos.2 (Ne.symm hxz))) ha_lt_pi
  have hcos_le_t : Real.cos (t * L) * Real.cos a +
      Real.sin (t * L) * Real.sin a * Real.cos (comparisonAngleK κ x y z) ≤
      Real.cos (Real.sqrt κ * dist (γ t) z) := by
    rw [hcos_gt, hγ.dist_source_apply ht,
      show Real.sqrt κ * (t * dist x y) = t * L by dsimp only [L]; ring]
    linarith [mul_le_mul_of_nonneg_left hcos_ang (mul_nonneg hsin_tL.le hsin_a.le)]
  have hmul_L := mul_le_mul_of_nonneg_left hcos_le_t hsin_L.le
  have hsin_L_mul : Real.sin L * (Real.sin a * Real.cos (comparisonAngleK κ x y z)) =
      Real.cos b - Real.cos L * Real.cos a := by dsimp only [L, a, b]; linarith
  have hlhs_eq : Real.sin L * (Real.cos (t * L) * Real.cos a +
      Real.sin (t * L) * Real.sin a * Real.cos (comparisonAngleK κ x y z)) =
      Real.sin ((1 - t) * L) * Real.cos a + Real.sin (t * L) * Real.cos b := by
    rw [hsin_add L]; linear_combination Real.sin (t * L) * hsin_L_mul
  rw [hlhs_eq, dist_comm (γ t) z] at hmul_L; exact hmul_L

/-- Every closed ball of radius $\delta < \pi / (2 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$
space ($\kappa > 0$) is geodesically convex. -/
theorem isGeodesicallyConvex_closedBall_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ}
    (hδ : δ < Real.pi / (2 * Real.sqrt κ)) : IsGeodesicallyConvex (closedBall x₀ δ) := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht; rw [mem_closedBall'] at hx hy ⊢
  have hs := Real.sqrt_pos.2 hκ; have hδ0 : 0 ≤ δ := dist_nonneg.trans hx
  by_cases hxy : x = y
  · subst hxy; rwa [show γ t = x by
      rw [← dist_eq_zero, dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero]]
  have hδ_lt : Real.sqrt κ * δ < Real.pi / 2 :=
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt κ)).1 hδ
    by linarith [show δ * (2 * Real.sqrt κ) = 2 * (Real.sqrt κ * δ) by ring]
  have hdist_xy : dist x y ≤ 2 * δ := by linarith [dist_triangle x x₀ y, dist_comm x x₀]
  have hperim_real : dist x y + dist x x₀ + dist y x₀ < 2 * (Real.pi / Real.sqrt κ) := by
    have h4 : 4 * δ < 2 * (Real.pi / Real.sqrt κ) := by
      rw [← mul_div_assoc, lt_div_iff₀ hs]
      linarith [show 4 * δ * Real.sqrt κ = 4 * (Real.sqrt κ * δ) by ring]
    linarith [dist_comm x x₀, dist_comm y x₀]
  have hchord := cos_mul_dist_le_of_isCATKappaSpace hκ hcat hγ
    ((perim_edist_lt_iff_dist_lt hκ).2 hperim_real) ht
  set L : ℝ := Real.sqrt κ * dist x y
  have hL0 : 0 < L := mul_pos hs (dist_pos.2 hxy)
  have hL_pi : L < Real.pi := (mul_le_mul_of_nonneg_left hdist_xy hs.le).trans_lt (by linarith)
  have hsin_L := Real.sin_pos_of_pos_of_lt_pi hL0 hL_pi
  obtain ⟨hsin1, hsin2⟩ := sin_mul_nonneg_of_mem_Icc hL0.le hL_pi.le ht
  have hcos_δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hs.le hδ0], hδ_lt⟩
  have hcos_pt {w : X} (hw : dist x₀ w ≤ δ) :
      Real.cos (Real.sqrt κ * δ) ≤ Real.cos (Real.sqrt κ * dist w x₀) := by
    have hw' : dist w x₀ ≤ δ := by rw [dist_comm]; exact hw
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hs.le dist_nonneg, (mul_le_mul_of_nonneg_left hw' hs.le).trans
        (by linarith [Real.pi_pos])⟩
      ⟨mul_nonneg hs.le hδ0, by linarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left hw' hs.le)
  have hcos_gt : Real.cos (Real.sqrt κ * δ) ≤ Real.cos (Real.sqrt κ * dist x₀ (γ t)) := by
    have h1 := mul_le_mul_of_nonneg_right (sin_le_sin_add_sin hL0.le hL_pi.le ht) hcos_δ.le
    have h2 := add_le_add (mul_le_mul_of_nonneg_left (hcos_pt hx) hsin1)
      (mul_le_mul_of_nonneg_left (hcos_pt hy) hsin2)
    exact le_of_mul_le_mul_left (by linarith) hsin_L
  have hgt_le_pi : Real.sqrt κ * dist x₀ (γ t) ≤ Real.pi := by
    have htri1 := dist_triangle x₀ x (γ t); have htri2 := dist_triangle x₀ y (γ t)
    rw [hγ.dist_source_apply ht] at htri1
    rw [dist_comm y (γ t), hγ.dist_apply_target ht] at htri2
    have h2dist : 2 * dist x₀ (γ t) ≤ 4 * δ := by
      linarith [show t * dist x y + (1 - t) * dist x y = dist x y by ring]
    nlinarith
  have hmul_le : Real.sqrt κ * dist x₀ (γ t) ≤ Real.sqrt κ * δ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨mul_nonneg hs.le hδ0, by linarith [Real.pi_pos]⟩
      ⟨mul_nonneg hs.le dist_nonneg, hgt_le_pi⟩).1 hcos_gt
  exact (mul_le_mul_iff_right₀ hs).1 hmul_le

/-- Every open ball of radius $\delta \le \pi / (2 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$
space ($\kappa > 0$) is geodesically convex. -/
theorem isGeodesicallyConvex_ball_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ}
    (hδ : δ ≤ Real.pi / (2 * Real.sqrt κ)) : IsGeodesicallyConvex (ball x₀ δ) := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht; rw [mem_ball'] at hx hy ⊢
  set r : ℝ := max (dist x₀ x) (dist x₀ y); have hr_lt : r < δ := max_lt hx hy
  have hsub : γ t ∈ closedBall x₀ r := isGeodesicallyConvex_iff.1
    (isGeodesicallyConvex_closedBall_of_isCATKappaSpace hκ hcat x₀ (hr_lt.trans_le hδ))
    hγ (mem_closedBall'.2 (le_max_left _ _)) (mem_closedBall'.2 (le_max_right _ _)) t ht
  exact (mem_closedBall'.1 hsub).trans_lt hr_lt

private lemma isGeodesicSpace_of_isGeodesicallyConvex_of_dist_lt {κ : ℝ} (hκ : 0 < κ)
    {X : Type*} [MetricSpace X] (hcat : IsCATKappaSpace κ X) {S : Set X}
    (hS : IsGeodesicallyConvex S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y < Real.pi / Real.sqrt κ) :
    TauCeti.IsGeodesicSpace ↥S := by
  refine ⟨fun x y ↦ ?_⟩
  have hed : edist x.1 y.1 < catKappaDiameter κ := by
    rw [catKappaDiameter_of_pos hκ, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).2
      (hdiam x.1 x.2 y.1 y.2)
  obtain ⟨γ, hγ⟩ := hcat.2.1 x.1 y.1 hed
  let γS : ℝ → ↥S := fun t ↦
    ⟨γ (projIcc 0 1 zero_le_one t),
      isGeodesicallyConvex_iff.1 hS hγ x.2 y.2 _ (projIcc 0 1 zero_le_one t).2⟩
  refine ⟨γS, ⟨Subtype.ext (by simp [γS, hγ.source]), Subtype.ext (by simp [γS, hγ.target]),
    fun s hs t ht ↦ ?_⟩⟩
  change dist (γ (projIcc 0 1 zero_le_one s)) (γ (projIcc 0 1 zero_le_one t)) =
    |s - t| * dist x.1 y.1
  rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht, hγ.dist_eq s hs t ht]

/-- Every closed ball of radius $\delta < \pi / (2 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$
space ($\kappa > 0$) is a geodesic space. -/
theorem isGeodesicSpace_closedBall_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ}
    (hδ : δ < Real.pi / (2 * Real.sqrt κ)) :
    TauCeti.IsGeodesicSpace ↥(closedBall x₀ δ) := by
  have hs := Real.sqrt_pos.2 hκ
  refine isGeodesicSpace_of_isGeodesicallyConvex_of_dist_lt hκ hcat
    (isGeodesicallyConvex_closedBall_of_isCATKappaSpace hκ hcat x₀ hδ) fun x hx y hy ↦ ?_
  rw [mem_closedBall'] at hx hy
  have h2δ : 2 * δ < Real.pi / Real.sqrt κ := by
    rw [lt_div_iff₀ hs]; have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt κ)).1 hδ
    linarith [show δ * (2 * Real.sqrt κ) = 2 * δ * Real.sqrt κ by ring]
  exact (by linarith [dist_triangle x x₀ y, dist_comm x x₀] : dist x y ≤ 2 * δ).trans_lt h2δ

/-- Every open ball of radius $\delta \le \pi / (2 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$
space ($\kappa > 0$) is a geodesic space. -/
theorem isGeodesicSpace_ball_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ}
    (hδ : δ ≤ Real.pi / (2 * Real.sqrt κ)) :
    TauCeti.IsGeodesicSpace ↥(ball x₀ δ) := by
  have hs := Real.sqrt_pos.2 hκ
  refine isGeodesicSpace_of_isGeodesicallyConvex_of_dist_lt hκ hcat
    (isGeodesicallyConvex_ball_of_isCATKappaSpace hκ hcat x₀ hδ) fun x hx y hy ↦ ?_
  rw [mem_ball'] at hx hy
  have h2δ : 2 * δ ≤ Real.pi / Real.sqrt κ := by
    rw [le_div_iff₀ hs]; have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt κ)).1 hδ
    linarith [show δ * (2 * Real.sqrt κ) = 2 * δ * Real.sqrt κ by ring]
  exact (by linarith [dist_triangle x x₀ y, dist_comm x x₀] : dist x y < 2 * δ).trans_le h2δ

/-- Every closed ball of radius $\delta < \pi / (2 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$
space ($\kappa > 0$) is itself a $\mathrm{CAT}(\kappa)$ space. -/
theorem isCATKappaSpace_closedBall {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ} (hδ : δ < Real.pi / (2 * Real.sqrt κ)) :
    IsCATKappaSpace κ ↥(closedBall x₀ δ) := by
  have _ : CompleteSpace X := hcat.1
  have hcomp : CompleteSpace ↥(closedBall x₀ δ) :=
    completeSpace_coe_iff_isComplete.2 isClosed_closedBall.isComplete
  have hgeo := isGeodesicSpace_closedBall_of_isCATKappaSpace hκ hcat x₀ hδ
  refine ⟨hcomp, fun x y _ ↦ hgeo.exists_isGeodesicSegment x y,
    fun p x y γ σ hx hy hγ hσ hperim s hs t ht ↦ ?_⟩
  rw [comparisonAngleK_subtype, comparisonAngleK_subtype]
  exact hcat.2.2 p.1 x.1 y.1 (Subtype.val ∘ γ) (Subtype.val ∘ σ) (fun h ↦ hx (Subtype.ext h))
    (fun h ↦ hy (Subtype.ext h)) (hγ.comp_isometry isometry_subtype_coe)
    (hσ.comp_isometry isometry_subtype_coe) hperim s hs t ht

/-- Hinge comparison inequality inherited on any open ball of a $\mathrm{CAT}(\kappa)$ space. -/
theorem comparisonAngleK_le_of_isCATKappaSpace_ball {κ : ℝ} {X : Type*} [MetricSpace X]
    (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ} {p x y : ↥(ball x₀ δ)}
    {γ σ : ℝ → ↥(ball x₀ δ)} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    comparisonAngleK κ p (γ s) (σ t) ≤ comparisonAngleK κ p x y := by
  rw [comparisonAngleK_subtype, comparisonAngleK_subtype]
  exact hcat.2.2 p.1 x.1 y.1 (Subtype.val ∘ γ) (Subtype.val ∘ σ) (fun h ↦ hx (Subtype.ext h))
    (fun h ↦ hy (Subtype.ext h)) (hγ.comp_isometry isometry_subtype_coe)
    (hσ.comp_isometry isometry_subtype_coe) hperim s hs t ht

/-! ### Section 3: Local $2$-Uniform Convexity (Ohta 2007, Proposition 3.1) -/

private lemma ohta_convex_ineq {D c L A B t : ℝ} (hD0 : 0 < D) (hD : D < Real.pi / 2)
    (hc : c / 2 = D * Real.cos D / Real.sin D) (hAB_lt : A ^ 2 + B ^ 2 < 1)
    (hF_ge_cosD : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      Real.cos D ≤ A * Real.cos (r * L) + B * Real.sin (r * L))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.arccos (A * Real.cos (t * L) + B * Real.sin (t * L)) ^ 2 ≤
      (1 - t) * Real.arccos A ^ 2 +
        t * Real.arccos (A * Real.cos L + B * Real.sin L) ^ 2 -
          (c / 2) * t * (1 - t) * L ^ 2 := by
  let F : ℝ → ℝ := fun r ↦ A * Real.cos (r * L) + B * Real.sin (r * L)
  let F' : ℝ → ℝ := fun r ↦ L * (-A * Real.sin (r * L) + B * Real.cos (r * L))
  let φ : ℝ → ℝ := fun r ↦ Real.arccos (F r)
  let s : ℝ → ℝ := fun r ↦ Real.sin (φ r)
  let φ' : ℝ → ℝ := fun r ↦ -F' r / s r
  let h : ℝ → ℝ := fun r ↦ φ r ^ 2 / 2 - (L ^ 2 * c / 4) * r ^ 2
  let h' : ℝ → ℝ := fun r ↦ φ r * φ' r - (L ^ 2 * c / 2) * r
  let h'' : ℝ → ℝ := fun r ↦ φ' r ^ 2 + φ r * ((F r / s r) * (L ^ 2 - φ' r ^ 2)) - L ^ 2 * c / 2
  have hF_sq_lt (r : ℝ) : F r ^ 2 < 1 := by
    have hid : (A ^ 2 + B ^ 2) * (Real.cos (r * L) ^ 2 + Real.sin (r * L) ^ 2) - F r ^ 2 =
        (A * Real.sin (r * L) - B * Real.cos (r * L)) ^ 2 := by dsimp only [F]; ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at hid
    linarith [sq_nonneg (A * Real.sin (r * L) - B * Real.cos (r * L))]
  have hF_abs_lt (r : ℝ) : -1 < F r ∧ F r < 1 :=
    abs_lt.1 ((sq_lt_one_iff_abs_lt_one (F r)).1 (hF_sq_lt r))
  have hs_eq (r : ℝ) : s r = Real.sqrt (1 - F r ^ 2) := Real.sin_arccos (F r)
  have hs_pos (r : ℝ) : 0 < s r := by rw [hs_eq]; exact Real.sqrt_pos.2 (sub_pos.2 (hF_sq_lt r))
  have hcos_φ (r : ℝ) : Real.cos (φ r) = F r :=
    Real.cos_arccos (hF_abs_lt r).1.le (hF_abs_lt r).2.le
  have hcL (r : ℝ) : HasDerivAt (fun y ↦ Real.cos (y * L)) (-Real.sin (r * L) * L) r := by
    have h1 := (Real.hasDerivAt_cos (r * L)).comp r ((hasDerivAt_id' r).mul_const L)
    exact h1.congr_deriv (by ring)
  have hsL (r : ℝ) : HasDerivAt (fun y ↦ Real.sin (y * L)) (Real.cos (r * L) * L) r := by
    have h1 := (Real.hasDerivAt_sin (r * L)).comp r ((hasDerivAt_id' r).mul_const L)
    exact h1.congr_deriv (by ring)
  have hF_deriv (r : ℝ) : HasDerivAt F (F' r) r :=
    (((hcL r).const_mul A).fun_add ((hsL r).const_mul B)).congr_deriv (by dsimp only [F']; ring)
  have hF'_deriv (r : ℝ) : HasDerivAt F' (-L ^ 2 * F r) r :=
    ((((hsL r).const_mul (-A)).fun_add ((hcL r).const_mul B)).const_mul L).congr_deriv
      (by dsimp only [F]; ring)
  have hφ_deriv (r : ℝ) : HasDerivAt φ (φ' r) r :=
    ((Real.hasDerivAt_arccos (hF_abs_lt r).1.ne' (hF_abs_lt r).2.ne).comp r
      (hF_deriv r)).congr_deriv (by dsimp only [φ']; rw [← hs_eq r]; ring)
  have hs_deriv (r : ℝ) : HasDerivAt s (F r * φ' r) r :=
    ((Real.hasDerivAt_sin (φ r)).comp r (hφ_deriv r)).congr_deriv (by rw [hcos_φ r])
  have hφ'_deriv (r : ℝ) : HasDerivAt φ' ((F r / s r) * (L ^ 2 - φ' r ^ 2)) r := by
    refine ((hF'_deriv r).fun_neg.fun_div (hs_deriv r) (hs_pos r).ne').congr_deriv ?_
    have hF'eq : -F' r = s r * φ' r := by dsimp only [φ']; field_simp [(hs_pos r).ne']
    rw [show -(-L ^ 2 * F r) = L ^ 2 * F r by ring, hF'eq]; field_simp [(hs_pos r).ne']
  have hh_deriv (r : ℝ) : HasDerivAt h (h' r) r :=
    ((((hφ_deriv r).pow 2).div_const 2).fun_sub
      ((hasDerivAt_pow 2 r).const_mul (L ^ 2 * c / 4))).congr_deriv (by dsimp only [h']; ring)
  have hh'_deriv (r : ℝ) : HasDerivAt h' (h'' r) r :=
    (((hφ_deriv r).fun_mul (hφ'_deriv r)).fun_sub
      ((hasDerivAt_id' r).const_mul (L ^ 2 * c / 2))).congr_deriv (by dsimp only [h'']; ring)
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    ((((by fun_prop : Continuous F).arccos.pow 2).div_const 2).sub
      (continuous_const.mul (continuous_pow 2))).continuousOn
  have hconv_h : ConvexOn ℝ (Icc (0 : ℝ) 1) h := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hh_cont
      (fun r _ ↦ (hh_deriv r).hasDerivWithinAt) (fun r _ ↦ (hh'_deriv r).hasDerivWithinAt)
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hφ_le_D : φ r ≤ D := by
      have harc := Real.arccos_le_arccos (hF_ge_cosD (Ioo_subset_Icc_self hr))
      rwa [Real.arccos_cos hD0.le (hD.le.trans (by linarith [Real.pi_pos]))] at harc
    have hφ_in : φ r ∈ Ioo 0 (Real.pi / 2) :=
      ⟨Real.arccos_pos.2 (hF_abs_lt r).2, hφ_le_D.trans_lt hD⟩
    set q : ℝ := φ r * Real.cos (φ r) / Real.sin (φ r)
    have hq_ge : c / 2 ≤ q := by
      rw [hc]; exact strictAntiOn_mul_cos_div_sin.antitoneOn hφ_in ⟨hD0, hD⟩ hφ_le_D
    have hq_eq : φ r * (F r / s r) = q := by dsimp only [q, s]; rw [hcos_φ r]; ring
    rw [show h'' r = L ^ 2 * (q - c / 2) + φ' r ^ 2 * (1 - q) by
      dsimp only [h'']; rw [← mul_assoc, hq_eq]; ring]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hq_ge))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (mul_cos_div_sin_lt_one hφ_in.1 hφ_in.2).le))
  have hconv_val := hconv_h.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 ht.2) ht.1 (by ring)
  rw [show (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t by simp [smul_eq_mul]] at hconv_val
  simp only [smul_eq_mul] at hconv_val; dsimp only [h, φ] at hconv_val
  rw [show F 0 = A by dsimp only [F]; simp,
    show F 1 = A * Real.cos L + B * Real.sin L by dsimp only [F]; simp] at hconv_val
  linarith

private lemma ohta_trig_ineq {D c L a b u t : ℝ} (hD0 : 0 < D) (hD : D < Real.pi / 2)
    (hc : c / 2 = D * Real.cos D / Real.sin D) (hc_le : c ≤ 2) (hL0 : 0 < L) (hLD : L ≤ D)
    (ha0 : 0 ≤ a) (haD : a ≤ D) (hb0 : 0 ≤ b) (hbD : b ≤ D) (hu0 : 0 ≤ u) (huD : u ≤ D)
    (htri1 : |a - b| ≤ L) (htri2 : L ≤ a + b) (ht : t ∈ Icc (0 : ℝ) 1)
    (hcos : Real.sin ((1 - t) * L) * Real.cos a + Real.sin (t * L) * Real.cos b ≤
      Real.sin L * Real.cos u) :
    u ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 - (c / 2) * t * (1 - t) * L ^ 2 := by
  let A : ℝ := Real.cos a
  let B : ℝ := (Real.cos b - Real.cos L * Real.cos a) / Real.sin L
  let F : ℝ → ℝ := fun r ↦ A * Real.cos (r * L) + B * Real.sin (r * L)
  have hL_pi : L < Real.pi := hLD.trans_lt (by linarith [Real.pi_pos])
  have hsinL := Real.sin_pos_of_pos_of_lt_pi hL0 hL_pi
  have hsin_F (r : ℝ) : Real.sin L * F r =
      Real.sin ((1 - r) * L) * Real.cos a + Real.sin (r * L) * Real.cos b := by
    have hs1 : Real.sin ((1 - r) * L) =
        Real.sin L * Real.cos (r * L) - Real.cos L * Real.sin (r * L) := by
      rw [show (1 - r) * L = L - r * L by ring, Real.sin_sub]
    dsimp only [F, A, B]; rw [hs1]; field_simp [hsinL.ne']; ring
  have hD_pi : D ≤ Real.pi := hD.le.trans (by linarith [Real.pi_pos])
  have hAB_le : A ^ 2 + B ^ 2 ≤ 1 := by
    have hLa_D : |L - a| ≤ D := abs_le.2 ⟨by linarith, by linarith⟩
    have hcos_hi : Real.cos b ≤ Real.cos (L - a) := by
      have h := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hLa_D.trans hD_pi⟩
        ⟨hb0, hbD.trans hD_pi⟩ (abs_le.2 ⟨by linarith [(abs_le.1 htri1).2], by linarith⟩)
      rwa [Real.cos_abs] at h
    have hcos_lo : Real.cos (L + a) ≤ Real.cos b :=
      Real.strictAntiOn_cos.antitoneOn ⟨hb0, hbD.trans hD_pi⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith [(abs_le.1 htri1).1])
    rw [Real.cos_sub] at hcos_hi; rw [Real.cos_add] at hcos_lo
    have hsq_diff :
        (Real.cos b - Real.cos L * Real.cos a) ^ 2 ≤ (Real.sin L * Real.sin a) ^ 2 := by
      have hnn := mul_nonneg hsinL.le (Real.sin_nonneg_of_nonneg_of_le_pi ha0 (haD.trans hD_pi))
      nlinarith
    have hB_sq : B ^ 2 ≤ Real.sin a ^ 2 := by
      dsimp only [B]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hsinL)]; linarith
    have hsc := Real.cos_sq_add_sin_sq a; dsimp only [A]; linarith
  have hc_pen : (c / 2) * t * (1 - t) * L ^ 2 ≤ t * (1 - t) * L ^ 2 := by
    have hnn := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg L); nlinarith
  have hFu : F t ≤ Real.cos u := le_of_mul_le_mul_left (by rw [hsin_F t]; exact hcos) hsinL
  have hu_pi : u ≤ Real.pi := huD.trans hD_pi
  have hF1 : F 1 = Real.cos b := by
    have := hsin_F 1; simp only [sub_self, zero_mul, Real.sin_zero, zero_add, one_mul] at this
    exact mul_left_cancel₀ hsinL.ne' this
  rcases eq_or_lt_of_le hAB_le with hAB_eq | hAB_lt
  · have hsin_sq : B ^ 2 = Real.sin a ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq a; dsimp only [A] at hAB_eq; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_sq with hB | hB
    · have hF_eq (r : ℝ) : F r = Real.cos (r * L - a) := by
        dsimp only [F, A]; rw [hB, Real.cos_sub]; ring
      have hb_eq : b = |L - a| := by
        have hcos1 : Real.cos |L - a| = Real.cos b := by
          rw [Real.cos_abs]; simpa [hF_eq 1] using hF1
        exact (Real.strictAntiOn_cos.injOn
          ⟨abs_nonneg _, (abs_le.2 ⟨by linarith, by linarith⟩ : |L - a| ≤ D).trans hD_pi⟩
          ⟨hb0, hbD.trans hD_pi⟩ hcos1).symm
      have hta_D : |t * L - a| ≤ D :=
        abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have hu_le : u ≤ |t * L - a| :=
        (Real.strictAntiOn_cos.le_iff_ge ⟨abs_nonneg _, hta_D.trans hD_pi⟩ ⟨hu0, hu_pi⟩).1
          (by rw [Real.cos_abs, ← hF_eq t]; exact hFu)
      have hu_sq : u ^ 2 ≤ (t * L - a) ^ 2 :=
        (pow_le_pow_left₀ hu0 hu_le 2).trans (by rw [sq_abs])
      have hsq_id : (t * L - a) ^ 2 = (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * L ^ 2 := by
        rw [hb_eq, sq_abs]; ring
      linarith [hc_pen, hu_sq, hsq_id]
    · have hF_eq (r : ℝ) : F r = Real.cos (r * L + a) := by
        dsimp only [F, A]; rw [hB, Real.cos_add]; ring
      have hb_eq : b = L + a :=
        (Real.strictAntiOn_cos.injOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨hb0, hbD.trans hD_pi⟩ (by simpa [hF_eq 1] using hF1)).symm
      have hu_le : u ≤ t * L + a := (Real.strictAntiOn_cos.le_iff_ge
        ⟨by nlinarith [ht.1, hL0.le, ha0], by nlinarith [ht.1, ht.2, Real.pi_pos]⟩
        ⟨hu0, hu_pi⟩).1 (by rw [← hF_eq t]; exact hFu)
      have hu_sq : u ^ 2 ≤ (t * L + a) ^ 2 := pow_le_pow_left₀ hu0 hu_le 2
      have hsq_id : (t * L + a) ^ 2 = (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * L ^ 2 := by
        rw [hb_eq]; ring
      linarith [hc_pen, hu_sq, hsq_id]
  · have hF_ge_cosD {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : Real.cos D ≤ F r := by
      obtain ⟨hsin1, hsin2⟩ := sin_mul_nonneg_of_mem_Icc hL0.le hL_pi.le hr
      have hcos_a := Real.strictAntiOn_cos.antitoneOn ⟨ha0, haD.trans hD_pi⟩ ⟨hD0.le, hD_pi⟩ haD
      have hcos_b := Real.strictAntiOn_cos.antitoneOn ⟨hb0, hbD.trans hD_pi⟩ ⟨hD0.le, hD_pi⟩ hbD
      have h1 := mul_le_mul_of_nonneg_right (sin_le_sin_add_sin hL0.le hL_pi.le hr)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hD⟩).le
      have h2 := add_le_add (mul_le_mul_of_nonneg_left hcos_a hsin1)
        (mul_le_mul_of_nonneg_left hcos_b hsin2)
      exact le_of_mul_le_mul_left (by rw [hsin_F r]; linarith) hsinL
    have hconv := ohta_convex_ineq hD0 hD hc hAB_lt hF_ge_cosD ht
    rw [Real.arccos_cos ha0 (haD.trans hD_pi),
      show A * Real.cos L + B * Real.sin L = Real.cos b by simpa [F] using hF1,
      Real.arccos_cos hb0 (hbD.trans hD_pi)] at hconv
    have hu_le : u ≤ Real.arccos (F t) := by
      have harc := Real.arccos_le_arccos hFu; rwa [Real.arccos_cos hu0 hu_pi] at harc
    exact (pow_le_pow_left₀ hu0 hu_le 2).trans hconv

private lemma dist_sq_le_catKappaConst_of_subspace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) {S : Set X} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (4 * Real.sqrt κ))
    (hbound : ∀ w ∈ S, ∀ z ∈ S, dist w z ≤ 2 * δ)
    {x y z : ↥S} {γ : ℝ → ↥S} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (γ t) ^ (2 : ℝ) ≤
      (1 - t) * dist z x ^ (2 : ℝ) + t * dist z y ^ (2 : ℝ) -
        (catKappaConst κ δ / 2) * t * (1 - t) * dist x y ^ (2 : ℝ) := by
  simp only [Real.rpow_two]
  by_cases hxy : x = y
  · subst hxy; rw [show γ t = x by
      rw [← dist_eq_zero, dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero],
      dist_self, show (1 - t) * dist z x ^ 2 + t * dist z x ^ 2 -
        catKappaConst κ δ / 2 * t * (1 - t) * 0 ^ 2 = dist z x ^ 2 by ring]
  have hs := Real.sqrt_pos.2 hκ
  set D : ℝ := 2 * δ * Real.sqrt κ
  have hc_eq : catKappaConst κ δ / 2 = D * Real.cos D / Real.sin D := by
    rw [catKappaConst_eq_two_mul_cos_div_sin]; dsimp only [D]; ring
  set L : ℝ := Real.sqrt κ * dist x y; set a : ℝ := Real.sqrt κ * dist x z
  set b : ℝ := Real.sqrt κ * dist y z; set u : ℝ := Real.sqrt κ * dist z (γ t)
  have hsub_D {p q : ↥S} : Real.sqrt κ * dist p q ≤ D := by
    rw [Subtype.dist_eq]
    simpa [D, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left (hbound p.1 p.2 q.1 q.2) hs.le
  have htri1 : |a - b| ≤ L := by
    rw [show |a - b| = Real.sqrt κ * |dist x z - dist y z| by
      dsimp only [a, b]; rw [← mul_sub, abs_mul, abs_of_pos hs]]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y z) hs.le
  have htri2 : L ≤ a + b := by
    have h1 : dist x y ≤ dist x z + dist y z := by
      simpa only [dist_comm z y] using dist_triangle x z y
    dsimp only [L, a, b]; linarith [mul_le_mul_of_nonneg_left h1 hs.le]
  have hperim_real :
      dist x.1 y.1 + dist x.1 z.1 + dist y.1 z.1 < 2 * (Real.pi / Real.sqrt κ) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt κ)).1 hδ
    have h6 : 6 * δ < 2 * (Real.pi / Real.sqrt κ) := by
      rw [← mul_div_assoc, lt_div_iff₀ hs]
      linarith [show δ * (4 * Real.sqrt κ) = 4 * (δ * Real.sqrt κ) by ring,
        show 6 * δ * Real.sqrt κ = 6 * (δ * Real.sqrt κ) by ring, Real.pi_pos]
    linarith [hbound x.1 x.2 y.1 y.2, hbound x.1 x.2 z.1 z.2, hbound y.1 y.2 z.1 z.2]
  have hchord := cos_mul_dist_le_of_isCATKappaSpace hκ hcat
    (hγ.comp_isometry isometry_subtype_coe) ((perim_edist_lt_iff_dist_lt hκ).2 hperim_real) ht
  change Real.sin ((1 - t) * L) * Real.cos a + Real.sin (t * L) * Real.cos b ≤
    Real.sin L * Real.cos u at hchord
  have hineq := ohta_trig_ineq (mul_pos (mul_pos two_pos hδ0) hs)
    (two_mul_lt_pi_div_two_sqrt hκ hδ) hc_eq (catKappaConst_lt_two hκ hδ0 hδ).le
    (mul_pos hs (dist_pos.2 hxy)) hsub_D (mul_nonneg hs.le dist_nonneg) hsub_D
    (mul_nonneg hs.le dist_nonneg) hsub_D (mul_nonneg hs.le dist_nonneg) hsub_D
    htri1 htri2 ht hchord
  have hsq (w : ℝ) : (Real.sqrt κ * w) ^ 2 = κ * w ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ.le]
  rw [dist_comm x z, dist_comm y z, hsq, hsq, hsq, hsq] at hineq
  exact le_of_mul_le_mul_left (by linarith) hκ

/-- **Ohta (2007), Proposition 3.1 (closed ball)**: every closed ball $\overline{B}(x_0, \delta)$
of radius $0 < \delta < \pi / (4 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$ space ($\kappa > 0$)
is $2$-uniformly convex with sharp constant `Metric.catKappaConst κ δ`. -/
theorem isPUniformlyConvexSpace_closedBall_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (4 * Real.sqrt κ)) :
    IsPUniformlyConvexSpace 2 (catKappaConst κ δ) ↥(closedBall x₀ δ) :=
  { toIsGeodesicSpace := isGeodesicSpace_closedBall_of_isCATKappaSpace hκ hcat x₀
      (hδ.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by linarith [Real.sqrt_nonneg κ])))
    one_lt_p := one_lt_two
    c_pos := catKappaConst_pos hκ hδ0 hδ
    dist_rpow_le := fun hγ t ht ↦
      dist_sq_le_catKappaConst_of_subspace hκ hcat hδ0 hδ (fun w hw u hu ↦ by
        rw [mem_closedBall'] at hw hu; linarith [dist_triangle w x₀ u, dist_comm w x₀]) hγ ht }

/-- **Ohta (2007), Proposition 3.1 (open ball)**: every open ball $B(x_0, \delta)$ of radius
$0 < \delta < \pi / (4 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$ space ($\kappa > 0$) is
$2$-uniformly convex with sharp constant `Metric.catKappaConst κ δ`. -/
theorem isPUniformlyConvexSpace_ball_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (4 * Real.sqrt κ)) :
    IsPUniformlyConvexSpace 2 (catKappaConst κ δ) ↥(ball x₀ δ) :=
  { toIsGeodesicSpace := isGeodesicSpace_ball_of_isCATKappaSpace hκ hcat x₀
      (hδ.le.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by linarith [Real.sqrt_nonneg κ])))
    one_lt_p := one_lt_two
    c_pos := catKappaConst_pos hκ hδ0 hδ
    dist_rpow_le := fun hγ t ht ↦
      dist_sq_le_catKappaConst_of_subspace hκ hcat hδ0 hδ (fun w hw u hu ↦ by
        rw [mem_ball'] at hw hu; linarith [dist_triangle w x₀ u, dist_comm w x₀]) hγ ht }

/-! ### Section 4: Symmetric Perpendicularity of Small $\mathrm{CAT}(\kappa)$ Spaces
(Kuwae 2014) -/

private lemma dist_target_le_of_perp_at_zero_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) {q a b : X} {γ η : ℝ → X}
    (hγ : TauCeti.IsGeodesicSegment γ q a) (hη : TauCeti.IsGeodesicSegment η q b)
    (hqa : dist q a < Real.pi / (2 * Real.sqrt κ))
    (hqb : dist q b < Real.pi / (2 * Real.sqrt κ))
    (hperp : ∀ v ∈ Ioo (0 : ℝ) 1, dist a q ≤ dist a (η v)) :
    dist b q ≤ dist b a := by
  by_cases ha : a = q
  · subst ha; rw [dist_comm b a]
  by_cases hb : b = q
  · subst hb; rw [dist_self]; exact dist_nonneg
  have hs := Real.sqrt_pos.2 hκ
  set α : ℝ := Real.sqrt κ * dist q a
  set β : ℝ := Real.sqrt κ * dist q b
  have hα0 : 0 < α := mul_pos hs (dist_pos.2 (Ne.symm ha))
  have hβ0 : 0 < β := mul_pos hs (dist_pos.2 (Ne.symm hb))
  have hhalf {w : X} (hw : dist q w < Real.pi / (2 * Real.sqrt κ)) :
      Real.sqrt κ * dist q w < Real.pi / 2 :=
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt κ)).1 hw
    by linarith [show dist q w * (2 * Real.sqrt κ) = 2 * (Real.sqrt κ * dist q w) by ring]
  have hα_half : α < Real.pi / 2 := hhalf hqa
  have hβ_half : β < Real.pi / 2 := hhalf hqb
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hsinβ := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
  have hcosβ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_half⟩
  have hdist_qa := hqa.trans (div_lt_div_of_pos_left Real.pi_pos hs (by linarith))
  have hdist_qb := hqb.trans (div_lt_div_of_pos_left Real.pi_pos hs (by linarith))
  have hsum : dist q a + dist q b < Real.pi / Real.sqrt κ := by
    rw [lt_div_iff₀ hs]; dsimp only [α, β] at hα_half hβ_half; linarith
  have hperim_qab : edist q a + edist q b + edist a b < 2 * catKappaDiameter κ := by
    have htri := dist_triangle a q b; rw [dist_comm a q] at htri
    exact (perim_edist_lt_iff_dist_lt hκ).2 (by linarith)
  have hcos_le : Real.cos (comparisonAngleK κ q a b) ≤ 0 := by
    have hv_bound : ∀ v ∈ Ioo (0 : ℝ) 1, Real.cos (comparisonAngleK κ q a b) ≤
        (Real.cos α / Real.sin α) * (Real.sin (v * β) / (1 + Real.cos (v * β))) := by
      intro v hv; have hvI : v ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hv
      have hang := hcat.2.2 q a b γ η ha hb hγ hη hperim_qab 1 ⟨zero_lt_one, le_rfl⟩
        v ⟨hv.1, hv.2.le⟩
      rw [hγ.target] at hang
      have hcos_ang := Real.strictAntiOn_cos.antitoneOn
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
      have hqv_le : dist q (η v) ≤ dist q b := by
        rw [hη.dist_source_apply hvI]; exact mul_le_of_le_one_left dist_nonneg hv.2.le
      have hperi_qv : dist q a + dist q (η v) + dist a (η v) ≤ 2 * Real.pi / Real.sqrt κ := by
        have htri := dist_triangle a q (η v); rw [dist_comm a q] at htri
        rw [two_mul, add_div]; linarith
      have hlaw := cos_mul_dist_eq_of_comparisonAngleK hκ hdist_qa (hqv_le.trans_lt hdist_qb)
        hperi_qv
      rw [hη.dist_source_apply hvI,
        show Real.sqrt κ * (v * dist q b) = v * β by dsimp only [β]; ring] at hlaw
      have hav_le_pi : Real.sqrt κ * dist a (η v) ≤ Real.pi := by
        have htri := dist_triangle a q (η v); rw [dist_comm a q] at htri
        have hle1 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hqv_le)) hs.le
        have hle2 : Real.sqrt κ * (dist q a + dist q b) = α + β := by dsimp only [α, β]; ring
        linarith
      have hcos_av := Real.strictAntiOn_cos.antitoneOn
        ⟨hα0.le, hα_half.le.trans (by linarith [Real.pi_pos])⟩
        ⟨mul_nonneg hs.le dist_nonneg, hav_le_pi⟩
        (mul_le_mul_of_nonneg_left (by rw [dist_comm q a]; exact hperp v hv) hs.le)
      have hvβ_half : v * β < Real.pi / 2 :=
        (mul_le_of_le_one_left hβ0.le hv.2.le).trans_lt hβ_half
      have hsin_vβ := Real.sin_pos_of_pos_of_lt_pi (mul_pos hv.1 hβ0)
        (hvβ_half.trans (by linarith [Real.pi_pos]))
      have hcos_vβ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [mul_pos hv.1 hβ0, Real.pi_pos], hvβ_half⟩
      have hdiv : Real.cos (comparisonAngleK κ q a (η v)) ≤
          (Real.cos α / Real.sin α) * ((1 - Real.cos (v * β)) / Real.sin (v * β)) := by
        rw [show (Real.cos α / Real.sin α) * ((1 - Real.cos (v * β)) / Real.sin (v * β)) =
          (Real.cos α * (1 - Real.cos (v * β))) / (Real.sin α * Real.sin (v * β)) by ring,
          le_div_iff₀ (mul_pos hsinα hsin_vβ)]
        dsimp only [α] at hlaw ⊢; linarith
      have hid : (1 - Real.cos (v * β)) / Real.sin (v * β) =
          Real.sin (v * β) / (1 + Real.cos (v * β)) := by
        rw [div_eq_div_iff hsin_vβ.ne' (by linarith)]; linarith [Real.sin_sq_add_cos_sq (v * β)]
      rw [hid] at hdiv; exact hcos_ang.trans hdiv
    have htend : Tendsto
        (fun v : ℝ ↦ (Real.cos α / Real.sin α) * (Real.sin (v * β) / (1 + Real.cos (v * β))))
        (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt
          (fun v : ℝ ↦ (Real.cos α / Real.sin α) * (Real.sin (v * β) / (1 + Real.cos (v * β))))
          0 := ContinuousAt.mul continuousAt_const
        ((Real.continuous_sin.continuousAt.comp (continuousAt_id.mul continuousAt_const)).div
          (continuousAt_const.add (Real.continuous_cos.continuousAt.comp
            (continuousAt_id.mul continuousAt_const))) (by simp))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hv_bound)
  have hperi_qab_real : dist q a + dist q b + dist a b ≤ 2 * Real.pi / Real.sqrt κ := by
    rw [mul_div_assoc]; exact ((perim_edist_lt_iff_dist_lt hκ).1 hperim_qab).le
  have hlaw_ab := cos_mul_dist_eq_of_comparisonAngleK hκ hdist_qa hdist_qb hperi_qab_real
  have hcos_ab : Real.cos (Real.sqrt κ * dist a b) ≤ Real.cos β := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsinα.le hsinβ.le) hcos_le
    have h2 := mul_le_of_le_one_left hcosβ.le (Real.cos_le_one α)
    dsimp only [α, β] at h1 h2 ⊢; linarith
  have hab_pi : Real.sqrt κ * dist a b ≤ Real.pi := by
    have htri := dist_triangle a q b; rw [dist_comm a q] at htri
    have h1 : Real.sqrt κ * (dist q a + dist q b) = α + β := by dsimp only [α, β]; ring
    linarith [mul_le_mul_of_nonneg_left htri hs.le]
  have hβ_le : β ≤ Real.sqrt κ * dist a b :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨mul_nonneg hs.le dist_nonneg, hab_pi⟩
      ⟨hβ0.le, hβ_half.le.trans (by linarith [Real.pi_pos])⟩).1 hcos_ab
  rw [dist_comm b q, dist_comm b a]; exact (mul_le_mul_iff_right₀ hs).1 hβ_le

private lemma isPerpAt_symm_of_isCATKappaSpace_of_dist_lt {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) {γ η : ℝ → X} {x₁ y₁ x₂ y₂ q : X}
    (hγ : TauCeti.IsGeodesicSegment γ x₁ y₁) (hη : TauCeti.IsGeodesicSegment η x₂ y₂)
    (hd1 : dist x₁ y₁ < Real.pi / (2 * Real.sqrt κ))
    (hd2 : dist x₂ y₂ < Real.pi / (2 * Real.sqrt κ))
    (hperp : IsPerpAt γ η q) : IsPerpAt η γ q := by
  rcases isPerpAt_iff.1 hperp with ⟨⟨s₀, hs₀, hγs₀⟩, ⟨t₀, ht₀, hηt₀⟩, hdist⟩
  rw [isPerpAt_iff]; refine ⟨⟨t₀, ht₀, hηt₀⟩, ⟨s₀, hs₀, hγs₀⟩, fun t ht s hs ↦ ?_⟩
  let γ' : ℝ → X := fun u ↦ γ (AffineMap.lineMap s₀ s u)
  let η' : ℝ → X := fun v ↦ η (AffineMap.lineMap t₀ t v)
  have hγ' : TauCeti.IsGeodesicSegment γ' q (γ s) := by
    simpa only [hγs₀] using hγ.comp_lineMap hs₀ hs
  have hη' : TauCeti.IsGeodesicSegment η' q (η t) := by
    simpa only [hηt₀] using hη.comp_lineMap ht₀ ht
  have hline_mem {a b r : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (hr : r ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap a b r ∈ Icc (0 : ℝ) 1 := by
    rw [AffineMap.lineMap_apply_ring']
    have h1r := sub_nonneg.2 hr.2; have h1a := sub_nonneg.2 ha.2; have h1b := sub_nonneg.2 hb.2
    constructor <;> nlinarith [hr.1, ha.1, hb.1]
  have habs_le {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) : |u - v| ≤ 1 :=
    abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hd_γ : dist q (γ s) < Real.pi / (2 * Real.sqrt κ) := by
    rw [← hγs₀, hγ.dist_eq s₀ hs₀ s hs]
    exact (mul_le_of_le_one_left dist_nonneg (habs_le hs₀ hs)).trans_lt hd1
  have hd_η : dist q (η t) < Real.pi / (2 * Real.sqrt κ) := by
    rw [← hηt₀, hη.dist_eq t₀ ht₀ t ht]
    exact (mul_le_of_le_one_left dist_nonneg (habs_le ht₀ ht)).trans_lt hd2
  have hperp' : ∀ v ∈ Ioo (0 : ℝ) 1, dist (γ s) q ≤ dist (γ s) (η' v) := fun v hv ↦ by
    simpa only [γ', AffineMap.lineMap_apply_one] using
      hdist s hs _ (hline_mem ht₀ ht (Ioo_subset_Icc_self hv))
  simpa only [γ', η', AffineMap.lineMap_apply_one] using
    dist_target_le_of_perp_at_zero_of_isCATKappaSpace hκ hcat hγ' hη' hd_γ hd_η hperp'

/-- **Kuwae (2014), Theorem 2.11 (diameter-bounded space)**: every $\mathrm{CAT}(\kappa)$ space
($\kappa > 0$) whose diameter satisfies $d(x, y) < \pi / (2 \sqrt{\kappa})$ for all $x, y$ is
symmetric perpendicular. -/
theorem isSymmetricPerp_of_isCATKappaSpace_of_dist_lt {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X)
    (hdiam : ∀ x y : X, dist x y < Real.pi / (2 * Real.sqrt κ)) : IsSymmetricPerp X where
  symm_perp {_ _ x₁ y₁ x₂ y₂ _} hγ hη hperp :=
    isPerpAt_symm_of_isCATKappaSpace_of_dist_lt hκ hcat hγ hη (hdiam x₁ y₁) (hdiam x₂ y₂) hperp

/-- **Kuwae (2014), Theorem 2.11 (closed ball)**: every closed ball $\overline{B}(x_0, \delta)$
of radius $\delta < \pi / (4 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$ space ($\kappa > 0$) is
symmetric perpendicular. -/
theorem isSymmetricPerp_closedBall_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ}
    (hδ : δ < Real.pi / (4 * Real.sqrt κ)) : IsSymmetricPerp ↥(closedBall x₀ δ) := by
  have hδ2 : δ < Real.pi / (2 * Real.sqrt κ) := hδ.trans_le
    (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [Real.sqrt_nonneg κ]))
  refine isSymmetricPerp_of_isCATKappaSpace_of_dist_lt hκ
    (isCATKappaSpace_closedBall hκ hcat x₀ hδ2) fun x y ↦ ?_
  have hx := mem_closedBall'.1 x.2; have hy := mem_closedBall'.1 y.2
  have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt κ)).1 hδ
  have h2δ : 2 * δ < Real.pi / (2 * Real.sqrt κ) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [show δ * (4 * Real.sqrt κ) = 2 * δ * (2 * Real.sqrt κ) by ring]
  change dist x.1 y.1 < Real.pi / (2 * Real.sqrt κ)
  linarith [dist_triangle x.1 x₀ y.1, dist_comm x.1 x₀]

/-- **Kuwae (2014), Theorem 2.11 (open ball)**: every open ball $B(x_0, \delta)$ of radius
$\delta \le \pi / (4 \sqrt{\kappa})$ in a $\mathrm{CAT}(\kappa)$ space ($\kappa > 0$) is
symmetric perpendicular. -/
theorem isSymmetricPerp_ball_of_isCATKappaSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) (x₀ : X) {δ : ℝ}
    (hδ : δ ≤ Real.pi / (4 * Real.sqrt κ)) : IsSymmetricPerp ↥(ball x₀ δ) := by
  refine ⟨fun {γ η x₁ y₁ x₂ y₂ q} hγ hη hperp ↦ ?_⟩
  have h1 := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt κ)).1 hδ
  have h2δ : 2 * δ ≤ Real.pi / (2 * Real.sqrt κ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show δ * (4 * Real.sqrt κ) = 2 * δ * (2 * Real.sqrt κ) by ring]
  have hbd (u v : ↥(ball x₀ δ)) : dist u.1 v.1 < Real.pi / (2 * Real.sqrt κ) := by
    have hu := mem_ball'.1 u.2; have hv := mem_ball'.1 v.2
    linarith [dist_triangle u.1 x₀ v.1, dist_comm u.1 x₀]
  rcases isPerpAt_iff.1 hperp with ⟨⟨s₀, hs₀, hγs₀⟩, ⟨t₀, ht₀, hηt₀⟩, hdist⟩
  have hsymmX := isPerpAt_symm_of_isCATKappaSpace_of_dist_lt hκ hcat
    (hγ.comp_isometry isometry_subtype_coe) (hη.comp_isometry isometry_subtype_coe)
    (hbd x₁ y₁) (hbd x₂ y₂)
    (isPerpAt_iff.2 ⟨⟨s₀, hs₀, congrArg Subtype.val hγs₀⟩,
      ⟨t₀, ht₀, congrArg Subtype.val hηt₀⟩, hdist⟩)
  exact isPerpAt_iff.2 ⟨⟨t₀, ht₀, hηt₀⟩, ⟨s₀, hs₀, hγs₀⟩, (isPerpAt_iff.1 hsymmX).2.2⟩

/-! ### Section 5: Local Global-vs-Local Proximal Bridge on $\mathrm{CAT}(\kappa)$ Balls -/

private lemma isProperERealFun_restrict {X : Type*} {S : Set X} {f : X → EReal}
    (hprop : IsProperERealFun f) {y : X} (hy : IsMinOn f univ y) (hyS : y ∈ S) :
    IsProperERealFun (fun u : ↥S ↦ f u.1) := by
  refine ⟨fun u ↦ hprop.ne_bot u.1, ⟨⟨y, hyS⟩, ?_⟩⟩
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  exact ((hy (mem_univ x₀)).trans_lt hx₀.lt_top).ne

private lemma isGeodesicallyConvexFun_restrict {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {f : X → EReal} (hconv : IsGeodesicallyConvexFun f) :
    IsGeodesicallyConvexFun (fun u : ↥S ↦ f u.1) := fun _ _ _ hγ t ht ↦
  hconv (hγ.comp_isometry isometry_subtype_coe) t ht

private lemma pProx_closedBall_spec {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) {X : Type*}
    [MetricSpace X] (hcat : IsCATKappaSpace κ X) {f : X → EReal}
    {y : X} (hy : IsMinOn f univ y) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (8 * Real.sqrt κ)) {x : X} (hx : x ∈ closedBall y δ)
    [CompleteSpace ↥(closedBall y (2 * δ))]
    [IsPUniformlyConvexSpace 2 (catKappaConst κ (2 * δ)) ↥(closedBall y (2 * δ))]
    (hprop₂ : IsProperERealFun (fun u : ↥(closedBall y (2 * δ)) ↦ f u.1))
    (hlsc₂ : LowerSemicontinuous (fun u : ↥(closedBall y (2 * δ)) ↦ f u.1))
    (hconv₂ : IsGeodesicallyConvexFun (fun u : ↥(closedBall y (2 * δ)) ↦ f u.1)) :
    let z₂ := pProx (p := 2) (c := catKappaConst κ (2 * δ)) hlam hprop₂ hlsc₂ hconv₂
      ⟨x, closedBall_subset_closedBall (by linarith) hx⟩
    IsPProximalPt 2 lam f x z₂.1 ∧
      dist z₂.1 y ^ 2 + (catKappaConst κ (2 * δ) / 2) * dist x z₂.1 ^ 2 ≤ dist x y ^ 2 := by
  intro z₂
  let f₂ : ↥(closedBall y (2 * δ)) → EReal := fun u ↦ f u.1
  let x₂ : ↥(closedBall y (2 * δ)) := ⟨x, closedBall_subset_closedBall (by linarith) hx⟩
  have _ := isSymmetricPerp_closedBall_of_isCATKappaSpace hκ hcat y
    (two_mul_lt_pi_div_four_sqrt hκ hδ)
  have hz_prox :=
    isPProximalPt_pProx (p := 2) (c := catKappaConst κ (2 * δ)) hlam hprop₂ hlsc₂ hconv₂ x₂
  set α : ℝ := 2 * lam ^ ((2 : ℝ) - 1)
  have hα : 0 < α := mul_pos two_pos (Real.rpow_pos_of_pos hlam _)
  have hglobal : IsPProximalPt 2 lam f x z₂.1 := fun u ↦ by
    by_cases hu : u ∈ closedBall y (2 * δ)
    · exact hz_prox ⟨u, hu⟩
    · have hxy_le := mem_closedBall.1 hx
      have hyu_gt : 2 * δ < dist u y := not_le.1 ((not_congr mem_closedBall).1 hu)
      have hxu_gt : dist x y < dist x u := by
        have htri := dist_triangle u x y; rw [dist_comm u x] at htri; linarith
      have hpen : ((dist x y ^ (2 : ℝ) / α : ℝ) : EReal) ≤
          ((dist x u ^ (2 : ℝ) / α : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, Real.rpow_two, Real.rpow_two]
        exact div_le_div_of_nonneg_right (by nlinarith [dist_nonneg (x := x) (y := y)]) hα.le
      exact (hz_prox ⟨y, mem_closedBall_self (by positivity)⟩).trans
        (add_le_add (hy (mem_univ u)) hpen)
  let y₂ : ↥(closedBall y (2 * δ)) := ⟨y, mem_closedBall_self (by positivity)⟩
  let C : Set ↥(closedBall y (2 * δ)) := {u | f₂ u ≤ f₂ z₂}
  have hz₂_top : f₂ z₂ ≠ ⊤ :=
    apply_pProx_ne_top (p := 2) (c := catKappaConst κ (2 * δ)) hlam hprop₂ hlsc₂ hconv₂ x₂
  have hfz : f₂ z₂ = ((f₂ z₂).toReal : EReal) :=
    (EReal.coe_toReal hz₂_top (hprop₂.ne_bot z₂)).symm
  have hval {u : ↥(closedBall y (2 * δ))} (hu : u ∈ C) :
      f₂ u = ((f₂ u).toReal : EReal) ∧ (f₂ u).toReal ≤ (f₂ z₂).toReal := by
    have hu_le : f₂ u ≤ f₂ z₂ := hu
    have hfu : f₂ u = ((f₂ u).toReal : EReal) :=
      (EReal.coe_toReal (hu_le.trans_lt hz₂_top.lt_top).ne (hprop₂.ne_bot u)).symm
    refine ⟨hfu, ?_⟩; rwa [hfu, hfz, EReal.coe_le_coe_iff] at hu_le
  have hy₂_mem : y₂ ∈ C := hy (mem_univ z₂.1)
  have hC_closed : IsClosed C := lowerSemicontinuous_iff_isClosed_preimage.1 hlsc₂ (f₂ z₂)
  have hC_conv : IsGeodesicallyConvex C := by
    rw [isGeodesicallyConvex_iff]; intro σ u v hσ hu hv t ht; change f₂ (σ t) ≤ f₂ z₂
    obtain ⟨hfu, _⟩ := hval hu; obtain ⟨hfv, _⟩ := hval hv
    have hlin : (1 - t) * (f₂ u).toReal + t * (f₂ v).toReal ≤ (f₂ z₂).toReal := by
      nlinarith [sub_nonneg.2 ht.2, ht.1]
    have hle : f₂ (σ t) ≤ ↑(1 - t) * f₂ u + ↑t * f₂ v := hconv₂ hσ t ht
    rw [hfu, hfv, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hle
    exact hle.trans (hfz ▸ EReal.coe_le_coe_iff.2 hlin)
  have hz₂_min : ∀ u ∈ C, dist x₂ z₂ ≤ dist x₂ u := fun u hu ↦ by
    have hpu := hz_prox u; obtain ⟨hfu, _⟩ := hval hu
    change f₂ z₂ + _ ≤ f₂ u + _ at hpu
    rw [hfu, hfz, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpu
    have hsq : dist x₂ z₂ ^ 2 ≤ dist x₂ u ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_two]
      exact (div_le_div_iff_of_pos_right hα).1 (by dsimp only [α] at hpu ⊢; linarith)
    nlinarith [dist_nonneg (x := x₂) (y := z₂), dist_nonneg (x := x₂) (y := u)]
  have hz₂_eq_proj := eq_pUniformProj_of_dist_le (p := 2) (c := catKappaConst κ (2 * δ))
    ⟨y₂, hy₂_mem⟩ hC_closed hC_conv (show f₂ z₂ ≤ f₂ z₂ from le_rfl) hz₂_min
  have hproj := dist_pUniformProj_rpow_add_le (p := 2) (c := catKappaConst κ (2 * δ))
    ⟨y₂, hy₂_mem⟩ hC_closed hC_conv x₂ hy₂_mem
  rw [← hz₂_eq_proj, Real.rpow_two, Real.rpow_two, Real.rpow_two] at hproj
  exact ⟨hglobal, hproj⟩

private lemma mem_closedBall_two_mul_of_isPProximalPt {lam : ℝ} (hlam : 0 < lam) {X : Type*}
    [MetricSpace X] {f : X → EReal} (hprop : IsProperERealFun f) {y : X} (hy : IsMinOn f univ y)
    {δ : ℝ} {x w : X} (hx : x ∈ closedBall y δ) (hw : IsPProximalPt 2 lam f x w) :
    w ∈ closedBall y (2 * δ) := by
  set α : ℝ := 2 * lam ^ ((2 : ℝ) - 1)
  have hα : 0 < α := mul_pos two_pos (Real.rpow_pos_of_pos hlam _)
  have hwy := hw y; obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have hy_top : f y ≠ ⊤ := ((hy (mem_univ x₀)).trans_lt hx₀.lt_top).ne
  have hw_top : f w ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_coe] at hwy
    exact EReal.add_ne_top hy_top (EReal.coe_ne_top _) (top_le_iff.1 hwy)
  have hfy : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hy_top (hprop.ne_bot y)).symm
  have hfw : f w = ((f w).toReal : EReal) := (EReal.coe_toReal hw_top (hprop.ne_bot w)).symm
  have hry_le : (f y).toReal ≤ (f w).toReal := by
    have hle : f y ≤ f w := hy (mem_univ w); rwa [hfy, hfw, EReal.coe_le_coe_iff] at hle
  rw [hfy, hfw, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hwy
  have hsq : dist x w ^ 2 ≤ dist x y ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_two]
    exact (div_le_div_iff_of_pos_right hα).1 (by dsimp only [α] at hwy ⊢; linarith)
  have hxw : dist x w ≤ dist x y :=
    by nlinarith [dist_nonneg (x := x) (y := w), dist_nonneg (x := x) (y := y)]
  rw [mem_closedBall] at hx ⊢; linarith [dist_triangle w x y, dist_comm w x]

/-- Identification of any global $2$-proximal point near a global minimizer $y$ with
`Metric.pProx` on the $2$-uniformly convex closed ball `closedBall y (2 * δ)`. -/
theorem eq_pProx_closedBall_of_isPProximalPt {κ lam : ℝ} (hlam : 0 < lam) {X : Type*}
    [MetricSpace X] {f : X → EReal} (hprop : IsProperERealFun f) {y : X}
    (hy : IsMinOn f univ y) {δ : ℝ} {x z : X} (hx : x ∈ closedBall y δ)
    (hz : IsPProximalPt 2 lam f x z)
    [CompleteSpace ↥(closedBall y (2 * δ))]
    [IsPUniformlyConvexSpace 2 (catKappaConst κ (2 * δ)) ↥(closedBall y (2 * δ))]
    (hprop₂ : IsProperERealFun (fun u : ↥(closedBall y (2 * δ)) ↦ f u.1))
    (hlsc₂ : LowerSemicontinuous (fun u : ↥(closedBall y (2 * δ)) ↦ f u.1))
    (hconv₂ : IsGeodesicallyConvexFun (fun u : ↥(closedBall y (2 * δ)) ↦ f u.1)) :
    (pProx (p := 2) (c := catKappaConst κ (2 * δ)) hlam hprop₂ hlsc₂ hconv₂
      ⟨x, closedBall_subset_closedBall
        (by linarith [dist_nonneg.trans (mem_closedBall.1 hx)]) hx⟩).1 = z := by
  have hz₂ : IsPProximalPt 2 lam (fun u : ↥(closedBall y (2 * δ)) ↦ f u.1)
      ⟨x, closedBall_subset_closedBall
        (by linarith [dist_nonneg.trans (mem_closedBall.1 hx)]) hx⟩
      ⟨z, mem_closedBall_two_mul_of_isPProximalPt hlam hprop hy hx hz⟩ :=
    isPProximalPt_iff.2 fun u ↦ hz u.1
  exact congrArg Subtype.val (eq_pProx_of_isPProximalPt (p := 2) (c := catKappaConst κ (2 * δ))
    hlam hprop₂ hlsc₂ hconv₂ hz₂).symm

private lemma catKappa_closedBall_prox_core {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    {X : Type*} [MetricSpace X] (hcat : IsCATKappaSpace κ X) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {y : X} (hy : IsMinOn f univ y) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (8 * Real.sqrt κ)) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ closedBall y δ) (hx₂ : x₂ ∈ closedBall y δ) :
    (∃! z : X, IsPProximalPt 2 lam f x₁ z) ∧
      (∀ z, IsPProximalPt 2 lam f x₁ z →
        dist z y ^ 2 + (catKappaConst κ (2 * δ) / 2) * dist x₁ z ^ 2 ≤ dist x₁ y ^ 2) ∧
      (∀ z₁ z₂, IsPProximalPt 2 lam f x₁ z₁ → IsPProximalPt 2 lam f x₂ z₂ →
        dist z₁ z₂ ^ 2 ≤ (1 / catKappaConst κ (2 * δ)) *
          (dist z₁ x₂ ^ 2 + dist x₁ z₂ ^ 2 - dist x₁ z₁ ^ 2 - dist x₂ z₂ ^ 2)) := by
  have _ : CompleteSpace X := hcat.1
  have _ : CompleteSpace ↥(closedBall y (2 * δ)) :=
    completeSpace_coe_iff_isComplete.2 isClosed_closedBall.isComplete
  have _ := isPUniformlyConvexSpace_closedBall_of_isCATKappaSpace hκ hcat y (by positivity)
    (two_mul_lt_pi_div_four_sqrt hκ hδ)
  have hprop₂ := isProperERealFun_restrict (S := closedBall y (2 * δ)) hprop hy
    (mem_closedBall_self (by positivity))
  have hlsc₂ := hlsc.comp (continuous_subtype_val (p := (· ∈ closedBall y (2 * δ))))
  have hconv₂ := isGeodesicallyConvexFun_restrict (S := closedBall y (2 * δ)) hconv
  have hspec := pProx_closedBall_spec hκ hlam hcat hy hδ0 hδ hx₁ hprop₂ hlsc₂ hconv₂
  refine ⟨⟨_, hspec.1, fun w hw ↦
      (eq_pProx_closedBall_of_isPProximalPt hlam hprop hy hx₁ hw hprop₂ hlsc₂ hconv₂).symm⟩,
    fun z hz ↦ ?_, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · have hineq := hspec.2
    rwa [eq_pProx_closedBall_of_isPProximalPt (κ := κ) hlam hprop hy hx₁ hz hprop₂ hlsc₂ hconv₂]
      at hineq
  · have heq₁ :=
      eq_pProx_closedBall_of_isPProximalPt (κ := κ) hlam hprop hy hx₁ hz₁ hprop₂ hlsc₂ hconv₂
    have heq₂ :=
      eq_pProx_closedBall_of_isPProximalPt (κ := κ) hlam hprop hy hx₂ hz₂ hprop₂ hlsc₂ hconv₂
    have h4 := dist_pProx_rpow_le (p := 2) (c := catKappaConst κ (2 * δ)) hlam hprop₂ hlsc₂
      hconv₂ ⟨x₁, closedBall_subset_closedBall (by linarith) hx₁⟩
      ⟨x₂, closedBall_subset_closedBall (by linarith) hx₂⟩
    simp only [Real.rpow_two, Subtype.dist_eq] at h4; rwa [heq₁, heq₂] at h4

/-- Local-to-global proximal existence and uniqueness on small $\mathrm{CAT}(\kappa)$ balls:
if $y$ is a global minimizer of a proper, lower semicontinuous, geodesically convex functional $f$
on a $\mathrm{CAT}(\kappa)$ space ($\kappa > 0$) and $x \in \overline{B}(y, \delta)$ with
$0 < \delta < \pi / (8 \sqrt{\kappa})$, then $f$ admits a unique global $2$-proximal point at
$x$ for any $\lambda > 0$. -/
theorem existsUnique_isPProximalPt_of_isCATKappaSpace {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    {X : Type*} [MetricSpace X] (hcat : IsCATKappaSpace κ X) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {y : X} (hy : IsMinOn f univ y) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (8 * Real.sqrt κ)) {x : X} (hx : x ∈ closedBall y δ) :
    ∃! z : X, IsPProximalPt 2 lam f x z :=
  (catKappa_closedBall_prox_core hκ hlam hcat hprop hlsc hconv hy hδ0 hδ hx hx).1

/-- Quadratic monotonicity / contraction inequality around the global minimizer $y$ for any
global $2$-proximal point $z$ of $f$ at $x \in \overline{B}(y, \delta)$:
$d(z, y)^2 + \frac{C(\kappa, 2\delta)}{2} d(x, z)^2 \le d(x, y)^2$. -/
theorem dist_sq_add_le_of_isPProximalPt_of_isCATKappaSpace {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : 0 < lam) {X : Type*} [MetricSpace X] (hcat : IsCATKappaSpace κ X) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {y : X} (hy : IsMinOn f univ y) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (8 * Real.sqrt κ)) {x z : X} (hx : x ∈ closedBall y δ)
    (hz : IsPProximalPt 2 lam f x z) :
    dist z y ^ 2 + (catKappaConst κ (2 * δ) / 2) * dist x z ^ 2 ≤ dist x y ^ 2 :=
  (catKappa_closedBall_prox_core hκ hlam hcat hprop hlsc hconv hy hδ0 hδ hx hx).2.1 z hz

/-- Closed-ball invariance of global $2$-proximal points: if $x \in \overline{B}(y, \delta)$ with
$y$ a global minimizer of $f$ and $0 < \delta < \pi / (8 \sqrt{\kappa})$, then the unique global
$2$-proximal point $z$ also lies in $\overline{B}(y, \delta)$. -/
theorem mem_closedBall_of_isPProximalPt_of_isCATKappaSpace {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : 0 < lam) {X : Type*} [MetricSpace X] (hcat : IsCATKappaSpace κ X) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {y : X} (hy : IsMinOn f univ y) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (8 * Real.sqrt κ)) {x z : X} (hx : x ∈ closedBall y δ)
    (hz : IsPProximalPt 2 lam f x z) : z ∈ closedBall y δ := by
  have hc0 := catKappaConst_pos hκ (by positivity : 0 < 2 * δ) (two_mul_lt_pi_div_four_sqrt hκ hδ)
  have hineq := dist_sq_add_le_of_isPProximalPt_of_isCATKappaSpace hκ hlam hcat hprop hlsc hconv
    hy hδ0 hδ hx hz
  have hle : dist z y ≤ dist x y := by
    nlinarith [mul_nonneg (div_nonneg hc0.le zero_le_two) (sq_nonneg (dist x z)),
      dist_nonneg (x := z) (y := y), dist_nonneg (x := x) (y := y)]
  rw [mem_closedBall] at hx ⊢; exact hle.trans hx

/-- Local four-point variational inequality for global $2$-proximal points in a
$\mathrm{CAT}(\kappa)$ space ($\kappa > 0$) on a ball $\overline{B}(y, \delta)$ around a global
minimizer $y$ with $0 < \delta < \pi / (8 \sqrt{\kappa})$:
$d(z_1, z_2)^2 \le \frac{1}{C(\kappa, 2\delta)} \bigl( d(z_1, x_2)^2 + d(x_1, z_2)^2 -
d(x_1, z_1)^2 - d(x_2, z_2)^2 \bigr)$. -/
theorem dist_sq_le_of_isPProximalPt_of_isCATKappaSpace {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    {X : Type*} [MetricSpace X] (hcat : IsCATKappaSpace κ X) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {y : X} (hy : IsMinOn f univ y) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / (8 * Real.sqrt κ)) {x₁ x₂ z₁ z₂ : X}
    (hx₁ : x₁ ∈ closedBall y δ) (hx₂ : x₂ ∈ closedBall y δ)
    (hz₁ : IsPProximalPt 2 lam f x₁ z₁) (hz₂ : IsPProximalPt 2 lam f x₂ z₂) :
    dist z₁ z₂ ^ 2 ≤
      (1 / catKappaConst κ (2 * δ)) *
        (dist z₁ x₂ ^ 2 + dist x₁ z₂ ^ 2 - dist x₁ z₁ ^ 2 - dist x₂ z₂ ^ 2) :=
  (catKappa_closedBall_prox_core hκ hlam hcat hprop hlsc hconv hy hδ0 hδ hx₁ hx₂).2.2
    z₁ z₂ hz₁ hz₂

/-! ### Section 6: Positive and Negative Witnesses -/

/-- Exact positive evaluation of `Metric.catKappaConst` at $\kappa = 1$, $\delta = \pi / 8$:
$C(1, \pi / 8) = \pi / 2 \in (0, 2)$. -/
theorem catKappaConst_one_pi_div_eight : catKappaConst 1 (Real.pi / 8) = Real.pi / 2 := by
  rw [catKappaConst_def, Real.sqrt_one, mul_one]
  rw [show Real.pi / 2 - 2 * (Real.pi / 8) * 1 = Real.pi / 4 by ring, Real.tan_pi_div_four]; ring

/-- Positive witness on $\mathbb{R}$ viewed as a $\mathrm{CAT}(1)$ space: the closed interval
$\overline{B}(0, \pi / 8) \subseteq \mathbb{R}$ is $2$-uniformly convex with constant
$\pi / 2$. -/
theorem isPUniformlyConvexSpace_closedBall_real_one :
    IsPUniformlyConvexSpace 2 (Real.pi / 2) ↥(closedBall (0 : ℝ) (Real.pi / 8)) := by
  have h := isPUniformlyConvexSpace_closedBall_of_isCATKappaSpace one_pos (isCATKappaSpace_real 1)
    (0 : ℝ) (δ := Real.pi / 8) (by positivity [Real.pi_pos])
    (by rw [Real.sqrt_one, mul_one]; linarith [Real.pi_pos])
  rwa [catKappaConst_one_pi_div_eight] at h

/-- Positive witness on $\mathbb{R}$: the closed ball
$\overline{B}(0, \pi / 8) \subseteq \mathbb{R}$ is symmetric perpendicular. -/
theorem isSymmetricPerp_closedBall_real_one :
    IsSymmetricPerp ↥(closedBall (0 : ℝ) (Real.pi / 8)) :=
  isSymmetricPerp_closedBall_of_isCATKappaSpace one_pos (isCATKappaSpace_real 1) (0 : ℝ)
    (δ := Real.pi / 8) (by rw [Real.sqrt_one, mul_one]; linarith [Real.pi_pos])

private lemma sphereSpace_dist_eq (u v : SpaceForm.SphereSpace 1 1) :
    dist u v = Real.arccos ⟪(u.val : EuclideanSpace ℝ (Fin 2)), v.val⟫ := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one]

private noncomputable def circleGeodesicVec (u v : EuclideanSpace ℝ (Fin 2)) (α t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.cos (t * α) • u + Real.sin (t * α) • v

private lemma circleGeodesicVec_inner {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (huv₁ : ⟪u₁, v₂⟫ = 0) (huv₂ : ⟪v₁, u₂⟫ = 0) (s t α β : ℝ) :
    ⟪circleGeodesicVec u₁ v₁ α s, circleGeodesicVec u₂ v₂ β t⟫ =
      Real.cos (s * α) * Real.cos (t * β) * ⟪u₁, u₂⟫ +
        Real.sin (s * α) * Real.sin (t * β) * ⟪v₁, v₂⟫ := by
  simp only [circleGeodesicVec, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, huv₁, huv₂, mul_zero, add_zero, zero_add]
  ring

private lemma circleGeodesicVec_norm {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (α t : ℝ) : ‖circleGeodesicVec u v α t‖ = 1 := by
  have hsq : ‖circleGeodesicVec u v α t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, circleGeodesicVec_inner huv (by rw [real_inner_comm, huv]),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, one_pow, mul_one, mul_one,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

private noncomputable def circlePt {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (α t : ℝ) : SpaceForm.SphereSpace 1 1 :=
  ⟨⟨circleGeodesicVec u v α t, mem_sphere_zero_iff_norm.2 (circleGeodesicVec_norm hu hv huv α t)⟩⟩

private lemma circleGeodesic_isGeodesicSegment {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (α : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ Real.pi) :
    TauCeti.IsGeodesicSegment (circlePt hu hv huv α) (circlePt hu hv huv α 0)
      (circlePt hu hv huv α 1) := by
  have hinner (s t : ℝ) :
      ⟪(circlePt hu hv huv α s).val.1, (circlePt hu hv huv α t).val.1⟫ =
        Real.cos ((s - t) * α) := by
    change ⟪circleGeodesicVec u v α s, circleGeodesicVec u v α t⟫ = Real.cos ((s - t) * α)
    rw [circleGeodesicVec_inner huv (by rw [real_inner_comm, huv]), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu, hv, one_pow, mul_one, mul_one, ← Real.cos_sub, sub_mul]
  have hdist (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (circlePt hu hv huv α s) (circlePt hu hv huv α t) = |s - t| * α := by
    rw [sphereSpace_dist_eq, hinner s t, ← Real.cos_abs ((s - t) * α), abs_mul, abs_of_nonneg hα0]
    have habs : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    exact Real.arccos_cos (mul_nonneg (abs_nonneg _) hα0)
      ((mul_le_of_le_one_left hα0 habs).trans hα)
  refine ⟨rfl, rfl, fun s hs t ht ↦ ?_⟩
  rw [hdist s t hs ht, hdist 0 1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one),
    zero_sub, abs_neg, abs_one, one_mul]

/-- Sharpness witness for `Metric.isGeodesicallyConvex_closedBall_of_isCATKappaSpace`: on the
unit circle `SpaceForm.SphereSpace 1 1`, the closed ball of radius $\pi / 2$ about the north
pole is not geodesically convex. -/
theorem not_isGeodesicallyConvex_closedBall_sphereSpace_pi_div_two :
    ¬ IsGeodesicallyConvex
      (closedBall (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 1 1)
        (Real.pi / 2)) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖-e₁‖ = 1 := by rw [norm_neg]; simp [e₁]
  have horth : ⟪e₀, -e₁⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  let γ := circlePt he₀ he₁ horth Real.pi
  have hγ := circleGeodesic_isGeodesicSegment he₀ he₁ horth Real.pi Real.pi_pos.le le_rfl
  have hmem (t : ℝ) (hi : ⟪e₁, circleGeodesicVec e₀ (-e₁) Real.pi t⟫ = 0) :
      γ t ∈ closedBall (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 1 1)
        (Real.pi / 2) := by
    rw [mem_closedBall', sphereSpace_dist_eq, SpaceForm.SphereSpace.coe_val_northPole]
    change Real.arccos ⟪e₁, circleGeodesicVec e₀ (-e₁) Real.pi t⟫ ≤ Real.pi / 2
    rw [hi, Real.arccos_zero]
  have h0_mem := hmem 0 (by simp [circleGeodesicVec, e₀, e₁, PiLp.inner_apply])
  have h1_mem := hmem 1 (by simp [circleGeodesicVec, e₀, e₁, PiLp.inner_apply])
  have hhalf := (isGeodesicallyConvex_iff.1 hconv) hγ h0_mem h1_mem (1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [mem_closedBall', sphereSpace_dist_eq, SpaceForm.SphereSpace.coe_val_northPole] at hhalf
  have hi_half : ⟪e₁, (γ (1 / 2)).val.1⟫ = -1 := by
    have h11 : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
    change ⟪e₁, Real.cos (1 / 2 * Real.pi) • e₀ + Real.sin (1 / 2 * Real.pi) • (-e₁)⟫ = -1
    rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, one_smul, zero_add, inner_neg_right, h11]
  change Real.arccos ⟪e₁, (γ (1 / 2)).val.1⟫ ≤ Real.pi / 2 at hhalf
  rw [hi_half, Real.arccos_neg_one] at hhalf; linarith [Real.pi_pos]

/-- Negative witness for Kuwae's small-diameter hypothesis: the full unit circle
`SpaceForm.SphereSpace 1 1` is not symmetric perpendicular. -/
theorem not_isSymmetricPerp_sphereSpace : ¬ IsSymmetricPerp (SpaceForm.SphereSpace 1 1) := by
  intro hsymm
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hneg₀ : ‖-e₀‖ = 1 := by rw [norm_neg]; exact he₀
  have h10 : ⟪e₁, e₀⟫ = 0 := by simp [e₁, e₀, PiLp.inner_apply]
  have h1n0 : ⟪e₁, -e₀⟫ = 0 := by simp [e₁, e₀, PiLp.inner_apply]
  let α : ℝ := Real.pi / 2; let β : ℝ := 7 * Real.pi / 8
  let γ := circlePt he₁ he₀ h10 α; let η := circlePt he₁ hneg₀ h1n0 β
  have hγ := circleGeodesic_isGeodesicSegment he₁ he₀ h10 α (by positivity [Real.pi_pos])
    (by dsimp only [α]; linarith [Real.pi_pos])
  have hη := circleGeodesic_isGeodesicSegment he₁ hneg₀ h1n0 β (by positivity [Real.pi_pos])
    (by dsimp only [β]; linarith [Real.pi_pos])
  let q : SpaceForm.SphereSpace 1 1 := SpaceForm.SphereSpace.northPole
  have hγ0 : γ 0 = q := SpaceForm.SphereSpace.ext <| Subtype.ext <| by
    rw [SpaceForm.SphereSpace.coe_val_northPole]; simp [γ, circlePt, circleGeodesicVec, e₁]
  have hη0 : η 0 = q := SpaceForm.SphereSpace.ext <| Subtype.ext <| by
    rw [SpaceForm.SphereSpace.coe_val_northPole]; simp [η, circlePt, circleGeodesicVec, e₁]
  have hinner_gh (s t : ℝ) : ⟪(γ s).val.1, (η t).val.1⟫ = Real.cos (s * α + t * β) := by
    change ⟪circleGeodesicVec e₁ e₀ α s, circleGeodesicVec e₁ (-e₀) β t⟫ =
      Real.cos (s * α + t * β)
    rw [circleGeodesicVec_inner h1n0 (by rw [real_inner_comm, h10]), real_inner_self_eq_norm_sq,
      he₁, one_pow, mul_one, inner_neg_right, real_inner_self_eq_norm_sq, he₀, one_pow,
      mul_neg_one, Real.cos_add]; ring
  have hperp : IsPerpAt γ η q := by
    rw [isPerpAt_zero hγ0 hη0]; intro s hs t ht
    rw [sphereSpace_dist_eq, sphereSpace_dist_eq,
      show ⟪(γ s).val.1, q.val.1⟫ = Real.cos (s * α) by simpa [hη0] using hinner_gh s 0,
      hinner_gh s t]
    refine Real.arccos_le_arccos ?_
    have hsα0 : 0 ≤ s * α := mul_nonneg hs.1 (by positivity [Real.pi_pos])
    have hsα_half : s * α ≤ Real.pi / 2 := by dsimp only [α]; nlinarith [hs.2, Real.pi_pos]
    have hsα_pi : s * α ≤ Real.pi := hsα_half.trans (by linarith [Real.pi_pos])
    have htβ_le : t * β ≤ 7 * Real.pi / 8 := by dsimp only [β]; nlinarith [ht.2, Real.pi_pos]
    rcases le_total (s * α + t * β) Real.pi with hle | hge
    · exact Real.strictAntiOn_cos.antitoneOn ⟨hsα0, hsα_pi⟩
        ⟨by positivity [ht.1, Real.pi_pos], hle⟩
        (by linarith [mul_nonneg ht.1 (by positivity [Real.pi_pos] : 0 ≤ β)])
    · rw [← Real.cos_two_pi_sub]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hsα0, hsα_pi⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  have hrev := (isPerpAt_zero hη0 hγ0).1 (hsymm.symm_perp hγ hη hperp) 1
    (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
  have h11 : ⟪(η 1).val.1, (γ 1).val.1⟫ = Real.cos (5 * Real.pi / 8) := by
    rw [real_inner_comm, hinner_gh 1 1, ← Real.cos_two_pi_sub]; congr 1; dsimp only [α, β]; ring
  rw [sphereSpace_dist_eq, sphereSpace_dist_eq,
    show ⟪(η 1).val.1, q.val.1⟫ = Real.cos β by
      simpa [hγ0, real_inner_comm] using hinner_gh 0 1, h11] at hrev
  have hcos_lt : Real.cos β < Real.cos (5 * Real.pi / 8) := Real.strictAntiOn_cos
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by positivity [Real.pi_pos], by dsimp only [β]; linarith [Real.pi_pos]⟩
    (by dsimp only [β]; linarith [Real.pi_pos])
  linarith [Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hcos_lt]

/-- Negative witness: the full unit circle `SpaceForm.SphereSpace 1 1` is not $p$-uniformly convex
for any $p, c \in \mathbb{R}$, witnessed by two distinct midpoints of antipodal poles. -/
theorem not_isPUniformlyConvexSpace_sphereSpace (p c : ℝ) :
    ¬ IsPUniformlyConvexSpace p c (SpaceForm.SphereSpace 1 1) := by
  intro hpuc
  let x : SpaceForm.SphereSpace 1 1 := SpaceForm.SphereSpace.northPole
  let m₁ : SpaceForm.SphereSpace 1 1 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hd_xx : dist x (-x) = Real.pi := by
    rw [sphereSpace_dist_eq, SpaceForm.SphereSpace.coe_val_neg, inner_neg_right,
      real_inner_self_eq_norm_sq, x.norm_val]; norm_num
  have hxm1 : ⟪(x.val : EuclideanSpace ℝ (Fin 2)), m₁.val⟫ = 0 := by
    rw [SpaceForm.SphereSpace.coe_val_northPole]; simp [m₁, PiLp.inner_apply]
  have hm1_nx : ⟪(m₁.val : EuclideanSpace ℝ (Fin 2)), (-x).val⟫ = 0 := by
    rw [SpaceForm.SphereSpace.coe_val_neg, inner_neg_right, real_inner_comm, hxm1, neg_zero]
  have hm1 : IsMetricMidpoint x m₁ (-x) := by
    rw [isMetricMidpoint_iff, hd_xx, sphereSpace_dist_eq, sphereSpace_dist_eq, hxm1, hm1_nx,
      Real.arccos_zero]; exact ⟨rfl, rfl⟩
  have hm2 : IsMetricMidpoint x (-m₁) (-x) := by
    rw [isMetricMidpoint_iff, hd_xx, sphereSpace_dist_eq, sphereSpace_dist_eq,
      SpaceForm.SphereSpace.coe_val_neg, inner_neg_right, inner_neg_left, hxm1, hm1_nx, neg_zero,
      Real.arccos_zero]; exact ⟨rfl, rfl⟩
  have h0 := congrArg (fun u : SpaceForm.SphereSpace 1 1 ↦ (u.val : EuclideanSpace ℝ (Fin 2)) 0)
    (hpuc.isMetricMidpoint_subsingleton x (-x) hm1 hm2)
  simp [m₁] at h0; linarith

end Metric

end
