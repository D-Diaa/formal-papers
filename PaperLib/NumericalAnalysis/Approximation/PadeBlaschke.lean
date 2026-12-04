module

public import PaperLib.NumericalAnalysis.Approximation.PadeUnitary

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lower Half-Plane Zeros, Hermite–Bezoutian Criterion, and Blaschke Contraction

Develops the root-localization and complex-analytic contraction theory for conjugate-symmetric
rational polynomial pairs $T / Q$ over $\mathbb{C}$:
1. the lower half-plane zero predicate `Polynomial.AllRootsInLowerHalfPlane` and a
   continuous Hermite–Bezoutian positivity criterion ensuring all zeros of $Q$ satisfy
   $\mathrm{Im}(\zeta) < 0$;
2. closed upper half-plane nonvanishing of $Q(z)$ and its root product when all zeros lie in
   $\mathrm{Im}(\zeta) < 0$;
3. finite Blaschke product factorization for conjugate-symmetric pairs $Q = u\,\overline{T}$ with
   $\|u\| = 1$, giving unconditional real-axis unitarity $\|T(x) / Q(x)\| = 1$, upper half-plane
   maximum-modulus bound $\|T(z) / Q(z)\| \le 1$, strict open upper half-plane contraction for
   $\deg Q \ge 1$, and the boundary-modulus characterization $\|T(z) / Q(z)\| = 1 \iff
   \mathrm{Im}(z) = 0$ on $\mathrm{Im}(z) \ge 0$;
4. normalized reciprocal-root factorization $Q(X) = \prod_{\zeta} (1 - \zeta^{-1} X)$ for
   polynomials with $Q(0) = 1$, together with half-plane sign equivalences for $-\zeta^{-1}$;
5. degree-zero sharpness and the concrete $[1/1]$ Cayley–exponential Padé witness for
   $\exp(2\mathrm{i}z)$.

## Main declarations

* `Polynomial.AllRootsInLowerHalfPlane`, `Polynomial.allRootsInLowerHalfPlane_def`,
  `Polynomial.allRootsInLowerHalfPlane_iff`, `Polynomial.allRootsInLowerHalfPlane_smul_iff`,
  `Polynomial.allRootsInLowerHalfPlane_of_norm_sq_sub_mapConj`: lower half-plane zero-location
  predicate, nonzero scaling invariance, and Hermite–Bezoutian positivity criterion.
* `Polynomial.eval_ne_zero_of_im_nonneg_of_roots_im_neg`,
  `Polynomial.prod_roots_sub_ne_zero_of_im_nonneg`: nonvanishing of $Q(z)$ and
  $\prod_{\zeta \in Q.\mathrm{roots}} (z - \zeta)$ on $\mathrm{Im}(z) \ge 0$.
* `Polynomial.eval_div_eq_blaschke_prod_of_eq_smul_mapConj`,
  `Polynomial.eval_div_eq_blaschke_prod_of_eq_mapConj`,
  `Polynomial.norm_eval_div_eq_one_of_real_of_eq_smul_mapConj`,
  `Polynomial.norm_eval_div_le_one_of_eq_smul_mapConj`,
  `Polynomial.norm_eval_div_lt_one_of_im_pos_of_eq_smul_mapConj`,
  `Polynomial.norm_eval_div_eq_one_iff_im_eq_zero_of_eq_smul_mapConj`,
  `Polynomial.norm_eval_div_le_one_of_eq_mapConj`,
  `Polynomial.norm_eval_div_eq_one_iff_im_eq_zero_of_eq_mapConj`: Blaschke product factorization,
  unconditional real-axis unitarity, closed upper half-plane bound, strict interior contraction,
  and boundary-modulus characterization.
* `Polynomial.eq_prod_one_add_neg_inv_roots_of_eval_zero_eq_one`,
  `Complex.one_add_neg_inv_mul_eq_zero_iff`, `Complex.neg_inv_im_lt_zero_iff`,
  `Complex.pos_neg_inv_re_iff`: normalized reciprocal-root factorization under $Q(0) = 1$ and
  half-plane sign equivalences for $-\zeta^{-1}$.
* `Polynomial.norm_eval_div_eq_one_const_sharpness`, `PowerSeries.cayleyExpTwoI_pade_witness`:
  degree-zero sharpness of strict contraction and the $[1/1]$ Cayley Padé witness for
  $\exp(2\mathrm{i}z)$.
-/

public section

open scoped ComplexOrder Polynomial PowerSeries Topology

/-! ### 1. Lower half-plane zeros and the Hermite–Bezoutian criterion -/

namespace Polynomial

section LowerHalfPlaneRoots

/-- Predicate asserting that every complex root of $Q \in \mathbb{C}[X]$ lies strictly in the
open lower half-plane $\mathrm{Im}(z) < 0$. -/
def AllRootsInLowerHalfPlane (Q : ℂ[X]) : Prop :=
  ∀ z : ℂ, Q.IsRoot z → z.im < 0

theorem allRootsInLowerHalfPlane_def (Q : ℂ[X]) :
    AllRootsInLowerHalfPlane Q = (∀ z : ℂ, Q.IsRoot z → z.im < 0) := by
  rfl

@[simp, grind =]
theorem allRootsInLowerHalfPlane_iff (Q : ℂ[X]) :
    AllRootsInLowerHalfPlane Q ↔ ∀ z : ℂ, Q.IsRoot z → z.im < 0 := Iff.rfl

/-- Scaling by a nonzero complex constant preserves `Polynomial.AllRootsInLowerHalfPlane`. -/
theorem allRootsInLowerHalfPlane_smul_iff {c : ℂ} (hc : c ≠ 0) (Q : ℂ[X]) :
    AllRootsInLowerHalfPlane (c • Q) ↔ AllRootsInLowerHalfPlane Q := by
  simp [allRootsInLowerHalfPlane_iff, IsRoot.def, hc]

/-- **Hermite–Bezoutian positivity criterion for lower half-plane zeros**: if
$Q \in \mathbb{C}[X]$ admits a continuous function $B : \mathbb{C} \to \mathbb{R}$ with
$B(z) > 0$ and $\|Q(z)\|^2 - \|\overline{Q}(z)\|^2 = 2\,\mathrm{Im}(z)\,B(z)$ for all
$z \in \mathbb{C}$, then every root of $Q$ satisfies $\mathrm{Im}(z) < 0$. -/
theorem allRootsInLowerHalfPlane_of_norm_sq_sub_mapConj {Q : ℂ[X]} {B : ℂ → ℝ}
    (hB_cont : Continuous B) (hB_pos : ∀ z : ℂ, 0 < B z)
    (hid : ∀ z : ℂ, ‖Q.eval z‖ ^ 2 - ‖(mapConj Q).eval z‖ ^ 2 = 2 * z.im * B z) :
    AllRootsInLowerHalfPlane Q := by
  rw [allRootsInLowerHalfPlane_iff]
  intro z hz
  rw [IsRoot.def] at hz
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · exact hlt
  · set x : ℝ := z.re
    have hzx : z = (x : ℂ) := Complex.ext rfl (by simp [heq])
    rw [hzx] at hz
    obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hz
    have hmapQ₁ : mapConj Q = (X - C (x : ℂ)) * mapConj Q₁ := by
      conv_lhs => rw [hQ₁]
      rw [mapConj_mul, mapConj_sub, mapConj_X, mapConj_C, Complex.star_def, Complex.conj_ofReal]
    let w : ℝ → ℂ := fun y ↦ (x : ℂ) + Complex.I * (y : ℂ)
    have hw_cont : Continuous w :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    let lhs : ℝ → ℝ := fun y ↦ 2 * B (w y)
    let rhs : ℝ → ℝ :=
      fun y ↦ y * (‖Q₁.eval (w y)‖ ^ 2 - ‖(mapConj Q₁).eval (w y)‖ ^ 2)
    have heq_pos : ∀ y : ℝ, 0 < y → lhs y = rhs y := fun y hy ↦ by
      have hw_im : (w y).im = y := by simp [w]
      have hnorm_wy : ‖w y - (x : ℂ)‖ = y := by
        rw [show w y - (x : ℂ) = Complex.I * (y : ℂ) by simp [w], norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
      have hQe : ‖Q.eval (w y)‖ ^ 2 = y ^ 2 * ‖Q₁.eval (w y)‖ ^ 2 := by
        conv_lhs => rw [hQ₁]
        rw [eval_mul, eval_sub, eval_X, eval_C, norm_mul, hnorm_wy, mul_pow]
      have hTe : ‖(mapConj Q).eval (w y)‖ ^ 2 = y ^ 2 * ‖(mapConj Q₁).eval (w y)‖ ^ 2 := by
        conv_lhs => rw [hmapQ₁]
        rw [eval_mul, eval_sub, eval_X, eval_C, norm_mul, hnorm_wy, mul_pow]
      have hwy := hid (w y)
      rw [hQe, hTe, hw_im] at hwy
      exact mul_left_cancel₀ hy.ne' (by dsimp only [lhs, rhs]; linarith)
    have hlhs_cont : Continuous lhs := continuous_const.mul (hB_cont.comp hw_cont)
    have hrhs_cont : Continuous rhs :=
      continuous_id.mul (((Q₁.continuous.comp hw_cont).norm.pow 2).sub
        (((mapConj Q₁).continuous.comp hw_cont).norm.pow 2))
    have ht_lhs : Filter.Tendsto lhs (𝓝[>] 0) (𝓝 (lhs 0)) :=
      hlhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_rhs : Filter.Tendsto lhs (𝓝[>] 0) (𝓝 (rhs 0)) := by
      refine (hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (heq_pos y hy).symm
    have h0_eq : lhs 0 = rhs 0 := tendsto_nhds_unique ht_lhs ht_rhs
    dsimp only [lhs, rhs] at h0_eq
    rw [show w 0 = (x : ℂ) by simp [w], zero_mul] at h0_eq
    linarith [hB_pos (x : ℂ)]
  · have hid_z := hid z
    rw [hz, norm_zero, zero_pow two_ne_zero, zero_sub] at hid_z
    have hBz : 0 < B z := hB_pos z
    have hpos : 0 < 2 * z.im * B z := by positivity
    linarith [neg_nonpos.mpr (sq_nonneg ‖(mapConj Q).eval z‖)]

/-- If every root of $Q \in \mathbb{C}[X]$ lies in the open lower half-plane
$\mathrm{Im}(\zeta) < 0$, then $Q(z) \neq 0$ for every $z \in \mathbb{C}$ with
$\mathrm{Im}(z) \ge 0$. -/
theorem eval_ne_zero_of_im_nonneg_of_roots_im_neg {Q : ℂ[X]}
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    Q.eval z ≠ 0 :=
  fun h0 ↦ not_lt_of_ge hz (hroots z h0)

/-- Nonvanishing of the root-product denominator $\prod_{\zeta \in Q.\mathrm{roots}} (z - \zeta)$
on the closed upper half-plane $\mathrm{Im}(z) \ge 0$ when every root of $Q$ satisfies
$\mathrm{Im}(\zeta) < 0$. -/
theorem prod_roots_sub_ne_zero_of_im_nonneg {Q : ℂ[X]}
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    (Q.roots.map fun ζ ↦ z - ζ).prod ≠ 0 := by
  intro hprod
  have hQz : Q.eval z = 0 := by
    rw [(IsAlgClosed.splits Q).eval_eq_prod_roots, hprod, mul_zero]
  exact eval_ne_zero_of_im_nonneg_of_roots_im_neg hroots hz hQz

end LowerHalfPlaneRoots

/-! ### 2. Blaschke factorization and upper half-plane contraction -/

section BlaschkeUHP

private lemma multiset_prod_map_div {α : Type*} (s : Multiset α) (f g : α → ℂ) :
    (s.map fun a ↦ f a / g a).prod = (s.map f).prod / (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, div_mul_div_comm]

private lemma multiset_norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_le_one {s : Multiset ℝ} (h0 : ∀ r ∈ s, 0 ≤ r)
    (h1 : ∀ r ∈ s, r ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha0 : 0 ≤ a := h0 a (Multiset.mem_cons_self a s)
    have ha1 : a ≤ 1 := h1 a (Multiset.mem_cons_self a s)
    have hs1 : s.prod ≤ 1 := ih (fun r hr ↦ h0 r (Multiset.mem_cons_of_mem hr))
      (fun r hr ↦ h1 r (Multiset.mem_cons_of_mem hr))
    exact (mul_le_of_le_one_right ha0 hs1).trans ha1

private lemma norm_sq_sub_conj_diff (z ζ : ℂ) :
    ‖z - ζ‖ ^ 2 - ‖z - star ζ‖ ^ 2 = -4 * z.im * ζ.im := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sub_star_div_le_one {z ζ : ℂ} (hz : 0 ≤ z.im) (hζ : ζ.im < 0) :
    ‖(z - star ζ) / (z - ζ)‖ ≤ 1 := by
  have hpos_im : 0 < (z - ζ).im := by simp only [Complex.sub_im]; linarith
  have hne : z - ζ ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hpos_im; exact lt_irrefl 0 hpos_im
  have hsq : ‖z - star ζ‖ ^ 2 ≤ ‖z - ζ‖ ^ 2 := by nlinarith [norm_sq_sub_conj_diff z ζ]
  have hle : ‖z - star ζ‖ ≤ ‖z - ζ‖ := by
    nlinarith [norm_nonneg (z - star ζ), norm_nonneg (z - ζ)]
  rwa [norm_div, div_le_one (norm_pos_iff.mpr hne)]

private lemma norm_sub_star_div_lt_one {z ζ : ℂ} (hz : 0 < z.im) (hζ : ζ.im < 0) :
    ‖(z - star ζ) / (z - ζ)‖ < 1 := by
  have hpos_im : 0 < (z - ζ).im := by simp only [Complex.sub_im]; linarith
  have hne : z - ζ ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hpos_im; exact lt_irrefl 0 hpos_im
  have hsq : ‖z - star ζ‖ ^ 2 < ‖z - ζ‖ ^ 2 := by nlinarith [norm_sq_sub_conj_diff z ζ]
  have hlt : ‖z - star ζ‖ < ‖z - ζ‖ := by
    nlinarith [norm_nonneg (z - star ζ), norm_nonneg (z - ζ)]
  rwa [norm_div, div_lt_one (norm_pos_iff.mpr hne)]

private lemma norm_sub_star_div_eq_one_of_im_zero {z ζ : ℂ} (hz : z.im = 0) (hζ : ζ.im < 0) :
    ‖(z - star ζ) / (z - ζ)‖ = 1 := by
  have hpos_im : 0 < (z - ζ).im := by simp only [Complex.sub_im]; linarith
  have hne : z - ζ ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hpos_im; exact lt_irrefl 0 hpos_im
  have hsq : ‖z - star ζ‖ ^ 2 = ‖z - ζ‖ ^ 2 := by
    have hdiff := norm_sq_sub_conj_diff z ζ; rw [hz] at hdiff; linarith
  have heq : ‖z - star ζ‖ = ‖z - ζ‖ := by
    nlinarith [norm_nonneg (z - star ζ), norm_nonneg (z - ζ)]
  rw [norm_div, heq, div_self (norm_pos_iff.mpr hne).ne']

/-- **Blaschke product factorization** for a conjugate-symmetric polynomial pair: if
$Q = u \cdot \overline{T}$ with $\|u\| = 1$ and $Q \neq 0$, then the leading-coefficient ratio has
unit modulus $\|T_{\mathrm{lead}} / Q_{\mathrm{lead}}\| = 1$ and, for every $z \in \mathbb{C}$,
\[
  \frac{T(z)}{Q(z)}
  = \frac{T_{\mathrm{lead}}}{Q_{\mathrm{lead}}}
    \prod_{\zeta \in Q.\mathrm{roots}} \frac{z - \overline{\zeta}}{z - \zeta}.
\] -/
theorem eval_div_eq_blaschke_prod_of_eq_smul_mapConj {T Q : ℂ[X]} {u : ℂ}
    (hu : ‖u‖ = 1) (hQT : Q = u • mapConj T) (hQ0 : Q ≠ 0) :
    ‖T.leadingCoeff / Q.leadingCoeff‖ = 1 ∧
      ∀ z : ℂ, T.eval z / Q.eval z =
        (T.leadingCoeff / Q.leadingCoeff) *
          (Q.roots.map fun ζ ↦ (z - star ζ) / (z - ζ)).prod := by
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  have hT0 : T ≠ 0 := by
    intro hT
    rw [hT, mapConj_zero, smul_zero] at hQT
    exact hQ0 hQT
  have hlead_Q : Q.leadingCoeff = u * star T.leadingCoeff := by
    rw [hQT, Polynomial.smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mapConj]
  have hnorm_lead : ‖T.leadingCoeff / Q.leadingCoeff‖ = 1 := by
    rw [hlead_Q, norm_div, norm_mul, hu, one_mul, norm_star,
      div_self (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hT0))]
  have hTQ : T = u • mapConj Q := by
    have h1 := congrArg mapConj hQT
    rw [mapConj_smul, mapConj_mapConj] at h1
    calc T = (u * star u) • T := by rw [hu_mul, one_smul]
      _ = u • (star u • T) := by rw [smul_smul]
      _ = u • mapConj Q := by rw [← h1]
  have hQ_split := (IsAlgClosed.splits Q).eq_prod_roots
  have hmap_Q : mapConj Q =
      C (star Q.leadingCoeff) * (Q.roots.map fun ζ ↦ X - C (star ζ)).prod := by
    rw [mapConj_def]
    conv_lhs => rw [hQ_split]
    rw [Polynomial.map_mul, Polynomial.map_C, Complex.star_def,
      Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ ↦ by
      rw [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])
  have hT_split : T = C T.leadingCoeff * (Q.roots.map fun ζ ↦ X - C (star ζ)).prod := by
    conv_lhs => rw [hTQ, Polynomial.smul_eq_C_mul, hmap_Q, ← mul_assoc, ← C_mul]
    congr 2
    rw [hlead_Q, star_mul, star_star]
    linear_combination T.leadingCoeff * hu_mul
  refine ⟨hnorm_lead, fun z ↦ ?_⟩
  have hQe : Q.eval z = Q.leadingCoeff * (Q.roots.map fun ζ ↦ z - ζ).prod :=
    (IsAlgClosed.splits Q).eval_eq_prod_roots z
  have hTe : T.eval z = T.leadingCoeff * (Q.roots.map fun ζ ↦ z - star ζ).prod := by
    conv_lhs => rw [hT_split]
    simp [eval_multiset_prod]
  rw [hTe, hQe, multiset_prod_map_div, mul_div_mul_comm]

/-- Specialization of `Polynomial.eval_div_eq_blaschke_prod_of_eq_smul_mapConj` to $u = 1$
($Q = \overline{T}$). -/
theorem eval_div_eq_blaschke_prod_of_eq_mapConj {T Q : ℂ[X]}
    (hQT : Q = mapConj T) (hQ0 : Q ≠ 0) :
    ‖T.leadingCoeff / Q.leadingCoeff‖ = 1 ∧
      ∀ z : ℂ, T.eval z / Q.eval z =
        (T.leadingCoeff / Q.leadingCoeff) *
          (Q.roots.map fun ζ ↦ (z - star ζ) / (z - ζ)).prod :=
  eval_div_eq_blaschke_prod_of_eq_smul_mapConj norm_one (by rw [one_smul]; exact hQT) hQ0

/-- If $Q = u \cdot \overline{T}$ with $\|u\| = 1$, $Q \neq 0$, and every root of $Q$ has strictly
negative imaginary part, then $Q(x) \neq 0$ and $\|T(x) / Q(x)\| = 1$ unconditionally for every
$x \in \mathbb{R}$. -/
theorem norm_eval_div_eq_one_of_real_of_eq_smul_mapConj {T Q : ℂ[X]} {u : ℂ}
    (hu : ‖u‖ = 1) (hQT : Q = u • mapConj T) (hQ0 : Q ≠ 0)
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) (x : ℝ) :
    Q.eval (x : ℂ) ≠ 0 ∧ ‖T.eval (x : ℂ) / Q.eval (x : ℂ)‖ = 1 := by
  have hx0 : 0 ≤ (x : ℂ).im := by simp
  have hQx : Q.eval (x : ℂ) ≠ 0 := eval_ne_zero_of_im_nonneg_of_roots_im_neg hroots hx0
  obtain ⟨hlead, hblaschke⟩ := eval_div_eq_blaschke_prod_of_eq_smul_mapConj hu hQT hQ0
  refine ⟨hQx, ?_⟩
  rw [hblaschke (x : ℂ), norm_mul, hlead, one_mul, multiset_norm_prod, Multiset.map_map]
  refine Multiset.prod_eq_one fun r hr ↦ ?_
  rw [Multiset.mem_map] at hr
  obtain ⟨ζ, hζ, rfl⟩ := hr
  exact norm_sub_star_div_eq_one_of_im_zero (Complex.ofReal_im x)
    (hroots ζ ((mem_roots hQ0).mp hζ))

/-- **Upper half-plane maximum-modulus bound**: if $Q = u \cdot \overline{T}$ with $\|u\| = 1$,
$Q \neq 0$, and all roots of $Q$ satisfy $\mathrm{Im}(\zeta) < 0$, then
$\|T(z) / Q(z)\| \le 1$ for every $z \in \mathbb{C}$ with $\mathrm{Im}(z) \ge 0$. -/
theorem norm_eval_div_le_one_of_eq_smul_mapConj {T Q : ℂ[X]} {u : ℂ}
    (hu : ‖u‖ = 1) (hQT : Q = u • mapConj T) (hQ0 : Q ≠ 0)
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖T.eval z / Q.eval z‖ ≤ 1 := by
  obtain ⟨hlead, hblaschke⟩ := eval_div_eq_blaschke_prod_of_eq_smul_mapConj hu hQT hQ0
  rw [hblaschke z, norm_mul, hlead, one_mul, multiset_norm_prod, Multiset.map_map]
  refine multiset_prod_le_one (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [Multiset.mem_map] at hr
    obtain ⟨ζ, _, rfl⟩ := hr
    exact norm_nonneg _
  · rw [Multiset.mem_map] at hr
    obtain ⟨ζ, hζ, rfl⟩ := hr
    exact norm_sub_star_div_le_one hz (hroots ζ ((mem_roots hQ0).mp hζ))

/-- **Strict upper half-plane contraction**: if $Q = u \cdot \overline{T}$ with $\|u\| = 1$,
$1 \le \deg Q$, and all roots of $Q$ satisfy $\mathrm{Im}(\zeta) < 0$, then
$\|T(z) / Q(z)\| < 1$ for every $z \in \mathbb{C}$ with $\mathrm{Im}(z) > 0$. -/
theorem norm_eval_div_lt_one_of_im_pos_of_eq_smul_mapConj {T Q : ℂ[X]} {u : ℂ}
    (hu : ‖u‖ = 1) (hQT : Q = u • mapConj T) (hdeg : 1 ≤ Q.natDegree)
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) {z : ℂ} (hz : 0 < z.im) :
    ‖T.eval z / Q.eval z‖ < 1 := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  obtain ⟨hlead, hblaschke⟩ := eval_div_eq_blaschke_prod_of_eq_smul_mapConj hu hQT hQ0
  have hcard : 1 ≤ Q.roots.card := by
    rwa [← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
  have hne_roots : Q.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨ζ₀, hζ₀⟩ := Multiset.exists_mem_of_ne_zero hne_roots
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hζ₀
  rw [hblaschke z, norm_mul, hlead, one_mul, multiset_norm_prod, Multiset.map_map, hs,
    Multiset.map_cons, Multiset.prod_cons]
  have hlt₀ : ‖(z - star ζ₀) / (z - ζ₀)‖ < 1 :=
    norm_sub_star_div_lt_one hz (hroots ζ₀ ((mem_roots hQ0).mp hζ₀))
  have hle_s : (Multiset.map (fun x ↦ ‖(z - star x) / (z - x)‖) s).prod ≤ 1 := by
    refine multiset_prod_le_one (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · obtain ⟨ζ, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _
    · obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hr
      exact norm_sub_star_div_le_one hz.le
        (hroots ζ ((mem_roots hQ0).mp (hs ▸ Multiset.mem_cons_of_mem hζ)))
  exact (mul_le_of_le_one_right (norm_nonneg _) hle_s).trans_lt hlt₀

/-- **Boundary-modulus characterization**: if $Q = u \cdot \overline{T}$ with $\|u\| = 1$,
$1 \le \deg Q$, and all roots of $Q$ satisfy $\mathrm{Im}(\zeta) < 0$, then for every
$z \in \mathbb{C}$ with $\mathrm{Im}(z) \ge 0$, we have
$\|T(z) / Q(z)\| = 1 \iff \mathrm{Im}(z) = 0$. -/
theorem norm_eval_div_eq_one_iff_im_eq_zero_of_eq_smul_mapConj {T Q : ℂ[X]} {u : ℂ}
    (hu : ‖u‖ = 1) (hQT : Q = u • mapConj T) (hdeg : 1 ≤ Q.natDegree)
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖T.eval z / Q.eval z‖ = 1 ↔ z.im = 0 := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  constructor
  · intro h1
    rcases eq_or_lt_of_le hz with h0 | hpos
    · exact h0.symm
    · exact absurd h1
        (norm_eval_div_lt_one_of_im_pos_of_eq_smul_mapConj hu hQT hdeg hroots hpos).ne
  · intro hz0
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz0])]
    exact (norm_eval_div_eq_one_of_real_of_eq_smul_mapConj hu hQT hQ0 hroots z.re).2

/-- Specialization of `Polynomial.norm_eval_div_le_one_of_eq_smul_mapConj` to $u = 1$
($Q = \overline{T}$). -/
theorem norm_eval_div_le_one_of_eq_mapConj {T Q : ℂ[X]}
    (hQT : Q = mapConj T) (hQ0 : Q ≠ 0)
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖T.eval z / Q.eval z‖ ≤ 1 :=
  norm_eval_div_le_one_of_eq_smul_mapConj norm_one (by rw [one_smul]; exact hQT) hQ0 hroots hz

/-- Specialization of `Polynomial.norm_eval_div_eq_one_iff_im_eq_zero_of_eq_smul_mapConj` to
$u = 1$ ($Q = \overline{T}$). -/
theorem norm_eval_div_eq_one_iff_im_eq_zero_of_eq_mapConj {T Q : ℂ[X]}
    (hQT : Q = mapConj T) (hdeg : 1 ≤ Q.natDegree)
    (hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖T.eval z / Q.eval z‖ = 1 ↔ z.im = 0 :=
  norm_eval_div_eq_one_iff_im_eq_zero_of_eq_smul_mapConj norm_one (by rw [one_smul]; exact hQT)
    hdeg hroots hz

end BlaschkeUHP

/-! ### 3. Normalized reciprocal-root factorization and half-plane sign equivalences -/

section ReciprocalRootFactorization

/-- **Normalized reciprocal-root factorization**: any complex polynomial $Q \in \mathbb{C}[X]$
satisfying $Q(0) = 1$ splits as $Q(X) = \prod_{\zeta \in Q.\mathrm{roots}} (1 + (-\zeta^{-1}) X)$.
-/
theorem eq_prod_one_add_neg_inv_roots_of_eval_zero_eq_one {Q : ℂ[X]} (hQ0 : Q.eval 0 = 1) :
    Q = (Q.roots.map fun ζ : ℂ ↦ 1 + C (-ζ⁻¹) * X).prod := by
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
  have hroot_ne : ∀ ζ ∈ Q.roots, ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hr := (mem_roots hQ_ne).mp hζ
    rw [IsRoot.def, h0, hQ0] at hr
    exact one_ne_zero hr
  have h0_prod : Q.leadingCoeff * (Q.roots.map fun ζ : ℂ ↦ -ζ).prod = 1 := by
    have he := (IsAlgClosed.splits Q).eval_eq_prod_roots 0
    simpa [hQ0] using he.symm
  have hlin : (Q.roots.map fun ζ : ℂ ↦ X - C ζ) =
      Q.roots.map fun ζ : ℂ ↦ C (-ζ) * (1 + C (-ζ⁻¹) * X) :=
    Multiset.map_congr rfl fun ζ hζ ↦ by
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, neg_mul_neg,
        mul_inv_cancel₀ (hroot_ne ζ hζ), C_1, one_mul, C_neg, sub_eq_add_neg, add_comm]
  have hC_prod : (Q.roots.map fun ζ : ℂ ↦ C (-ζ)).prod =
      C ((Q.roots.map fun ζ : ℂ ↦ -ζ).prod) := by
    have h := map_multiset_prod C (Q.roots.map fun ζ : ℂ ↦ -ζ)
    rw [Multiset.map_map] at h
    exact h.symm
  conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots, hlin]
  rw [Multiset.prod_map_mul, ← mul_assoc, hC_prod, ← C_mul, h0_prod, C_1, one_mul]

end ReciprocalRootFactorization

end Polynomial

namespace Complex

section ReciprocalRootCoordinates

/-- For $z_0 \neq 0$ and $b = -z_0^{-1}$, the linear factor $1 + b z$ vanishes precisely at $z_0$.
-/
theorem one_add_neg_inv_mul_eq_zero_iff {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (z : ℂ) :
    1 + -z₀⁻¹ * z = 0 ↔ z = z₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hm := congrArg (fun w : ℂ ↦ z₀ * w) h
    rw [mul_zero, mul_add, mul_one, ← mul_assoc, mul_neg, mul_inv_cancel₀ hz₀, neg_one_mul] at hm
    linear_combination -hm
  · rintro rfl; rw [neg_mul, inv_mul_cancel₀ hz₀, add_neg_cancel]

/-- Reciprocal imaginary-part equivalence: for $z_0 \neq 0$ and $b = -z_0^{-1}$,
$\mathrm{Im}(b) < 0 \iff \mathrm{Im}(z_0) < 0$. -/
theorem neg_inv_im_lt_zero_iff {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (-z₀⁻¹).im < 0 ↔ z₀.im < 0 := by
  have hns : 0 < Complex.normSq z₀ := Complex.normSq_pos.mpr hz₀
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_neg_iff.trans
    ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1), fun h ↦ Or.inr ⟨h, hns⟩⟩

/-- Reciprocal real-part equivalence: for $z_0 \neq 0$ and $b = -z_0^{-1}$,
$0 < \mathrm{Re}(b) \iff \mathrm{Re}(z_0) < 0$. -/
theorem pos_neg_inv_re_iff {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    0 < (-z₀⁻¹).re ↔ z₀.re < 0 := by
  have hns : 0 < Complex.normSq z₀ := Complex.normSq_pos.mpr hz₀
  rw [Complex.neg_re, Complex.inv_re, ← neg_div]
  exact div_pos_iff.trans
    ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ by linarith) (fun ⟨_, h2⟩ ↦ by linarith),
      fun h ↦ Or.inl ⟨by linarith, hns⟩⟩

end ReciprocalRootCoordinates

end Complex

/-! ### 4. Degree-zero sharpness and concrete `[1/1]` Cayley–exponential Padé witness -/

namespace Polynomial

/-- **Degree-zero sharpness witness**: for $T = 1$, $Q = 1 \in \mathbb{C}[X]$, and
$z = \mathrm{i}$, all hypotheses $Q = \overline{T}$, $Q \neq 0$, and vacuous lower half-plane root
location hold together with $\mathrm{Im}(z) = 1 > 0$, yet $\|T(z) / Q(z)\| = 1$, proving that the
hypothesis $1 \le \deg Q$ in `Polynomial.norm_eval_div_lt_one_of_im_pos_of_eq_smul_mapConj` cannot
be omitted. -/
theorem norm_eval_div_eq_one_const_sharpness :
    (1 : ℂ[X]) = mapConj (1 : ℂ[X]) ∧
      (1 : ℂ[X]) ≠ 0 ∧
      (1 : ℂ[X]).natDegree = 0 ∧
      (∀ ζ : ℂ, (1 : ℂ[X]).IsRoot ζ → ζ.im < 0) ∧
      0 < Complex.I.im ∧
      ‖(1 : ℂ[X]).eval Complex.I / (1 : ℂ[X]).eval Complex.I‖ = 1 :=
  ⟨mapConj_one.symm, one_ne_zero, natDegree_one, fun _ h ↦ by simp at h, by simp, by simp⟩

end Polynomial

namespace PowerSeries

section CayleyWitness

/-- **Concrete `[1/1]` Cayley–exponential Padé witness**: for the entire unitary propagator
symbol $g(z) = \exp(2\mathrm{i}z)$, its Taylor series $f$ is conjugate-unitary with $f_0 = 1$,
its $[1/1]$ Toeplitz determinant equals $2\mathrm{i} \neq 0$, its $[1/1]$ Baker Padé approximant
is the Cayley pair $(1 + \mathrm{i}X,\, 1 - \mathrm{i}X)$ satisfying $Q = \overline{T}$,
$\deg Q = 1$, unique root $\zeta = -\mathrm{i}$ with $\mathrm{Im}(\zeta) = -1 < 0$,
$\|T(x) / Q(x)\| = 1$ for all $x \in \mathbb{R}$, and $\|T(z) / Q(z)\| < 1$ for all
$\mathrm{Im}(z) > 0$. -/
theorem cayleyExpTwoI_pade_witness :
    let g : ℂ → ℂ := fun z ↦ Complex.exp (2 * Complex.I * z)
    let f : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ iteratedDeriv k g 0 / (k.factorial : ℂ)
    let T : ℂ[X] := 1 + Polynomial.C Complex.I * Polynomial.X
    let Q : ℂ[X] := 1 - Polynomial.C Complex.I * Polynomial.X
    IsConjUnitary f ∧
      (padeAMatrix (fun k ↦ f.coeff k) 1 1).det = 2 * Complex.I ∧
      IsBakerPadeApprox f 1 1 T Q ∧
      Q = Polynomial.mapConj T ∧
      Q.natDegree = 1 ∧
      (∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0) ∧
      (∀ x : ℝ, ‖T.eval (x : ℂ) / Q.eval (x : ℂ)‖ = 1) ∧
      (∀ z : ℂ, 0 < z.im → ‖T.eval z / Q.eval z‖ < 1) := by
  intro g f T Q
  have hg_diff : Differentiable ℂ g :=
    (differentiable_id.const_mul (2 * Complex.I)).cexp
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hg_diff.differentiableOn
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ Set.univ → g x * star (g x) = 1 := fun x _ ↦ by
    dsimp only [g]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, ← Complex.exp_add]
    have h0 : 2 * Complex.I * (x : ℂ) + 2 * -Complex.I * (x : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hf_unit : IsConjUnitary f :=
    (isConjUnitary_of_analyticOnNhd isOpen_univ isPreconnected_univ (Set.mem_univ 0)
      (fun _ _ ↦ Set.mem_univ _) hg_an hreal).2
  have hiter_g : ∀ k : ℕ, ∀ z : ℂ, iteratedDeriv k g z = (2 * Complex.I) ^ k * g z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      have hd : HasDerivAt (iteratedDeriv k g)
          ((2 * Complex.I) ^ k * ((2 * Complex.I) * g z)) z := by
        have h1 : HasDerivAt g ((2 * Complex.I) * g z) z := by
          simpa [g, mul_comm] using
            ((hasDerivAt_id z).const_mul (2 * Complex.I)).cexp
        exact (h1.const_mul ((2 * Complex.I) ^ k)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall ih)
      rw [iteratedDeriv_succ, hd.deriv]
      ring
  have hf_coeff : ∀ k : ℕ, f.coeff k = (2 * Complex.I) ^ k / (k.factorial : ℂ) := fun k ↦ by
    dsimp only [f]
    rw [PowerSeries.coeff_mk, hiter_g k 0]
    simp [g]
  have hdet : (padeAMatrix (fun k ↦ f.coeff k) 1 1).det = 2 * Complex.I := by
    rw [Matrix.det_fin_one, padeAMatrix_apply]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, sub_zero, Nat.cast_one]
    rw [seqCoeff_of_nonneg _ zero_le_one]
    simpa [Nat.factorial] using hf_coeff 1
  have hT_deg : T.natDegree ≤ 1 := by
    dsimp only [T]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hQ_deg_eq : Q.natDegree = 1 := by
    dsimp only [Q]
    rw [sub_eq_add_neg, ← neg_mul, ← Polynomial.C_neg,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr Complex.I_ne_zero), Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_one,
        Polynomial.natDegree_C_mul (neg_ne_zero.mpr Complex.I_ne_zero), Polynomial.natDegree_X]
      exact zero_lt_one
  have hT0 : T.coeff 0 = 1 := by simp [T]
  have hT1 : T.coeff 1 = Complex.I := by simp [T, Polynomial.coeff_one]
  have hQ0 : Q.coeff 0 = 1 := by simp [Q]
  have hQ1 : Q.coeff 1 = -Complex.I := by simp [Q, Polynomial.coeff_one]
  have hBaker : IsBakerPadeApprox f 1 1 T Q := by
    refine ⟨hT_deg, hQ_deg_eq.le, by dsimp only [Q]; simp, fun k hk ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        Polynomial.coeff_coe, Polynomial.coeff_coe, hQ0, hT0, hf_coeff 0]
      norm_num [Nat.factorial]
    · rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.coeff_coe, hf_coeff, hT1, hQ0, hQ1]
      norm_num [Nat.factorial]
      ring
    · rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hT2 : T.coeff 2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hT_deg (by omega))
      have hQ2 : Q.coeff 2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg_eq]; omega)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.coeff_coe, hf_coeff, hT2, hQ0, hQ1, hQ2]
      norm_num [Nat.factorial]
      ring
  have hQT : Q = Polynomial.mapConj T := by
    dsimp only [T, Q]
    rw [Polynomial.mapConj_add, Polynomial.mapConj_one, Polynomial.mapConj_mul,
      Polynomial.mapConj_C, Polynomial.mapConj_X, Complex.star_def, Complex.conj_I, map_neg,
      neg_mul, sub_eq_add_neg]
  have hroots : ∀ ζ : ℂ, Q.IsRoot ζ → ζ.im < 0 := fun ζ hζ ↦ by
    dsimp only [Q] at hζ
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hζ
    have hζ_eq : ζ = -Complex.I := by
      calc ζ = -Complex.I * (Complex.I * ζ) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * 1 := by rw [← hζ]
        _ = -Complex.I := mul_one _
    rw [hζ_eq]; simp
  have hQ0_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg_eq; omega
  refine ⟨hf_unit, hdet, hBaker, hQT, hQ_deg_eq, hroots,
    fun x ↦ (Polynomial.norm_eval_div_eq_one_of_real_of_eq_smul_mapConj norm_one
      (by rw [one_smul]; exact hQT) hQ0_ne hroots x).2,
    fun z hz ↦ Polynomial.norm_eval_div_lt_one_of_im_pos_of_eq_smul_mapConj norm_one
      (by rw [one_smul]; exact hQT) hQ_deg_eq.ge hroots hz⟩

end CayleyWitness

end PowerSeries
