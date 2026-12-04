module

public import PaperLib.Optimization.Conic.SelfConcordant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Auxiliary Bounds, Convexity, and One-Dimensional Self-Concordant Lower Bounds

This module extends `PaperLib.Optimization.Conic.SelfConcordant` with global bounds,
convexity, Fenchel conjugate duality, and second-derivative / value lower bounds:

1. **Auxiliary lower and polynomial upper bounds**:
   `Conic.sq_div_two_one_add_le_nesterovOmega`, `Conic.nesterovOmegaStar_le_sq`, and
   `Conic.nesterovOmegaStar_le_half_sq_add_cube`.
2. **Convexity**: `Conic.convexOn_Ioi_nesterovOmega`, `Conic.convexOn_Ici_nesterovOmega`,
   `Conic.convexOn_Iio_nesterovOmegaStar`, and `Conic.convexOn_Ico_nesterovOmegaStar`.
3. **Fenchel conjugate duality**: `Conic.isLeast_neg_mul_add_nesterovOmega` and
   `Conic.neg_mul_add_nesterovOmega_ge_neg_nesterovOmegaStar`.
4. **Global one-dimensional self-concordant lower bounds**:
   `Conic.IsSelfConcordant1DOn.secondDeriv_ge_on_Icc` and
   `Conic.IsSelfConcordant1DOn.lower_bound_on_Icc` on arbitrary intervals `[0, b] ⊆ s`.
5. **Sharpness and barrier instantiation witnesses**:
   `Conic.nesterovOmegaStar_le_sq_sharp_witness` and
   `Conic.lower_bound_on_Icc_neg_log_one_sub_witness`.

## Main declarations

- `Conic.sq_div_two_one_add_le_nesterovOmega`,
  `Conic.convexOn_Ioi_nesterovOmega`, `Conic.convexOn_Ici_nesterovOmega`,
  `Conic.convexOn_Iio_nesterovOmegaStar`, `Conic.convexOn_Ico_nesterovOmegaStar`,
  `Conic.nesterovOmegaStar_le_sq`, `Conic.nesterovOmegaStar_le_half_sq_add_cube`,
  `Conic.isLeast_neg_mul_add_nesterovOmega`,
  `Conic.neg_mul_add_nesterovOmega_ge_neg_nesterovOmegaStar`.
- `Conic.IsSelfConcordant1DOn.secondDeriv_ge_on_Icc`,
  `Conic.IsSelfConcordant1DOn.lower_bound_on_Icc`.
- `Conic.nesterovOmegaStar_le_sq_sharp_witness`,
  `Conic.lower_bound_on_Icc_neg_log_one_sub_witness`.
-/

public section

namespace Conic

/-! ### Private calculus helpers -/

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ g' t) : MonotoneOn g (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hnonneg t ht)

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {a b : ℝ} {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnonpos : ∀ t ∈ Set.Ioo a b, g' t ≤ 0) : AntitoneOn g (Set.Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hnonpos t ht)

private lemma contDiffOn_deriv_three_derivs {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 3 f s) :
    DifferentiableOn ℝ f s ∧ DifferentiableOn ℝ (deriv f) s ∧
      DifferentiableOn ℝ (deriv (deriv f)) s ∧ ContinuousOn (deriv (deriv f)) s := by
  have hd0 : DifferentiableOn ℝ f s := hf.differentiableOn (by decide)
  have hc1 : ContDiffOn ℝ 2 (deriv f) s := hf.deriv_of_isOpen hs (by decide)
  have hc2 : ContDiffOn ℝ 1 (deriv (deriv f)) s := hc1.deriv_of_isOpen hs (by decide)
  exact ⟨hd0, hc1.differentiableOn (by decide), hc2.differentiableOn (by decide), hc2.continuousOn⟩

private lemma abs_le_two_mul_sqrt_of_sq_le {a x : ℝ} (ha : 0 ≤ a) (hx : x ^ 2 ≤ 4 * a ^ 3) :
    |x| ≤ 2 * a * Real.sqrt a := by
  have hsq : |x| ^ 2 ≤ (2 * a * Real.sqrt a) ^ 2 := by
    rw [sq_abs]
    calc x ^ 2 ≤ 4 * a ^ 3 := hx
      _ = (2 * a * Real.sqrt a) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt ha]; ring
  exact (sq_le_sq₀ (abs_nonneg x) (by positivity)).mp hsq

private lemma abs_deriv_inv_sqrt_le_one {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsSelfConcordant1DOn f s) {t : ℝ} (ht : t ∈ s) (hpos : 0 < deriv (deriv f) t)
    (hd2 : DifferentiableOn ℝ (deriv (deriv f)) s) :
    HasDerivAt (fun x ↦ (Real.sqrt (deriv (deriv f) x))⁻¹)
      (-(deriv (deriv (deriv f)) t / (2 * Real.sqrt (deriv (deriv f) t))) /
        (Real.sqrt (deriv (deriv f) t)) ^ 2) t ∧
      |-(deriv (deriv (deriv f)) t / (2 * Real.sqrt (deriv (deriv f) t))) /
        (Real.sqrt (deriv (deriv f) t)) ^ 2| ≤ 1 := by
  have hdiff := (hd2.differentiableAt (hf.1.mem_nhds ht)).hasDerivAt
  have hsqrt_pos : 0 < Real.sqrt (deriv (deriv f) t) := Real.sqrt_pos.mpr hpos
  refine ⟨(hdiff.sqrt hpos.ne').inv hsqrt_pos.ne', ?_⟩
  have habs3 := abs_le_two_mul_sqrt_of_sq_le hpos.le (hf.2.2 t ht).2
  have hden_pos :
      0 < 2 * Real.sqrt (deriv (deriv f) t) * (Real.sqrt (deriv (deriv f) t)) ^ 2 := by
    positivity
  have hden_eq : 2 * Real.sqrt (deriv (deriv f) t) * (Real.sqrt (deriv (deriv f) t)) ^ 2 =
      2 * deriv (deriv f) t * Real.sqrt (deriv (deriv f) t) := by
    rw [Real.sq_sqrt hpos.le]; ring
  rw [neg_div, abs_neg, div_div, abs_div, abs_of_pos hden_pos, div_le_one hden_pos, hden_eq]
  exact habs3

/-! ### 1. Auxiliary bounds, convexity, and Fenchel conjugate duality -/

/-- Quadratic-rational lower bound `t ^ 2 / (2 * (1 + t)) ≤ Conic.nesterovOmega t` for
`0 ≤ t`. -/
theorem sq_div_two_one_add_le_nesterovOmega {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t)) ≤ nesterovOmega t := by
  let g : ℝ → ℝ := fun u ↦ nesterovOmega u - u ^ 2 / (2 * (1 + u))
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ 2 / (2 * (1 + x) ^ 2)) x := fun x hx ↦ by
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h2x : 2 * (1 + x) ≠ 0 := by positivity
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u)) 2 x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).const_mul (2 : ℝ)
    have hrat := (hasDerivAt_pow 2 x).fun_div hden h2x
    have hω := hasDerivAt_nesterovOmega (t := x) (by linarith [Set.mem_Ici.mp hx])
    convert hω.fun_sub hrat using 1
    field_simp [h1x]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun x ↦ x ^ 2 / (2 * (1 + x) ^ 2))
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; exact (hg_deriv x hx.le).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; have : 0 < x := hx; positivity)
  have h0t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  dsimp [g] at h0t
  norm_num [nesterovOmega_zero] at h0t
  linarith

/-- `Conic.nesterovOmega` is convex on `(-1, ∞)`. -/
theorem convexOn_Ioi_nesterovOmega : ConvexOn ℝ (Set.Ioi (-1)) nesterovOmega := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (-1))
    (f' := fun x ↦ x / (1 + x)) (f'' := fun x ↦ 1 / (1 + x) ^ 2) ?_ ?_ ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_nesterovOmega hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    exact (hasDerivAt_nesterovOmega hx).hasDerivWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
    have hden : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hrat : HasDerivAt (fun u : ℝ ↦ u / (1 + u)) (1 / (1 + x) ^ 2) x := by
      convert hid.fun_div hden h1x using 1
      field_simp [h1x]; ring
    exact hrat.hasDerivWithinAt
  · intro _ _; positivity

/-- `Conic.nesterovOmega` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_nesterovOmega : ConvexOn ℝ (Set.Ici 0) nesterovOmega :=
  convexOn_Ioi_nesterovOmega.subset
    (fun _ hx ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])) (convex_Ici 0)

/-- `Conic.nesterovOmegaStar` is convex on `(-∞, 1)`. -/
theorem convexOn_Iio_nesterovOmegaStar : ConvexOn ℝ (Set.Iio 1) nesterovOmegaStar := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Iio 1)
    (f' := fun x ↦ x / (1 - x)) (f'' := fun x ↦ 1 / (1 - x) ^ 2) ?_ ?_ ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_nesterovOmegaStar hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Iio.interior_eq] at hx
    exact (hasDerivAt_nesterovOmegaStar hx).hasDerivWithinAt
  · intro x hx
    rw [isOpen_Iio.interior_eq] at hx
    have h1x : 1 - x ≠ 0 := by linarith [Set.mem_Iio.mp hx]
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hrat : HasDerivAt (fun u : ℝ ↦ u / (1 - u)) (1 / (1 - x) ^ 2) x := by
      convert hid.fun_div hden h1x using 1
      field_simp [h1x]; ring
    exact hrat.hasDerivWithinAt
  · intro _ _; positivity

/-- `Conic.nesterovOmegaStar` is convex on `[0, 1)`. -/
theorem convexOn_Ico_nesterovOmegaStar : ConvexOn ℝ (Set.Ico 0 1) nesterovOmegaStar :=
  convexOn_Iio_nesterovOmegaStar.subset (fun _ hx ↦ hx.2) (convex_Ico 0 1)

/-- Quadratic upper bound `Conic.nesterovOmegaStar t ≤ t ^ 2` for `0 ≤ t ≤ 17 / 25`. -/
theorem nesterovOmegaStar_le_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 17 / 25) :
    nesterovOmegaStar t ≤ t ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 - nesterovOmegaStar u
  have hg_deriv : ∀ u < (1 : ℝ), HasDerivAt g (u * (1 - 2 * u) / (1 - u)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith
    convert (hasDerivAt_pow 2 u).fun_sub (hasDerivAt_nesterovOmegaStar hu) using 1
    field_simp [h1u]; ring
  rcases le_or_gt t (1 / 2) with ht_half | ht_half
  · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg (g' := fun u ↦ u * (1 - 2 * u) / (1 - u))
        (fun u hu ↦ hg_deriv u (by linarith [hu.2]))
        (fun u hu ↦ by
          have h1u : 0 < 1 - u := by linarith [hu.2]
          have hnum : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu.1.le (by linarith [hu.2])
          exact div_nonneg hnum h1u.le)
    have h0t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht_half⟩ ht0
    dsimp [g] at h0t; norm_num [nesterovOmegaStar_zero] at h0t; linarith
  · have hanti : AntitoneOn g (Set.Icc (1 / 2) (17 / 25)) :=
      antitoneOn_Icc_of_hasDerivAt_nonpos (g' := fun u ↦ u * (1 - 2 * u) / (1 - u))
        (fun u hu ↦ hg_deriv u (by linarith [hu.2]))
        (fun u hu ↦ by
          have h1u : 0 < 1 - u := by linarith [hu.2]
          have hnum : u * (1 - 2 * u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.1]) (by linarith [hu.1])
          exact div_nonpos_of_nonpos_of_nonneg hnum h1u.le)
    have h_end := hanti ⟨ht_half.le, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
    have hlog_eq : Real.log (1 - (17 / 25 : ℝ)) = 3 * Real.log 2 - 2 * Real.log 5 := by
      rw [show (1 - (17 / 25 : ℝ)) = (2 : ℝ) ^ 3 / (5 : ℝ) ^ 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    have h_val_pos : 0 ≤ g (17 / 25) := by
      dsimp [g]
      rw [nesterovOmegaStar_def, hlog_eq]
      linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
    dsimp [g] at h_end h_val_pos
    linarith

/-- Cubic upper bound `Conic.nesterovOmegaStar t ≤ (1 / 2) * t ^ 2 + t ^ 3` for `0 ≤ t ≤ 2 / 3`. -/
theorem nesterovOmegaStar_le_half_sq_add_cube {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 3) :
    nesterovOmegaStar t ≤ (1 / 2 : ℝ) * t ^ 2 + t ^ 3 := by
  let h : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 + u ^ 3 - nesterovOmegaStar u
  have hmono : MonotoneOn h (Set.Icc 0 (2 / 3)) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg (g' := fun u ↦ u ^ 2 * (2 - 3 * u) / (1 - u))
      (fun u hu ↦ by
        have h1u : 1 - u ≠ 0 := by linarith [hu.2]
        have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) u u := by
          convert (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ) using 1; ring
        have hpoly := hsq.fun_add (hasDerivAt_pow 3 u)
        convert hpoly.fun_sub (hasDerivAt_nesterovOmegaStar (by linarith [hu.2])) using 1
        field_simp [h1u]; ring)
      (fun u hu ↦ by
        have h1u : 0 < 1 - u := by linarith [hu.2]
        have hnum : 0 ≤ u ^ 2 * (2 - 3 * u) := mul_nonneg (sq_nonneg u) (by linarith [hu.2])
        exact div_nonneg hnum h1u.le)
  have h0t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [h] at h0t; norm_num [nesterovOmegaStar_zero] at h0t; linarith

/-- Fenchel conjugate identity: the minimum of `s ↦ -r * s + ω(s)` on `[0, ∞)` is `-ω_*(r)` for
`0 ≤ r < 1`. -/
theorem isLeast_neg_mul_add_nesterovOmega {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsLeast ((fun s ↦ -r * s + nesterovOmega s) '' Set.Ici 0) (-nesterovOmegaStar r) := by
  refine ⟨⟨r / (1 - r), div_nonneg hr0 (by linarith), ?_⟩, ?_⟩
  · dsimp only
    have h1r : 1 - r ≠ 0 := by linarith
    have h1s : 1 + r / (1 - r) = (1 - r)⁻¹ := by field_simp [h1r]; ring
    rw [nesterovOmega_def, nesterovOmegaStar_def, h1s, Real.log_inv]
    field_simp [h1r]; ring
  · rintro _ ⟨s, hs, rfl⟩
    dsimp only
    have h1s : 0 < 1 + s := by linarith [Set.mem_Ici.mp hs]
    have h1r : 0 < 1 - r := by linarith
    have hlog := Real.log_le_sub_one_of_pos (mul_pos h1s h1r)
    rw [Real.log_mul h1s.ne' h1r.ne'] at hlog
    rw [nesterovOmegaStar_def, nesterovOmega_def]
    linarith

/-- Fenchel conjugate pointwise lower bound `-ω_*(r) ≤ -r * s + ω(s)` for `0 ≤ r < 1` and
`0 ≤ s`. -/
theorem neg_mul_add_nesterovOmega_ge_neg_nesterovOmegaStar {r s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hs : 0 ≤ s) :
    -nesterovOmegaStar r ≤ -r * s + nesterovOmega s :=
  (isLeast_neg_mul_add_nesterovOmega hr0 hr1).2 ⟨s, hs, rfl⟩

/-! ### 2. Global one-dimensional self-concordant lower bounds -/

/-- Global second-derivative lower bound on `[0, b] ⊆ s` without any step-size cap:
`f'' 0 / (1 + t * √(f'' 0)) ^ 2 ≤ f'' t` whenever `f'' 0 > 0`. -/
theorem IsSelfConcordant1DOn.secondDeriv_ge_on_Icc {f : ℝ → ℝ} {s : Set ℝ} {b : ℝ}
    (hf : IsSelfConcordant1DOn f s) (hbs : Set.Icc 0 b ⊆ s)
    (hf''0 : 0 < deriv (deriv f) 0) {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    deriv (deriv f) 0 / (1 + t * Real.sqrt (deriv (deriv f) 0)) ^ 2 ≤ deriv (deriv f) t := by
  obtain ⟨_, _, hd2, hc2⟩ := contDiffOn_deriv_three_derivs hf.1 hf.2.1
  let g : ℝ → ℝ := deriv (deriv f)
  let ψ : ℝ → ℝ := fun x ↦ (Real.sqrt (g x))⁻¹
  have hpos_all : ∀ x ∈ Set.Icc 0 b, 0 < g x := by
    by_contra hnot; push Not at hnot
    let A : Set ℝ := Set.Icc 0 b ∩ g ⁻¹' Set.Iic 0
    have hA_ne : A.Nonempty := by obtain ⟨x, hx, hgx⟩ := hnot; exact ⟨x, hx, hgx⟩
    have hA_bdd : BddBelow A := ⟨0, fun x hx ↦ hx.1.1⟩
    have hA_closed : IsClosed A :=
      (hc2.mono hbs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sInf A
    have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
    have ht₀_le_b : t₀ ≤ b := ht₀_mem.1.2
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have hg0 : g 0 ≤ 0 := by simpa [← h0] using ht₀_mem.2
      linarith
    have hpos_ico : ∀ x ∈ Set.Ico 0 t₀, 0 < g x := fun x hx ↦ by
      by_contra hle; push Not at hle
      exact (csInf_le hA_bdd ⟨⟨hx.1, hx.2.le.trans ht₀_le_b⟩, hle⟩).not_gt hx.2
    have hmono : MonotoneOn (fun x ↦ x - ψ x) (Set.Ico 0 t₀) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 t₀)
      · intro x hx
        have hψ := (abs_deriv_inv_sqrt_le_one hf (hbs ⟨hx.1, hx.2.le.trans ht₀_le_b⟩)
          (hpos_ico x hx) hd2).1
        exact ((hasDerivAt_id x).fun_sub hψ).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Ico] at hx
        have hψ := (abs_deriv_inv_sqrt_le_one hf (hbs ⟨hx.1.le, hx.2.le.trans ht₀_le_b⟩)
          (hpos_ico x ⟨hx.1.le, hx.2⟩) hd2).1
        exact ((hasDerivAt_id x).fun_sub hψ).hasDerivWithinAt
      · intro x hx; rw [interior_Ico] at hx
        have habs := (abs_deriv_inv_sqrt_le_one hf (hbs ⟨hx.1.le, hx.2.le.trans ht₀_le_b⟩)
          (hpos_ico x ⟨hx.1.le, hx.2⟩) hd2).2
        linarith [abs_le.mp habs]
    have hbound : ∀ x ∈ Set.Ico 0 t₀, (ψ 0 + t₀)⁻¹ ^ 2 ≤ g x := fun x hx ↦ by
      have h0x := hmono ⟨le_rfl, ht₀_pos⟩ hx hx.1
      have hψx_pos : 0 < ψ x := inv_pos.mpr (Real.sqrt_pos.mpr (hpos_ico x hx))
      have hsqrt_ge : (ψ 0 + t₀)⁻¹ ≤ Real.sqrt (g x) := by
        simpa [ψ] using inv_anti₀ hψx_pos (by linarith [hx.2] : ψ x ≤ ψ 0 + t₀)
      simpa [Real.sq_sqrt (hpos_ico x hx).le] using pow_le_pow_left₀ (by positivity) hsqrt_ge 2
    have hle_t₀ : (ψ 0 + t₀)⁻¹ ^ 2 ≤ g t₀ := ge_of_tendsto
      ((hc2.continuousAt (hf.1.mem_nhds (hbs ht₀_mem.1))).tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) hbound)
    have hψ0_pos : 0 < ψ 0 + t₀ := by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hf''0)]
    have hpos_t₀ : 0 < (ψ 0 + t₀)⁻¹ ^ 2 := by positivity
    have hgt₀ : g t₀ ≤ 0 := ht₀_mem.2
    linarith
  have hanti : AntitoneOn (fun x ↦ ψ x - x) (Set.Icc 0 b) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos
      (g' := fun x ↦ -(deriv (deriv (deriv f)) x / (2 * Real.sqrt (deriv (deriv f) x))) /
        (Real.sqrt (deriv (deriv f) x)) ^ 2 - 1)
      (fun x hx ↦ (abs_deriv_inv_sqrt_le_one hf (hbs hx) (hpos_all x hx) hd2).1.fun_sub
        (hasDerivAt_id x))
      fun x hx ↦ by
        have hx' : x ∈ Set.Icc 0 b := ⟨hx.1.le, hx.2.le⟩
        linarith [abs_le.mp (abs_deriv_inv_sqrt_le_one hf (hbs hx') (hpos_all x hx') hd2).2]
  have h0t := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hr0 : 0 < Real.sqrt (g 0) := Real.sqrt_pos.mpr hf''0
  have hrt : 0 < Real.sqrt (g t) := Real.sqrt_pos.mpr (hpos_all t ht)
  have hψt_pos : 0 < ψ t := inv_pos.mpr hrt
  have hψ_le : ψ t ≤ ψ 0 + t := by linarith
  have hψ0_eq : ψ 0 + t = (1 + t * Real.sqrt (g 0)) / Real.sqrt (g 0) := by
    dsimp [ψ]; field_simp [hr0.ne']
  have hsqrt_ge : Real.sqrt (g 0) / (1 + t * Real.sqrt (g 0)) ≤ Real.sqrt (g t) := by
    have hinv := inv_anti₀ hψt_pos hψ_le
    rw [hψ0_eq, inv_div] at hinv
    simpa [ψ, inv_inv] using hinv
  have hden_pos : 0 < 1 + t * Real.sqrt (g 0) := by have := ht.1; positivity
  have hsq := pow_le_pow_left₀ (by positivity) hsqrt_ge 2
  rw [div_pow, Real.sq_sqrt hf''0.le, Real.sq_sqrt (hpos_all t ht).le] at hsq
  exact hsq

/-- Global Nesterov value lower bound on `[0, b] ⊆ s`:
`f 0 + t * f' 0 + ω(t * √(f'' 0)) ≤ f t` whenever `f'' 0 > 0`. -/
theorem IsSelfConcordant1DOn.lower_bound_on_Icc {f : ℝ → ℝ} {s : Set ℝ} {b : ℝ}
    (hf : IsSelfConcordant1DOn f s) (hbs : Set.Icc 0 b ⊆ s)
    (hf''0 : 0 < deriv (deriv f) 0) {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    f 0 + t * deriv f 0 + nesterovOmega (t * Real.sqrt (deriv (deriv f) 0)) ≤ f t := by
  obtain ⟨hd0, hd1, _, _⟩ := contDiffOn_deriv_three_derivs hf.1 hf.2.1
  let r : ℝ := Real.sqrt (deriv (deriv f) 0)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hf''0
  have hr_sq : r ^ 2 = deriv (deriv f) 0 := Real.sq_sqrt hf''0.le
  have hdenom : ∀ x ∈ Set.Icc 0 b, 0 < 1 + x * r := fun x hx ↦ by
    have := hx.1; positivity
  have h1r_deriv : ∀ x ∈ Set.Icc 0 b,
      HasDerivAt (fun u ↦ r - r / (1 + u * r)) (deriv (deriv f) 0 / (1 + x * r) ^ 2) x := by
    intro x hx
    have hne : 1 + x * r ≠ 0 := (hdenom x hx).ne'
    have hden : HasDerivAt (fun u : ℝ ↦ 1 + u * r) r x := by
      have hmul : HasDerivAt (fun u : ℝ ↦ u * r) r x := by
        simpa using (hasDerivAt_id x).mul_const r
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add hmul
    have hdiv := (hasDerivAt_const x r).fun_div hden hne
    convert (hasDerivAt_const x r).fun_sub hdiv using 1
    rw [← hr_sq]; field_simp [hne]; ring
  let h₁ : ℝ → ℝ := fun x ↦ deriv f x - deriv f 0 - (r - r / (1 + x * r))
  have hh₁_mono : MonotoneOn h₁ (Set.Icc 0 b) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg
      (g' := fun x ↦ deriv (deriv f) x - deriv (deriv f) 0 / (1 + x * r) ^ 2)
      (fun x hx ↦ (((hd1.differentiableAt (hf.1.mem_nhds (hbs hx))).hasDerivAt).sub_const
        (deriv f 0)).fun_sub (h1r_deriv x hx))
      (fun x hx ↦ by
        linarith [hf.secondDeriv_ge_on_Icc hbs hf''0 ⟨hx.1.le, hx.2.le⟩])
  have hh₁_nonneg : ∀ x ∈ Set.Icc 0 b, 0 ≤ h₁ x := fun x hx ↦ by
    simpa [show h₁ 0 = 0 by simp [h₁]] using hh₁_mono ⟨le_rfl, ht.1.trans ht.2⟩ hx hx.1
  let h₂ : ℝ → ℝ := fun x ↦ f x - f 0 - x * deriv f 0 - nesterovOmega (x * r)
  have hh₂_mono : MonotoneOn h₂ (Set.Icc 0 b) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg (g' := h₁)
      (fun x hx ↦ by
        have hxr : -1 < x * r := by nlinarith [hx.1, hr0]
        have hne : 1 + x * r ≠ 0 := (hdenom x hx).ne'
        have hmul : HasDerivAt (fun u : ℝ ↦ u * r) r x := by
          simpa using (hasDerivAt_id x).mul_const r
        have hω : HasDerivAt (nesterovOmega ∘ fun u : ℝ ↦ u * r)
            ((x * r / (1 + x * r)) * r) x := (hasDerivAt_nesterovOmega hxr).comp x hmul
        rw [show (x * r / (1 + x * r)) * r = r - r / (1 + x * r) by field_simp [hne]; ring]
          at hω
        have hlin : HasDerivAt (fun u ↦ f u - f 0 - u * deriv f 0) (deriv f x - deriv f 0) x := by
          have hfx := (hd0.differentiableAt (hf.1.mem_nhds (hbs hx))).hasDerivAt.sub_const (f 0)
          have hmul_f : HasDerivAt (fun u : ℝ ↦ u * deriv f 0) (deriv f 0) x := by
            simpa using (hasDerivAt_id x).mul_const (deriv f 0)
          exact hfx.fun_sub hmul_f
        exact hlin.fun_sub hω)
      (fun x hx ↦ hh₁_nonneg x ⟨hx.1.le, hx.2.le⟩)
  have hh₂_t := hh₂_mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [show h₂ 0 = 0 by simp [h₂]] at hh₂_t
  dsimp [h₂, r] at hh₂_t; linarith

/-! ### 3. Sharpness and barrier instantiation witnesses -/

/-- Sharpness witness showing `Conic.nesterovOmegaStar t ≤ t ^ 2` fails at `t = 3 / 4`. -/
theorem nesterovOmegaStar_le_sq_sharp_witness :
    (3 / 4 : ℝ) ^ 2 < nesterovOmegaStar (3 / 4) := by
  have hlog : Real.log (1 - (3 / 4 : ℝ)) = -(2 * Real.log 2) := by
    rw [show (1 - (3 / 4 : ℝ)) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  rw [nesterovOmegaStar_def, hlog]
  linarith [Real.log_two_gt_d9]

/-- Concrete barrier instantiation of `Conic.IsSelfConcordant1DOn.lower_bound_on_Icc` on
`t ↦ -Real.log (1 - t)` over `Set.Iio 1` at `b = 1 / 2`, `t = 1 / 2`. -/
theorem lower_bound_on_Icc_neg_log_one_sub_witness :
    let f : ℝ → ℝ := fun t ↦ -Real.log (1 - t)
    IsSelfConcordant1DOn f (Set.Iio 1) ∧
      Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Iio 1 ∧
      0 < deriv (deriv f) 0 ∧
      f 0 + (1 / 2 : ℝ) * deriv f 0 +
        nesterovOmega ((1 / 2 : ℝ) * Real.sqrt (deriv (deriv f) 0)) ≤ f (1 / 2) ∧
      (1 / 2 : ℝ) + nesterovOmega (1 / 2) ≤ Real.log 2 := by
  intro f
  have hf : IsSelfConcordant1DOn f (Set.Iio 1) := isSelfConcordant1DOn_neg_log_one_sub
  have hbs : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Iio 1 :=
    fun _ hx ↦ Set.mem_Iio.mpr (by linarith [hx.2])
  have hd1 : deriv f =ᶠ[nhds (0 : ℝ)] fun x ↦ 1 / (1 - x) := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Iio 1)] with x hx
    have h1x : 1 - x ≠ 0 := by linarith [Set.mem_Iio.mp hx]
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hlog := (hsub.log h1x).fun_neg
    have hfun : HasDerivAt f (1 / (1 - x)) x := by
      convert hlog using 1; field_simp [h1x]
    exact hfun.deriv
  have hf'0 : deriv f 0 = 1 := by simpa using hd1.eq_of_nhds
  have hf''0 : deriv (deriv f) 0 = 1 := by
    rw [hd1.deriv_eq]
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    have hdiv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hsub (by norm_num)
    simpa using hdiv.deriv
  have hf''0_pos : 0 < deriv (deriv f) 0 := by rw [hf''0]; exact one_pos
  have hlow := hf.lower_bound_on_Icc hbs hf''0_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))
  have hf0 : f 0 = 0 := by simp [f]
  have hfhalf : f (1 / 2) = Real.log 2 := by
    dsimp [f]; rw [show 1 - (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hconc : (1 / 2 : ℝ) + nesterovOmega (1 / 2) ≤ Real.log 2 := by
    have hlow' := hlow
    rw [hf0, hf'0, hf''0, hfhalf] at hlow'
    simpa using hlow'
  exact ⟨hf, hbs, hf''0_pos, hlow, hconc⟩

end Conic
