module

public import PaperLib.NumberTheory.LSeries.HurwitzIdentities.EulerMaclaurin
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.HurwitzIdentities.Multiplication
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shift-Parameter Calculus, Taylor Expansion, and Cosine Series for Hurwitz Zeta

This module proves differentiability, integration, `C^n` regularity, the degree-5 Taylor expansion
around $a = 1/2$, and the shifted `cosZeta` Fourier series for `HurwitzZeta.hurwitzZeta`,
`HurwitzZeta.hurwitzZetaEven`, and `HurwitzZeta.cosZeta`.

## Main declarations

- `HurwitzZeta.hasDerivAt_hurwitzZeta_ofReal`, `HurwitzZeta.hasDerivAt_hurwitzZeta_ofReal_zero`
- `HurwitzZeta.hurwitzZeta_sub_hurwitzZeta_eq_integral`
- `HurwitzZeta.hasDerivAt_hurwitzZetaEven_ofReal`,
  `HurwitzZeta.hurwitzZetaEven_sub_hurwitzZetaEven_eq_integral`
- `HurwitzZeta.contDiffOn_hurwitzZetaEven_half_add`,
  `HurwitzZeta.iteratedDeriv_hurwitzZetaEven_half_add`,
  `HurwitzZeta.exists_taylor_bound_hurwitzZetaEven_half_add`
- `HurwitzZeta.cosZeta_half_add_eq_tsum`
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace HurwitzZeta

private lemma unitAddCircle_one_sub (a : ℝ) :
    (((1 - a : ℝ) : UnitAddCircle)) = -(a : UnitAddCircle) := by
  rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_period 1, zero_add, AddCircle.coe_neg]

private lemma ascPochhammer_mul_add (s : ℂ) (m : ℕ) :
    s * Complex.ascPochhammer (s + 1) m = Complex.ascPochhammer s (m + 1) := by
  induction m with
  | zero => simp [Complex.ascPochhammer_zero, Complex.ascPochhammer_succ]
  | succ j ih =>
    rw [Complex.ascPochhammer_succ, Complex.ascPochhammer_succ, ← mul_assoc, ih]
    rw [Complex.ascPochhammer_succ]
    push_cast
    ring

private lemma hasDerivAt_hurwitz_add_cpow {c : ℝ} {x : ℝ} (hx : 0 < c + x) (w : ℂ) :
    HasDerivAt (fun t : ℝ ↦ ((c + t : ℝ) : ℂ) ^ w)
      (w * ((c + x : ℝ) : ℂ) ^ (w - 1)) x := by
  have hslit : ((c + x : ℝ) : ℂ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hx]))
  have h1 : HasDerivAt (fun z : ℂ ↦ (c : ℂ) + z) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).const_add (c : ℂ)
  have h2 := (h1.cpow_const (by simpa [ofReal_add] using hslit) (c := w)).comp_ofReal
  simpa [Function.comp_def, ofReal_add] using h2

private lemma continuousOn_shift_hurwitz_cpow_shift {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (((n : ℝ) + a + t : ℝ) : ℂ) ^ w) (uIcc (0 : ℝ) 1) := by
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hpos : (0 : ℝ) < ((n : ℝ) + a) + u := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hu.1]
  exact ((hasDerivAt_hurwitz_add_cpow hpos w).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by ring_nf)).continuousAt.continuousWithinAt

private lemma hasDerivAt_hurwitzEMCell_a {k n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    HasDerivAt (fun x : ℝ ↦ hurwitzEMCell k n x s)
      (-(s + (k : ℂ)) * hurwitzEMCell k n a (s + 1)) a := by
  let F : ℝ → ℝ → ℂ :=
    fun x u ↦ (bernoulliFun k u : ℂ) * (((n : ℝ) + x + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  let F' : ℝ → ℝ → ℂ := fun x u ↦
    -(s + (k : ℂ)) * (bernoulliFun k u : ℂ) *
      (((n : ℝ) + x + u : ℝ) : ℂ) ^ (-(s + 1 + (k : ℂ)))
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hpos_ball : ∀ x ∈ Metric.closedBall a (a / 2), 0 < x := fun x hx ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx; linarith
  have hcont_F : ∀ x ∈ Metric.closedBall a (a / 2), ContinuousOn (F x) (uIcc (0 : ℝ) 1) :=
    fun x hx ↦ (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn.mul
      (continuousOn_shift_hurwitz_cpow_shift hn (hpos_ball x hx).le _)
  have hcont_F' : ContinuousOn (F' a) (uIcc (0 : ℝ) 1) :=
    (continuousOn_const.mul
      (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn).mul
      (continuousOn_shift_hurwitz_cpow_shift hn ha.le _)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  have hB' : ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun k u| ≤ B := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hB u hu
  let C : ℝ := ‖s + (k : ℂ)‖ * max B 0 *
    max (((n : ℝ) + (3 / 2) * a + 1) ^ (-(s.re + 1 + k))) 1
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (s := Metric.closedBall a (a / 2))
    (F := F) (F' := F') (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds a (half_pos ha))
    (by
      filter_upwards [Metric.closedBall_mem_nhds a (half_pos ha)] with x hx
      exact ((hcont_F x hx).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (hcont_F a (Metric.mem_closedBall_self (half_pos ha).le)).intervalIntegrable
    ((hcont_F'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun u hu x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hx' : 0 < x := hpos_ball x hx
      have hpos : 0 < (n : ℝ) + x + u := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [hu.1]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + x + u := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [hu.1]
      have hle : (n : ℝ) + x + u ≤ (n : ℝ) + (3 / 2) * a + 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
        linarith [hu.2]
      have hpow_le : ‖(((n : ℝ) + x + u : ℝ) : ℂ) ^ (-(s + 1 + (k : ℂ)))‖ ≤
          max (((n : ℝ) + (3 / 2) * a + 1) ^ (-(s.re + 1 + k))) 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (-(s + 1 + (k : ℂ))).re = -(s.re + 1 + k) := by simp
        rw [hre]
        rcases le_or_gt (-(s.re + 1 + k)) 0 with hexp | hexp
        · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos h1 hexp) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_rpow hpos.le hle hexp.le) (le_max_left _ _)
      dsimp [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hB' u hu').trans (le_max_left _ _))
        (norm_nonneg _)) hpow_le (norm_nonneg _) (by positivity))
    intervalIntegrable_const
    (Eventually.of_forall fun u hu x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hx' : 0 < x := hpos_ball x hx
      have hpos : 0 < (n : ℝ) + u + x := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [hu.1]
      have h1 := hasDerivAt_hurwitz_add_cpow (c := (n : ℝ) + u) hpos (-(s + (k : ℂ)))
      have h2 := h1.const_mul (bernoulliFun k u : ℂ)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · dsimp [F]; congr 2; push_cast; ring
      · dsimp [F']
        rw [show ((-(s + (k : ℂ)) - 1 : ℂ)) = -(s + 1 + (k : ℂ)) by ring,
          show ((n : ℝ) + u + x : ℝ) = (n : ℝ) + x + u by ring]
        ring)
  have hd : HasDerivAt (fun x : ℝ ↦ hurwitzEMCell k n x s)
      (∫ u in (0 : ℝ)..1, F' a u) a := by
    simpa only [hurwitzEMCell_def] using hdiff.2
  convert hd using 1
  rw [hurwitzEMCell_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp [F']
  rw [show s + 1 + (k : ℂ) = s + (k : ℂ) + 1 by ring]
  ring

private lemma hasDerivAt_hurwitz_ofReal_step {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℂ} (hs : 2 - (2 * r : ℝ) < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    HasDerivAt (fun x : ℝ ↦ hurwitzZeta (x : UnitAddCircle) s)
      (-s * hurwitzZeta (a : UnitAddCircle) (s + 1)) a := by
  have hs_re1 : 1 - (2 * r : ℝ) < s.re := by linarith
  have hs1_re1 : 1 - (2 * r : ℝ) < (s + 1).re := by simp; linarith
  have hs1_ne1 : s + 1 ≠ 1 := fun h ↦ hs0 (add_left_cancel (a := s) (by simpa using h))
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 + a := by linarith
  have hd_a : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (-s * (a : ℂ) ^ (-(s + 1))) a := by
    have h := hasDerivAt_hurwitz_add_cpow (c := 0) (by simpa using ha0) (-s)
    convert h using 1 <;> simp [sub_eq_add_neg, add_comm]
  have hd_pole : HasDerivAt (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (1 - s) / (s - 1))
      (-((1 + a : ℝ) : ℂ) ^ (-s)) a := by
    have h := (hasDerivAt_hurwitz_add_cpow (c := 1) ha1 (1 - s)).div_const (s - 1)
    convert h using 1
    have h1s : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [show 1 - s - 1 = -s by ring]
    field_simp [h1s]
    ring
  have hd_half : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-s))
      (-s * ((1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-(s + 1)))) a := by
    have h := (hasDerivAt_hurwitz_add_cpow (c := 1) ha1 (-s)).const_mul (1 / 2 : ℂ)
    convert h using 1
    rw [show -s - 1 = -(s + 1) by ring]; ring
  have hd_bern : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 r,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        Complex.ascPochhammer s (2 * k - 1) * ((1 + x : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))))
      (-s * ∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          Complex.ascPochhammer (s + 1) (2 * k - 1) *
          ((1 + a : ℝ) : ℂ) ^ (-((s + 1) + (2 * k - 1 : ℕ)))) a := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 := (hasDerivAt_hurwitz_add_cpow (c := 1) ha1 (-(s + (2 * k - 1 : ℕ)))).const_mul
      (((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        Complex.ascPochhammer s (2 * k - 1))
    convert h1 using 1
    have hpoch : Complex.ascPochhammer s (2 * k - 1) * (s + ((2 * k - 1 : ℕ) : ℂ)) =
        s * Complex.ascPochhammer (s + 1) (2 * k - 1) := by
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      have hL : Complex.ascPochhammer s (2 * k - 1) * (s + ((2 * k - 1 : ℕ) : ℂ)) =
          Complex.ascPochhammer s (2 * k) := by
        rw [← Complex.ascPochhammer_succ, h2k]
      exact hL.trans (by rw [← h2k]; exact (ascPochhammer_mul_add s (2 * k - 1)).symm)
    rw [show -(s + ((2 * k - 1 : ℕ) : ℂ)) - 1 = -((s + 1) + (2 * k - 1 : ℕ)) by ring]
    linear_combination (((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      ((1 + a : ℝ) : ℂ) ^ (-((s + 1) + (2 * k - 1 : ℕ)))) * hpoch
  have hd_main : HasDerivAt (fun x : ℝ ↦ hurwitzEMMain r x s)
      (-s * hurwitzEMMain r a (s + 1)) a := by
    have hsum := ((hd_a.add hd_pole).add hd_half).add hd_bern
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      (hurwitzEMMain_def r x s).symm)).congr_deriv ?_
    rw [hurwitzEMMain_def, show (1 : ℂ) - (s + 1) = -s by ring,
      show (s + 1) - 1 = s by ring, mul_add, mul_add, mul_add,
      show -s * (((1 + a : ℝ) : ℂ) ^ (-s) / s) = -(((1 + a : ℝ) : ℂ) ^ (-s)) by
        rw [neg_mul, mul_div_cancel₀ _ hs0]]
  set β : ℝ := s.re + (2 * r : ℝ)
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let u : ℕ → ℝ := fun m ↦
    |(bernoulli (2 * r) : ℝ)| * ‖s + (2 * r : ℂ)‖ / β *
      (((1 + m : ℕ) : ℝ) ^ (-β) - ((1 + m + 1 : ℕ) : ℝ) ^ (-β))
  have hu : Summable u := by
    simpa [u] using (hasSum_telesc_hurwitz_rpow_neg (a := 0) le_rfl hβ_pos).summable.mul_left
      (|(bernoulli (2 * r) : ℝ)| * ‖s + (2 * r : ℂ)‖ / β)
  have hg : ∀ m x, x ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun y : ℝ ↦ hurwitzEMCell (2 * r) (1 + m) y s)
        (-(s + (2 * r : ℂ)) * hurwitzEMCell (2 * r) (1 + m) x (s + 1)) x :=
    fun m x hx ↦ by
      simpa using hasDerivAt_hurwitzEMCell_a (k := 2 * r) (n := 1 + m) (by omega) hx.1 s
  have hg' : ∀ m x, x ∈ Ioo (0 : ℝ) 1 →
      ‖-(s + (2 * r : ℂ)) * hurwitzEMCell (2 * r) (1 + m) x (s + 1)‖ ≤ u m := by
    intro m x hx
    rw [norm_mul, norm_neg]
    have hcell := norm_hurwitzEMCell_even_le (r := r) (n := 1 + m) hr (by omega) hx.1.le
      (s := s + 1) (by simpa [add_re] using hs1_re1)
    have hre_eq : (s + 1).re + (2 * r : ℝ) - 1 = β := by simp [β]; ring
    rw [hre_eq] at hcell
    have hle_telesc :
        (((1 + m : ℕ) : ℝ) + x) ^ (-β) - (((1 + m + 1 : ℕ) : ℝ) + x) ^ (-β) ≤
          ((1 + m : ℕ) : ℝ) ^ (-β) - ((1 + m + 1 : ℕ) : ℝ) ^ (-β) := by
      let φ : ℝ → ℝ := fun z ↦
        (((1 + m : ℕ) : ℝ) + z) ^ (-β) - (((1 + m + 1 : ℕ) : ℝ) + z) ^ (-β)
      have hpos0 : (0 : ℝ) < ((1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 1 + m)
      have hpos0' : (0 : ℝ) < ((1 + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 1 + m + 1)
      have hderiv_phi : ∀ t ∈ Icc (0 : ℝ) x,
          HasDerivAt φ ((-β) * ((((1 + m : ℕ) : ℝ) + t) ^ (-β - 1) -
            (((1 + m + 1 : ℕ) : ℝ) + t) ^ (-β - 1))) t := by
        intro t ht
        have hpos1 : 0 < ((1 + m : ℕ) : ℝ) + t := by linarith [ht.1]
        have hpos2 : 0 < ((1 + m + 1 : ℕ) : ℝ) + t := by linarith [ht.1]
        have d1 : HasDerivAt (fun z : ℝ ↦ (((1 + m : ℕ) : ℝ) + z) ^ (-β))
            ((-β) * (((1 + m : ℕ) : ℝ) + t) ^ (-β - 1)) t := by
          simpa using (((hasDerivAt_id t).const_add ((1 + m : ℕ) : ℝ)).rpow_const
            (Or.inl hpos1.ne') (p := -β))
        have d2 : HasDerivAt (fun z : ℝ ↦ (((1 + m + 1 : ℕ) : ℝ) + z) ^ (-β))
            ((-β) * (((1 + m + 1 : ℕ) : ℝ) + t) ^ (-β - 1)) t := by
          simpa using (((hasDerivAt_id t).const_add ((1 + m + 1 : ℕ) : ℝ)).rpow_const
            (Or.inl hpos2.ne') (p := -β))
        exact (d1.fun_sub d2).congr_deriv (by ring)
      have hanti : AntitoneOn φ (Icc (0 : ℝ) x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) x) ?_ ?_ ?_
        · exact fun t ht ↦ (hderiv_phi t ht).continuousAt.continuousWithinAt
        · intro t ht
          have ht' : t ∈ Icc (0 : ℝ) x := interior_Icc (a := (0 : ℝ)) (b := x) ▸ ht
            |> Ioo_subset_Icc_self
          exact (hderiv_phi t ht').differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Icc (0 : ℝ) x := interior_Icc (a := (0 : ℝ)) (b := x) ▸ ht
            |> Ioo_subset_Icc_self
          rw [(hderiv_phi t ht').deriv]
          have hpos1 : 0 < ((1 + m : ℕ) : ℝ) + t := by linarith [ht'.1]
          have hle12 : ((1 + m : ℕ) : ℝ) + t ≤ ((1 + m + 1 : ℕ) : ℝ) + t := by
            push_cast; linarith
          have hge : (((1 + m + 1 : ℕ) : ℝ) + t) ^ (-β - 1) ≤
              (((1 + m : ℕ) : ℝ) + t) ^ (-β - 1) :=
            Real.rpow_le_rpow_of_nonpos hpos1 hle12 (by linarith)
          nlinarith
      simpa [φ] using hanti ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1.le
    have hcell' : ‖hurwitzEMCell (2 * r) (1 + m) x (s + 1)‖ ≤
        |(bernoulli (2 * r) : ℝ)| / β *
          (((1 + m : ℕ) : ℝ) ^ (-β) - ((1 + m + 1 : ℕ) : ℝ) ^ (-β)) :=
      hcell.trans (mul_le_mul_of_nonneg_left hle_telesc (by positivity))
    calc ‖s + (2 * r : ℂ)‖ * ‖hurwitzEMCell (2 * r) (1 + m) x (s + 1)‖
        ≤ ‖s + (2 * r : ℂ)‖ * (|(bernoulli (2 * r) : ℝ)| / β *
            (((1 + m : ℕ) : ℝ) ^ (-β) - ((1 + m + 1 : ℕ) : ℝ) ^ (-β))) :=
          mul_le_mul_of_nonneg_left hcell' (norm_nonneg _)
      _ = u m := by dsimp [u]; ring
  have hd_rem := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' ha
    (summable_hurwitzEMCell_even hr ha.1.le hs_re1) ha
  have hd_rem_mul := hd_rem.const_mul (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ))
  have hd_all := hd_main.sub hd_rem_mul
  have heq : (fun x : ℝ ↦ hurwitzZeta (x : UnitAddCircle) s) =ᶠ[𝓝 a]
      fun x : ℝ ↦ hurwitzEMMain r x s -
        (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) x s := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact hurwitzZeta_eq_em hr ⟨hx.1, hx.2.le⟩ hs_re1 hs1
  refine (hd_all.congr_of_eventuallyEq heq).congr_deriv ?_
  have hpoch2 : Complex.ascPochhammer s (2 * r) * (-(s + (2 * r : ℂ))) =
      -s * Complex.ascPochhammer (s + 1) (2 * r) := by
    have hL : Complex.ascPochhammer s (2 * r) * (s + (2 * r : ℂ)) =
        Complex.ascPochhammer s (2 * r + 1) := by
      have hcast : (2 * r : ℂ) = ((2 * r : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, ← Complex.ascPochhammer_succ]
    have hR : s * Complex.ascPochhammer (s + 1) (2 * r) =
        Complex.ascPochhammer s (2 * r + 1) := ascPochhammer_mul_add s (2 * r)
    linear_combination -hL + hR
  rw [hurwitzZeta_eq_em hr ⟨ha.1, ha.2.le⟩ hs1_re1 hs1_ne1, tsum_mul_left]
  linear_combination
    (-∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a (s + 1)) / ((2 * r).factorial : ℂ) * hpoch2

/-- Derivative of `a ↦ hurwitzZeta (a : UnitAddCircle) s` with respect to the shift parameter
$a \in (0, 1)$ for all $s \neq 0, 1$:
$\frac{\partial}{\partial a} \zeta(s, a) = -s\,\zeta(s + 1, a)$. -/
theorem hasDerivAt_hurwitzZeta_ofReal {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    HasDerivAt (fun x : ℝ ↦ hurwitzZeta (x : UnitAddCircle) s)
      (-s * hurwitzZeta (a : UnitAddCircle) (s + 1)) a := by
  obtain ⟨r, hr_gt⟩ := exists_nat_gt ((2 - s.re) / 2)
  have hr : 1 ≤ max r 1 := le_max_right _ _
  have hs_gt : 2 - (2 * ((max r 1 : ℕ) : ℝ)) < s.re := by
    have h1 : (r : ℝ) ≤ ((max r 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left r 1
    linarith
  exact hasDerivAt_hurwitz_ofReal_step hr ha hs_gt hs0 hs1

/-- Sharpness at $s = 0$: $\frac{\partial}{\partial a} \zeta(0, a) = -1$ for all $a \in (0, 1)$. -/
theorem hasDerivAt_hurwitzZeta_ofReal_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ hurwitzZeta (x : UnitAddCircle) 0) (-1) a := by
  have heq : (fun x : ℝ ↦ hurwitzZeta (x : UnitAddCircle) 0) =ᶠ[𝓝 a]
      fun x : ℝ ↦ (1 / 2 : ℂ) - (x : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact hurwitzZeta_zero_eq_half_sub ⟨hx.1, hx.2.le⟩
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℂ) - (x : ℂ)) (-1) a := by
    simpa using ((hasDerivAt_id a).ofReal_comp.const_sub (1 / 2 : ℂ))
  exact hderiv.congr_of_eventuallyEq heq

/-- Fundamental theorem of calculus in the shift parameter for `hurwitzZeta` on $(0, 1)$:
for $a, b \in (0, 1)$ and $s \neq 0, 1$,
$\zeta(s, b) - \zeta(s, a) = -s \int_a^b \zeta(s + 1, x)\,dx$. -/
theorem hurwitzZeta_sub_hurwitzZeta_eq_integral {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    hurwitzZeta (b : UnitAddCircle) s - hurwitzZeta (a : UnitAddCircle) s =
      ∫ x in a..b, -s * hurwitzZeta (x : UnitAddCircle) (s + 1) := by
  have hs1_ne1 : s + 1 ≠ 1 := fun h ↦ hs0 (add_left_cancel (a := s) (by simpa using h))
  have hIcc : uIcc a b ⊆ Ioo (0 : ℝ) 1 := by
    rw [uIcc_eq_union]
    exact union_subset (Icc_subset_Ioo ha.1 hb.2) (Icc_subset_Ioo hb.1 ha.2)
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ hurwitzZeta (t : UnitAddCircle) s)
        (-s * hurwitzZeta (x : UnitAddCircle) (s + 1)) x :=
    fun x hx ↦ hasDerivAt_hurwitzZeta_ofReal (hIcc hx) hs0 hs1
  have hcont : ContinuousOn (fun x : ℝ ↦ -s * hurwitzZeta (x : UnitAddCircle) (s + 1))
      (uIcc a b) := by
    refine continuousOn_const.mul (continuousOn_of_forall_continuousAt fun x hx ↦ ?_)
    have hx' := hIcc hx
    rcases eq_or_ne (s + 1) 0 with hs1_0 | hs1_ne0
    · exact (hasDerivAt_hurwitzZeta_ofReal_zero hx').continuousAt.congr
        (Eventually.of_forall fun y ↦ by rw [hs1_0])
    · exact (hasDerivAt_hurwitzZeta_ofReal hx' hs1_ne0 hs1_ne1).continuousAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

/-- Derivative of the even Hurwitz zeta function with respect to the shift parameter $a \in (0, 1)$
for $s \neq 0, 1$:
$\frac{\partial}{\partial a} \zeta_{\mathrm{even}}(s, a) =
-\frac{s}{2}\bigl(\zeta(s + 1, a) - \zeta(s + 1, 1 - a)\bigr)$. -/
theorem hasDerivAt_hurwitzZetaEven_ofReal {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    HasDerivAt (fun x : ℝ ↦ hurwitzZetaEven (x : UnitAddCircle) s)
      (-(s / 2) * (hurwitzZeta (a : UnitAddCircle) (s + 1) -
        hurwitzZeta (((1 - a : ℝ) : UnitAddCircle)) (s + 1))) a := by
  have ha' : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h1 := hasDerivAt_hurwitzZeta_ofReal ha hs0 hs1
  have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub (1 : ℝ)
  have h2_deriv : HasDerivAt (fun x : ℝ ↦ hurwitzZeta (((1 - x : ℝ) : UnitAddCircle)) s)
      (-(-s * hurwitzZeta (((1 - a : ℝ) : UnitAddCircle)) (s + 1))) a := by
    have hcomp := (hasDerivAt_hurwitzZeta_ofReal ha' hs0 hs1).scomp a hsub1
    simpa [Function.comp_def] using hcomp
  have heq : (fun x : ℝ ↦ hurwitzZetaEven (x : UnitAddCircle) s) =
      fun x : ℝ ↦ (hurwitzZeta (x : UnitAddCircle) s +
        hurwitzZeta (((1 - x : ℝ) : UnitAddCircle)) s) / 2 := by
    ext x
    rw [hurwitzZetaEven_eq, unitAddCircle_one_sub]
  rw [heq]
  convert ((h1.add h2_deriv).div_const 2) using 1
  ring

/-- Fundamental theorem of calculus in the shift parameter for `hurwitzZetaEven` on $(0, 1)$. -/
theorem hurwitzZetaEven_sub_hurwitzZetaEven_eq_integral {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    hurwitzZetaEven (b : UnitAddCircle) s - hurwitzZetaEven (a : UnitAddCircle) s =
      ∫ x in a..b, -(s / 2) * (hurwitzZeta (x : UnitAddCircle) (s + 1) -
        hurwitzZeta (((1 - x : ℝ) : UnitAddCircle)) (s + 1)) := by
  have h1 := hurwitzZeta_sub_hurwitzZeta_eq_integral ha hb hs0 hs1
  have ha' : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have h2 := hurwitzZeta_sub_hurwitzZeta_eq_integral ha' hb' hs0 hs1
  have h2' : hurwitzZeta (((1 - b : ℝ) : UnitAddCircle)) s -
      hurwitzZeta (((1 - a : ℝ) : UnitAddCircle)) s =
      ∫ x in a..b, s * hurwitzZeta (((1 - x : ℝ) : UnitAddCircle)) (s + 1) := by
    rw [h2]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (a := b) (b := a) (fun y : ℝ ↦ -s * hurwitzZeta (y : UnitAddCircle) (s + 1)) 1
    rw [intervalIntegral.integral_symm a b] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hs1_ne1 : s + 1 ≠ 1 := fun h ↦ hs0 (add_left_cancel (a := s) (by simpa using h))
  have hIcc : uIcc a b ⊆ Ioo (0 : ℝ) 1 := by
    rw [uIcc_eq_union]
    exact union_subset (Icc_subset_Ioo ha.1 hb.2) (Icc_subset_Ioo hb.1 ha.2)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ -s * hurwitzZeta (x : UnitAddCircle) (s + 1))
      volume a b := by
    refine (ContinuousOn.intervalIntegrable (continuousOn_const.mul
      (continuousOn_of_forall_continuousAt fun x hx ↦ ?_)))
    rcases eq_or_ne (s + 1) 0 with hs1_0 | hs1_ne0
    · exact (hasDerivAt_hurwitzZeta_ofReal_zero (hIcc hx)).continuousAt.congr
        (Eventually.of_forall fun y ↦ by rw [hs1_0])
    · exact (hasDerivAt_hurwitzZeta_ofReal (hIcc hx) hs1_ne0 hs1_ne1).continuousAt
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ s * hurwitzZeta (((1 - x : ℝ) : UnitAddCircle)) (s + 1)) volume a b := by
    refine (ContinuousOn.intervalIntegrable (continuousOn_const.mul
      (continuousOn_of_forall_continuousAt fun x hx ↦ ?_)))
    have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(hIcc hx).2], by linarith [(hIcc hx).1]⟩
    have hc : ContinuousAt (fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) (s + 1)) (1 - x) := by
      rcases eq_or_ne (s + 1) 0 with hs1_0 | hs1_ne0
      · exact (hasDerivAt_hurwitzZeta_ofReal_zero hx').continuousAt.congr
          (Eventually.of_forall fun y ↦ by rw [hs1_0])
      · exact (hasDerivAt_hurwitzZeta_ofReal hx' hs1_ne0 hs1_ne1).continuousAt
    exact hc.comp ((continuous_const.sub continuous_id).continuousAt)
  rw [hurwitzZetaEven_eq, hurwitzZetaEven_eq, ← unitAddCircle_one_sub, ← unitAddCircle_one_sub]
  have hsplit : (hurwitzZeta (b : UnitAddCircle) s +
      hurwitzZeta (((1 - b : ℝ) : UnitAddCircle)) s) / 2 -
      (hurwitzZeta (a : UnitAddCircle) s +
      hurwitzZeta (((1 - a : ℝ) : UnitAddCircle)) s) / 2 =
      ((hurwitzZeta (b : UnitAddCircle) s - hurwitzZeta (a : UnitAddCircle) s) +
      (hurwitzZeta (((1 - b : ℝ) : UnitAddCircle)) s -
      hurwitzZeta (((1 - a : ℝ) : UnitAddCircle)) s)) / 2 := by ring
  rw [hsplit, h1, h2', ← intervalIntegral.integral_add hint1 hint2,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

private lemma contDiffOn_hurwitzZeta_Ioo (n : ℕ) {s : ℂ}
    (hs : ∀ k : ℕ, k ≤ n → s ≠ 1 - (k : ℂ)) :
    ContDiffOn ℝ n (fun x : ℝ ↦ hurwitzZeta (x : UnitAddCircle) s) (Ioo (0 : ℝ) 1) ∧
      ∀ k ≤ n, ∀ x ∈ Ioo (0 : ℝ) 1,
        iteratedDeriv k (fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) s) x =
          (-1 : ℂ) ^ k * Complex.ascPochhammer s k *
            hurwitzZeta (x : UnitAddCircle) (s + (k : ℂ)) := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_, fun k hk x _ ↦ ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
      rcases eq_or_ne s 0 with rfl | hs0
      · exact (hasDerivAt_hurwitzZeta_ofReal_zero hx).continuousAt
      · exact (hasDerivAt_hurwitzZeta_ofReal hx hs0 (by simpa using hs 0 le_rfl)).continuousAt
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      simp [Complex.ascPochhammer_zero]
  | succ n ih =>
    have hs_n : ∀ k ≤ n, (s + 1) ≠ 1 - (k : ℂ) := fun k hk h ↦
      hs (k + 1) (by omega) (by push_cast; linear_combination h)
    obtain ⟨hcd_s1, hiter_s1⟩ := ih (s := s + 1) hs_n
    have hs0 : s ≠ 0 := by simpa using hs 1 (by omega)
    have hs1 : s ≠ 1 := by simpa using hs 0 (by omega)
    have hderiv_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
        deriv (fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) s) x =
          -s * hurwitzZeta (x : UnitAddCircle) (s + 1) :=
      fun x hx ↦ (hasDerivAt_hurwitzZeta_ofReal hx hs0 hs1).deriv
    have hcd_deriv : ContDiffOn ℝ n (deriv (fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) s))
        (Ioo (0 : ℝ) 1) :=
      (contDiffOn_const.mul hcd_s1).congr hderiv_eq
    have hdiff_s : DifferentiableOn ℝ (fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) s)
        (Ioo (0 : ℝ) 1) :=
      fun x hx ↦ (hasDerivAt_hurwitzZeta_ofReal hx hs0 hs1).differentiableAt.differentiableWithinAt
    have hcd_succ : ContDiffOn ℝ (n + 1 : ℕ)
        (fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) s) (Ioo (0 : ℝ) 1) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
        ⟨hdiff_s, fun h ↦ absurd h (by simp), hcd_deriv⟩
    refine ⟨hcd_succ, fun k hk x hx ↦ ?_⟩
    cases k with
    | zero => simp [Complex.ascPochhammer_zero]
    | succ m =>
      have hm : m ≤ n := by omega
      rw [iteratedDeriv_succ']
      have hev : deriv (fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) s) =ᶠ[𝓝 x]
          fun y : ℝ ↦ -s * hurwitzZeta (y : UnitAddCircle) (s + 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hderiv_eq y hy
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, hiter_s1 m hm x hx]
      have harg : s + 1 + (m : ℂ) = s + ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [harg]
      calc -s * ((-1 : ℂ) ^ m * Complex.ascPochhammer (s + 1) m *
            hurwitzZeta (x : UnitAddCircle) (s + ((m + 1 : ℕ) : ℂ)))
          = ((-1 : ℂ) * (-1 : ℂ) ^ m) * (s * Complex.ascPochhammer (s + 1) m) *
              hurwitzZeta (x : UnitAddCircle) (s + ((m + 1 : ℕ) : ℂ)) := by ring
        _ = (-1 : ℂ) ^ (m + 1) * Complex.ascPochhammer s (m + 1) *
              hurwitzZeta (x : UnitAddCircle) (s + ((m + 1 : ℕ) : ℂ)) := by
            rw [← pow_succ', ascPochhammer_mul_add]

/-- The shifted even Hurwitz zeta function $\delta \mapsto \zeta_{\mathrm{even}}(s, 1/2 + \delta)$
is $C^n$ on $[-1/4, 1/4]$ whenever $s \notin \{1, 0, -1, \dots, 1 - n\}$. -/
theorem contDiffOn_hurwitzZetaEven_half_add (n : ℕ) {s : ℂ}
    (hs : ∀ k : ℕ, k ≤ n → s ≠ 1 - (k : ℂ)) :
    ContDiffOn ℝ n (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s)
      (Icc (-1 / 4 : ℝ) (1 / 4)) := by
  have hcd := (contDiffOn_hurwitzZeta_Ioo n hs).1
  have hmaps1 : MapsTo (fun δ : ℝ ↦ 1 / 2 + δ) (Icc (-1 / 4 : ℝ) (1 / 4)) (Ioo (0 : ℝ) 1) :=
    fun δ hδ ↦ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hmaps2 : MapsTo (fun δ : ℝ ↦ 1 / 2 - δ) (Icc (-1 / 4 : ℝ) (1 / 4)) (Ioo (0 : ℝ) 1) :=
    fun δ hδ ↦ ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hc1 : ContDiffOn ℝ n (fun δ : ℝ ↦ hurwitzZeta (((1 / 2 + δ : ℝ) : UnitAddCircle)) s)
      (Icc (-1 / 4 : ℝ) (1 / 4)) :=
    hcd.comp ((contDiff_const.add contDiff_id).contDiffOn) hmaps1
  have hc2 : ContDiffOn ℝ n (fun δ : ℝ ↦ hurwitzZeta (((1 / 2 - δ : ℝ) : UnitAddCircle)) s)
      (Icc (-1 / 4 : ℝ) (1 / 4)) :=
    hcd.comp ((contDiff_const.sub contDiff_id).contDiffOn) hmaps2
  refine ((hc1.add hc2).div_const 2).congr fun δ _ ↦ ?_
  have hneg : -(((1 / 2 + δ : ℝ) : UnitAddCircle)) = ((1 / 2 - δ : ℝ) : UnitAddCircle) := by
    rw [← unitAddCircle_one_sub]
    congr 1; ring
  rw [hurwitzZetaEven_eq, hneg]

/-- Exact formula for the $k$-th derivative of
$\delta \mapsto \zeta_{\mathrm{even}}(s, 1/2 + \delta)$ at $\delta = 0$ for $k \le n$,
assuming $s \notin \{1, 0, \dots, 1 - n\}$: it vanishes for odd $k$ and equals
$(s)_k\,\zeta_{\mathrm{even}}(s + k, 1/2)$ for even $k$. -/
theorem iteratedDeriv_hurwitzZetaEven_half_add {n k : ℕ} (hk : k ≤ n) {s : ℂ}
    (hs : ∀ j : ℕ, j ≤ n → s ≠ 1 - (j : ℂ)) :
    iteratedDeriv k (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) 0 =
      if Even k then Complex.ascPochhammer s k *
        hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) (s + (k : ℂ)) else 0 := by
  have hcd := (contDiffOn_hurwitzZeta_Ioo n hs).1
  have hiter := (contDiffOn_hurwitzZeta_Ioo n hs).2 k hk
  let g : ℝ → ℂ := fun y : ℝ ↦ hurwitzZeta (y : UnitAddCircle) s
  have hcd_half_n : ContDiffAt ℝ n g (1 / 2) :=
    hcd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have hcd_half : ContDiffAt ℝ k g (1 / 2) :=
    hcd_half_n.of_le (by exact_mod_cast hk)
  have heq : (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) =
      fun δ : ℝ ↦ (g (1 / 2 + δ) + g (1 / 2 - δ)) / 2 := by
    ext δ
    have hneg : -(((1 / 2 + δ : ℝ) : UnitAddCircle)) = ((1 / 2 - δ : ℝ) : UnitAddCircle) := by
      rw [← unitAddCircle_one_sub]
      congr 1; ring
    rw [hurwitzZetaEven_eq, hneg]
  have hadd_cd : ContDiffAt ℝ k (fun δ : ℝ ↦ g (1 / 2 + δ)) 0 :=
    ContDiffAt.fun_comp (0 : ℝ) (by simpa [one_div] using hcd_half)
      (contDiff_const.add contDiff_id).contDiffAt
  have hsub_cd : ContDiffAt ℝ k (fun δ : ℝ ↦ g (1 / 2 - δ)) 0 :=
    ContDiffAt.fun_comp (0 : ℝ) (by simpa [one_div] using hcd_half)
      (contDiff_const.sub contDiff_id).contDiffAt
  have hd1 : iteratedDeriv k (fun δ : ℝ ↦ g (1 / 2 + δ)) 0 = iteratedDeriv k g (1 / 2) := by
    rw [iteratedDeriv_comp_const_add]
    simp
  have hd2 : iteratedDeriv k (fun δ : ℝ ↦ g (1 / 2 - δ)) 0 =
      (-1 : ℝ) ^ k • iteratedDeriv k g (1 / 2) := by
    rw [iteratedDeriv_comp_const_sub]
    simp
  rw [heq, iteratedDeriv_div_const, iteratedDeriv_fun_add hadd_cd hsub_cd, hd1, hd2]
  have hval := hiter (1 / 2) ⟨by norm_num, by norm_num⟩
  change iteratedDeriv k g (1 / 2) =
    (-1 : ℂ) ^ k * Complex.ascPochhammer s k *
      hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (s + (k : ℂ)) at hval
  have hneg_half : -(((1 / 2 : ℝ) : UnitAddCircle)) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← unitAddCircle_one_sub]; norm_num
  rw [hurwitzZetaEven_eq, hneg_half]
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left he, he.neg_one_pow, one_smul, hval, he.neg_one_pow, one_mul]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow, neg_one_smul]
    simp

/-- Degree-5 Taylor approximation bound around $a = 1/2$ for `hurwitzZetaEven`, valid for
all $s \notin \{1, 0, -1, -2, -3, -4, -5\}$:
$\zeta_{\mathrm{even}}(s, 1/2 + \delta) = \zeta_{\mathrm{even}}(s, 1/2)
+ \frac{s(s+1)}{2}\zeta_{\mathrm{even}}(s + 2, 1/2)\,\delta^2
+ \frac{s(s+1)(s+2)(s+3)}{24}\zeta_{\mathrm{even}}(s + 4, 1/2)\,\delta^4 + O(\delta^6)$
uniformly on $\delta \in [0, 1/4]$. -/
theorem exists_taylor_bound_hurwitzZetaEven_half_add {s : ℂ}
    (hs : ∀ k : ℕ, k ≤ 6 → s ≠ 1 - (k : ℂ)) :
    ∃ C : ℝ, ∀ δ ∈ Icc (0 : ℝ) (1 / 4),
      ‖hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s -
        (hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) s +
          (Complex.ascPochhammer s 2 / 2) *
            hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) (s + 2) * (δ : ℂ) ^ 2 +
          (Complex.ascPochhammer s 4 / 24) *
            hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) (s + 4) * (δ : ℂ) ^ 4)‖ ≤
        C * δ ^ 6 := by
  let f : ℝ → ℂ := fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s
  have hcd6 : ContDiffOn ℝ 6 f (Icc (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_hurwitzZetaEven_half_add 6 hs
  have hsub : Icc (0 : ℝ) (1 / 4) ⊆ Icc (-1 / 4 : ℝ) (1 / 4) :=
    Icc_subset_Icc_left (by norm_num)
  have hcd6_0 : ContDiffOn ℝ 6 f (Icc (0 : ℝ) (1 / 4)) := hcd6.mono hsub
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 5) hcd6_0
  refine ⟨C, fun δ hδ ↦ ?_⟩
  have hrem := hC δ hδ
  have hiter : ∀ k ≤ 5,
      iteratedDerivWithin k f (Icc (0 : ℝ) (1 / 4)) 0 = iteratedDeriv k f 0 := by
    intro k hk
    have hcd_k : ContDiffAt ℝ k f 0 :=
      (hcd6.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).of_le
        (by exact_mod_cast (by omega : k ≤ 6))
    have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) (1 / 4)) := uniqueDiffOn_Icc (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hcd_k ⟨le_rfl, by norm_num⟩]
  have h0 : iteratedDerivWithin 0 f (Icc (0 : ℝ) (1 / 4)) 0 =
      hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) s := by
    rw [hiter 0 (by omega)]
    change iteratedDeriv 0
      (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) 0 = _
    rw [iteratedDeriv_hurwitzZetaEven_half_add (n := 6) (k := 0) (by omega) hs,
      ite_eq_left (by decide), Complex.ascPochhammer_zero]
    simp
  have h1 : iteratedDerivWithin 1 f (Icc (0 : ℝ) (1 / 4)) 0 = 0 := by
    rw [hiter 1 (by omega)]
    change iteratedDeriv 1
      (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) 0 = _
    rw [iteratedDeriv_hurwitzZetaEven_half_add (n := 6) (k := 1) (by omega) hs,
      ite_eq_right (by decide)]
  have h2 : iteratedDerivWithin 2 f (Icc (0 : ℝ) (1 / 4)) 0 =
      Complex.ascPochhammer s 2 * hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) (s + 2) := by
    rw [hiter 2 (by omega)]
    change iteratedDeriv 2
      (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) 0 = _
    rw [iteratedDeriv_hurwitzZetaEven_half_add (n := 6) (k := 2) (by omega) hs,
      ite_eq_left (by decide)]
    push_cast; rfl
  have h3 : iteratedDerivWithin 3 f (Icc (0 : ℝ) (1 / 4)) 0 = 0 := by
    rw [hiter 3 (by omega)]
    change iteratedDeriv 3
      (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) 0 = _
    rw [iteratedDeriv_hurwitzZetaEven_half_add (n := 6) (k := 3) (by omega) hs,
      ite_eq_right (by decide)]
  have h4 : iteratedDerivWithin 4 f (Icc (0 : ℝ) (1 / 4)) 0 =
      Complex.ascPochhammer s 4 * hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) (s + 4) := by
    rw [hiter 4 (by omega)]
    change iteratedDeriv 4
      (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) 0 = _
    rw [iteratedDeriv_hurwitzZetaEven_half_add (n := 6) (k := 4) (by omega) hs,
      ite_eq_left (by decide)]
    push_cast; rfl
  have h5 : iteratedDerivWithin 5 f (Icc (0 : ℝ) (1 / 4)) 0 = 0 := by
    rw [hiter 5 (by omega)]
    change iteratedDeriv 5
      (fun δ : ℝ ↦ hurwitzZetaEven (((1 / 2 + δ : ℝ) : UnitAddCircle)) s) 0 = _
    rw [iteratedDeriv_hurwitzZetaEven_half_add (n := 6) (k := 5) (by omega) hs,
      ite_eq_right (by decide)]
  have htay : taylorWithinEval f 5 (Icc (0 : ℝ) (1 / 4)) 0 δ =
      hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) s +
        (Complex.ascPochhammer s 2 / 2) *
          hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) (s + 2) * (δ : ℂ) ^ 2 +
        (Complex.ascPochhammer s 4 / 24) *
          hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) (s + 4) * (δ : ℂ) ^ 4 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [h0, h1, h2, h3, h4, h5]
    norm_num [Nat.factorial, real_smul]
    ring
  rw [htay] at hrem
  simpa [f] using hrem

/-- Cosine zeta series centered at $a = 1 / 2$: for $\mathrm{Re}(w) > 1$ and
$\delta \in \mathbb{R}$,
$\mathrm{cosZeta}(1/2 + \delta, w) = \sum_{n=0}^\infty (-1)^n \cos(2\pi \delta n) / n^w$. -/
theorem cosZeta_half_add_eq_tsum {w : ℂ} (hw : 1 < w.re) (δ : ℝ) :
    cosZeta (((1 / 2 + δ : ℝ) : UnitAddCircle)) w =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (Real.cos (2 * Real.pi * δ * n) : ℂ) / (n : ℂ) ^ w := by
  rw [(hasSum_nat_cosZeta (1 / 2 + δ) hw).tsum_eq.symm]
  refine tsum_congr fun n ↦ ?_
  have hangle : 2 * Real.pi * (1 / 2 + δ) * n = 2 * Real.pi * δ * n + n * Real.pi := by ring
  rw [hangle, Real.cos_add_nat_mul_pi]
  push_cast
  ring

end HurwitzZeta
