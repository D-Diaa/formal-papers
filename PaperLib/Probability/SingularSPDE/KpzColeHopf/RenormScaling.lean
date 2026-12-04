module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.PathNoise
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic

/-!
# Exponential Moment, Wraparound, and Small-Interval Bounds for KPZ Renormalization

This module establishes the quantitative probabilistic estimates for the renormalized
Feynman–Kac weight $\Phi_\varepsilon(t, B) = \exp(Q_\varepsilon(t, B) - c_\varepsilon t)$
under standard Brownian motion `gluedWienerPath` on `stdWienerInfinitePi`.

## Main results

* `ProbabilityTheory.KpzColeHopf.integral_exp_mul_le_of_bounded_zero_mean`: Hoeffding's
  sub-Gaussian bound for bounded mean-zero random variables.
* `ProbabilityTheory.KpzColeHopf.integral_exp_sum_shift_blocks_le`: even/odd block splitting
  MGF bound via `integral_prod_disjoint_blocks`.
* `ProbabilityTheory.KpzColeHopf.abs_pathQuadReal_sub_scaled_kpzZ_le`: Brownian-scaling
  reduction from $Q_\varepsilon^{\mathbb{R}}(t, \gamma)$ to $\varepsilon \int_0^{t/\varepsilon^2}
  Z_s(\tilde{\gamma})\,\mathrm{d}s$ with explicit boundary remainder.
* `ProbabilityTheory.KpzColeHopf.integral_exp_scaled_kpzZ_sub_c0_le`: sharp uniform sub-Gaussian
  MGF bound for the centered scaled $Z$-integral.
* `ProbabilityTheory.KpzColeHopf.wraparound_exp_moment_le`: unified all-$\lambda$ exponential
  moment bound for the torus-wraparound error $|Q_\varepsilon - Q_\varepsilon^{\mathbb{R}}|$.
* `ProbabilityTheory.KpzColeHopf.exists_uniform_Lp_renormFactor` and
  `ProbabilityTheory.KpzColeHopf.exists_small_interval_renormFactor_fourth`: uniform $L^p$
  bounds and small-interval fourth-moment estimate $\mathbb{E}[(\Phi_\varepsilon(\delta, B)
  - 1)^4] \le C_T \delta^2$.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.KpzColeHopf

section ElementaryBounds

private lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnn : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnn u hu
    · simpa only [Real.cosh_neg, neg_sq] using hnn (-u) (neg_nonneg.mpr hu)
  intro x hx
  have haux : ∀ y ∈ Ici (0 : ℝ), 0 ≤ y * Real.cosh y - Real.sinh y := by
    let h : ℝ → ℝ := fun y ↦ y * Real.cosh y - Real.sinh y
    have hdh : ∀ y : ℝ, HasDerivAt h (y * Real.sinh y) y := fun y ↦ by
      have h1 := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      convert h1 using 1
      · funext t; rfl
      · dsimp [id]; ring
    have hmono : MonotoneOn h (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ ↦ (hdh y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hdh y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [(hdh y).deriv]
          have hy0 : 0 ≤ y := (interior_subset hy)
          exact mul_nonneg hy0 (Real.sinh_nonneg_iff.mpr hy0))
    intro y hy
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]; exact hmono self_mem_Ici hy hy
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2)) * Real.cosh y
  have hdg : ∀ y : ℝ, HasDerivAt g
      (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := fun y ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-y) y := by
      convert (((hasDerivAt_pow 2 y).div_const 2).neg) using 1; ring
    have hmul := (harg.exp).mul (Real.hasDerivAt_cosh y)
    convert hmul using 1; ring
  have hanti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ ↦ (hdg y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hdg y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hdg y).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (sub_nonpos.mpr (sub_nonneg.mp (haux y (interior_subset hy)))))
  have hgx : g x ≤ g 0 := hanti self_mem_Ici hx hx
  simp only [g, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
    mul_one] at hgx
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  calc Real.cosh x = Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hgx hpos.le
    _ = Real.exp (x ^ 2 / 2) := mul_one _

/-- **Hoeffding's lemma**: a bounded mean-zero real random variable $|X| \le A$ satisfies
$\mathbb{E}[e^{\lambda X}] \le e^{\lambda^2 A^2 / 2}$ for every $\lambda \in \mathbb{R}$. -/
public lemma integral_exp_mul_le_of_bounded_zero_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hX_m : AEStronglyMeasurable X P) (hbd : ∀ ω, |X ω| ≤ A)
    (hmean : ∫ ω, X ω ∂P = 0) (lam : ℝ) :
    ∫ ω, Real.exp (lam * X ω) ∂P ≤ Real.exp (lam ^ 2 * A ^ 2 / 2) := by
  by_cases hA0 : A = 0
  · subst hA0
    have hX0 : ∀ ω, X ω = 0 := fun ω ↦ abs_nonpos_iff.mp (hbd ω)
    simp [hX0]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hpt : ∀ ω, Real.exp (lam * X ω) ≤
      Real.cosh (lam * A) + (Real.sinh (lam * A) / A) * X ω := fun ω ↦ by
    have hab : -A ≤ X ω ∧ X ω ≤ A := abs_le.mp (hbd ω)
    let p : ℝ := (A + X ω) / (2 * A)
    let q : ℝ := (A - X ω) / (2 * A)
    have hp : 0 ≤ p := div_nonneg (by linarith) (by positivity)
    have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
    have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hApos.ne']; ring
    have hcomb : p * (lam * A) + q * (-(lam * A)) = lam * X ω := by
      dsimp only [p, q]; field_simp [hApos.ne']; ring
    have hconv := convexOn_exp.2 (mem_univ (lam * A)) (mem_univ (-(lam * A))) hp hq hpq
    simp only [smul_eq_mul] at hconv
    rw [hcomb] at hconv
    refine hconv.trans_eq ?_
    rw [Real.cosh_eq, Real.sinh_eq]
    dsimp only [p, q]; field_simp [hApos.ne']; ring
  have hint_exp : Integrable (fun ω ↦ Real.exp (lam * X ω)) P :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hX_m.const_mul lam))
      (Real.exp (|lam| * A)) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd ω) (abs_nonneg _))))
  have hint_X : Integrable X P :=
    Integrable.of_bound hX_m A (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbd ω))
  have hint_rhs : Integrable (fun ω ↦ Real.cosh (lam * A) + (Real.sinh (lam * A) / A) * X ω) P :=
    (integrable_const _).add (hint_X.const_mul _)
  refine (integral_mono hint_exp hint_rhs hpt).trans ?_
  rw [integral_add (integrable_const _) (hint_X.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hmean, mul_zero, add_zero]
  have hsq : (lam * A) ^ 2 / 2 = lam ^ 2 * A ^ 2 / 2 := by ring
  rw [← hsq]
  exact cosh_le_exp_half_sq (lam * A)

public lemma exp_sub_one_le_mul_exp {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope Real.exp (fun t ↦ Real.exp t) hx_pos
    Real.continuous_exp.continuousOn (fun t _ ↦ Real.hasDerivAt_exp t)
  rw [Real.exp_zero, sub_zero] at hsl
  have hmul : Real.exp x - 1 = x * Real.exp c := by
    have := (div_eq_iff hx_pos.ne').mp hsl.symm
    linarith
  rw [hmul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hc.2.le.trans hxM)) hx_pos.le

public lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    exact exp_sub_one_le_mul_exp hx le_rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), neg_sub, abs_of_nonpos hx]
    have h1 : 1 - Real.exp x = Real.exp x * (Real.exp (-x) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h1]
    have h2 : Real.exp (-x) - 1 ≤ (-x) * Real.exp (-x) :=
      exp_sub_one_le_mul_exp (neg_nonneg.mpr hx) le_rfl
    calc Real.exp x * (Real.exp (-x) - 1)
        ≤ 1 * ((-x) * Real.exp (-x)) := mul_le_mul (Real.exp_le_one_iff.mpr hx) h2
          (sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hx))) zero_le_one
      _ = (-x) * Real.exp (-x) := one_mul _

public lemma integral_pow_abs_le_of_exp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {lam C : ℝ} (hlam : 0 < lam) (hX_m : AEStronglyMeasurable X P)
    (hint : Integrable (fun ω ↦ Real.exp (lam * |X ω|)) P)
    (hbd : ∫ ω, Real.exp (lam * |X ω|) ∂P ≤ C) (m : ℕ) :
    Integrable (fun ω ↦ |X ω| ^ m) P ∧
      ∫ ω, |X ω| ^ m ∂P ≤ (m.factorial : ℝ) / lam ^ m * C := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpt : ∀ ω, |X ω| ^ m ≤ ((m.factorial : ℝ) / lam ^ m) * Real.exp (lam * |X ω|) := fun ω ↦ by
    have h1 := Real.pow_div_factorial_le_exp (lam * |X ω|) (mul_nonneg hlam.le (abs_nonneg (X ω))) m
    rw [mul_pow] at h1
    have h2 : lam ^ m * |X ω| ^ m ≤ (m.factorial : ℝ) * Real.exp (lam * |X ω|) :=
      ((div_le_iff₀ hfac_pos).mp h1).trans_eq (mul_comm _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlam m), mul_comm (|X ω| ^ m)]
    exact h2
  have hmeas : AEStronglyMeasurable (fun ω ↦ |X ω| ^ m) P := (hX_m.norm).pow m
  have hint_m : Integrable (fun ω ↦ |X ω| ^ m) P :=
    (hint.const_mul _).mono' hmeas (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]; exact hpt ω)
  refine ⟨hint_m, (integral_mono hint_m (hint.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbd (by positivity)

public lemma gluedWienerProcess_sub_fourth_moment_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Integrable (fun om ↦
        |gluedWienerProcess u.toNNReal om - gluedWienerProcess v.toNNReal om| ^ 4)
      stdWienerInfinitePi ∧
    ∫ om, |gluedWienerProcess u.toNNReal om - gluedWienerProcess v.toNNReal om| ^ 4
        ∂stdWienerInfinitePi ≤ 48 * Real.exp (1 / 2) * |u - v| ^ 2 := by
  let s : ℝ≥0 := min u.toNNReal v.toNNReal
  let t : ℝ≥0 := max u.toNNReal v.toNNReal
  have hst : s ≤ t := min_le_max
  have habs_eq : ∀ om,
      |gluedWienerProcess u.toNNReal om - gluedWienerProcess v.toNNReal om| =
      |(gluedWienerProcess t - gluedWienerProcess s) om| := fun om ↦ by
    simp only [Pi.sub_apply, s, t]
    rcases le_total u.toNNReal v.toNNReal with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hd_eq : ((t - s : ℝ≥0) : ℝ) = |u - v| := by
    rw [NNReal.coe_sub hst]
    simp only [s, t]
    rcases le_total u v with h | h
    · have hn : u.toNNReal ≤ v.toNNReal := Real.toNNReal_le_toNNReal h
      rw [max_eq_right hn, min_eq_left hn, Real.coe_toNNReal _ hv, Real.coe_toNNReal _ hu,
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · have hn : v.toNNReal ≤ u.toNNReal := Real.toNNReal_le_toNNReal h
      rw [max_eq_left hn, min_eq_right hn, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hv,
        abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases hd0 : |u - v| = 0
  · have huv : u = v := sub_eq_zero.mp (abs_eq_zero.mp hd0)
    subst huv
    simp
  have hd_pos : 0 < |u - v| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
  have hlaw := hasLaw_sub_gluedWienerProcess hst
  let X : (ℕ → C(unitInterval, ℝ)) → ℝ := gluedWienerProcess t - gluedWienerProcess s
  have hX_m : Measurable X :=
    (measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)
  let lam : ℝ := (Real.sqrt |u - v|)⁻¹
  have hlam_pos : 0 < lam := by positivity
  have hint_c : ∀ c : ℝ, Integrable (fun om ↦ Real.exp (c * X om)) stdWienerInfinitePi := fun c ↦ by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (c * x)) (gaussianReal 0 (t - s)) :=
      integrable_exp_mul_gaussianReal c
    rw [← hlaw.map_eq] at h1
    exact (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      hX_m.aemeasurable).mp h1
  have hint_abs : Integrable (fun om ↦ Real.exp (lam * |X om|)) stdWienerInfinitePi := by
    refine ((hint_c lam).add (hint_c (-lam))).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp
        hX_m).aestronglyMeasurable) (.of_forall fun om ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_total 0 (X om) with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-lam) * X om)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (lam * X om)]
  have hmgf : ∀ c : ℝ, ∫ om, Real.exp (c * X om) ∂stdWienerInfinitePi =
      Real.exp (|u - v| * c ^ 2 / 2) := fun c ↦ by
    have h := mgf_gaussianReal hlaw c
    rw [mgf] at h
    rw [h, zero_mul, zero_add, hd_eq]
  have hint_bd : ∫ om, Real.exp (lam * |X om|) ∂stdWienerInfinitePi ≤ 2 * Real.exp (1 / 2) := by
    have hle : ∀ om, Real.exp (lam * |X om|) ≤
        Real.exp (lam * X om) + Real.exp ((-lam) * X om) := fun om ↦ by
      rcases le_total 0 (X om) with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-lam) * X om)]
      · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (lam * X om)]
    refine (integral_mono hint_abs ((hint_c lam).add (hint_c (-lam))) hle).trans ?_
    change ∫ om, (Real.exp (lam * X om) + Real.exp ((-lam) * X om)) ∂stdWienerInfinitePi ≤ _
    rw [integral_add (hint_c lam) (hint_c (-lam)), hmgf lam, hmgf (-lam), neg_sq]
    have hsq : |u - v| * lam ^ 2 / 2 = 1 / 2 := by
      dsimp only [lam]
      rw [inv_pow, Real.sq_sqrt hd_pos.le, mul_inv_cancel₀ hd_pos.ne']
    rw [hsq]; ring_nf; rfl
  obtain ⟨hi, hbd⟩ := integral_pow_abs_le_of_exp_bound hlam_pos hX_m.aestronglyMeasurable
    hint_abs hint_bd 4
  have hlam4 : lam ^ 4 = (|u - v| ^ 2)⁻¹ := by
    dsimp only [lam]
    have h4 : (4 : ℕ) = 2 * 2 := rfl
    rw [inv_pow, h4, pow_mul, Real.sq_sqrt hd_pos.le]
  have heq_f : (fun om ↦
        |gluedWienerProcess u.toNNReal om - gluedWienerProcess v.toNNReal om| ^ 4) =
      fun om ↦ |X om| ^ 4 := funext fun om ↦ by rw [habs_eq om]
  rw [heq_f]
  refine ⟨hi, hbd.trans_eq ?_⟩
  rw [hlam4, div_inv_eq_mul]
  norm_num [Nat.factorial]
  ring

end ElementaryBounds

section EvenOddBlockMGF

private lemma sum_fin_eq_sum_even_add_sum_odd (N : ℕ) (f : Fin N → ℝ) :
    ∑ j : Fin N, f j =
      (∑ k : Fin ((N + 1) / 2), f ⟨2 * k.1, by omega⟩) +
      (∑ k : Fin (N / 2), f ⟨2 * k.1 + 1, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin N ↦ j.1 % 2 = 0)]
  congr 1
  · symm
    refine Finset.sum_bij (fun (k : Fin ((N + 1) / 2)) _ ↦ (⟨2 * k.1, by omega⟩ : Fin N))
      (fun k _ ↦ by simp) (fun k₁ _ k₂ _ h ↦ by ext; simp only [Fin.mk.injEq] at h; omega)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · symm
    refine Finset.sum_bij (fun (k : Fin (N / 2)) _ ↦ (⟨2 * k.1 + 1, by omega⟩ : Fin N))
      (fun k _ ↦ by simp) (fun k₁ _ k₂ _ h ↦ by ext; simp only [Fin.mk.injEq] at h; omega)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- **Even/odd block splitting MGF bound**: if `G` depends on a block of length $2h$ and satisfies
$\mathbb{E}[\exp(2 G(\mathrm{trunc}_{2h}(B)))] \le \exp(2 M_0)$, then the sum of $N$ overlapping
shifts at step $h$ satisfies $\mathbb{E}[\exp(\sum_{j=0}^{N-1} G_j)] \le \exp(N M_0)$. -/
public lemma integral_exp_sum_shift_blocks_le {N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {G : C(ℝ≥0, ℝ) → ℝ} (hG_m : Measurable G) {M₀ : ℝ}
    (hG_int : Integrable (fun om ↦
      Real.exp (2 * G (truncPath (2 * h).toNNReal (gluedWienerPath om)))) stdWienerInfinitePi)
    (hG_bd : ∫ om, Real.exp (2 * G (truncPath (2 * h).toNNReal (gluedWienerPath om)))
      ∂stdWienerInfinitePi ≤ Real.exp (2 * M₀)) :
    Integrable (fun om ↦ Real.exp (∑ j : Fin N,
      G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal (gluedWienerPath om)))))
      stdWienerInfinitePi ∧
    ∫ om, Real.exp (∑ j : Fin N,
        G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal (gluedWienerPath om))))
        ∂stdWienerInfinitePi ≤ Real.exp ((N : ℝ) * M₀) := by
  let n₁ : ℕ := (N + 1) / 2
  let n₂ : ℕ := N / 2
  have hn_sum : n₁ + n₂ = N := by omega
  let ev (om : ℕ → C(unitInterval, ℝ)) : ℝ := Real.exp (∑ k : Fin n₁,
    G (truncPath (2 * h).toNNReal (shiftPath ((2 * (k : ℝ)) * h).toNNReal (gluedWienerPath om))))
  let od (om : ℕ → C(unitInterval, ℝ)) : ℝ := Real.exp (∑ k : Fin n₂,
    G (truncPath (2 * h).toNNReal
      (shiftPath (((2 * (k : ℝ) + 1) * h)).toNNReal (gluedWienerPath om))))
  have heq_prod : ∀ om, Real.exp (∑ j : Fin N,
      G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal (gluedWienerPath om)))) =
      ev om * od om := fun om ↦ by
    rw [sum_fin_eq_sum_even_add_sum_odd, Real.exp_add]
    congr 2 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> push_cast <;> rfl
  let F : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ Real.exp (2 * G γ)
  have hF_m : Measurable F := Real.continuous_exp.measurable.comp (measurable_const.mul hG_m)
  let a₁ : Fin n₁ → ℝ≥0 := fun k ↦ ((2 * (k : ℝ)) * h).toNNReal
  let b₁ : Fin n₁ → ℝ≥0 := fun k ↦ ((2 * (k : ℝ) + 2) * h).toNNReal
  have hab₁ : ∀ k : Fin n₁, a₁ k ≤ b₁ k := fun k ↦
    Real.toNNReal_le_toNNReal (by nlinarith [Nat.cast_nonneg (α := ℝ) k.1])
  have hsep₁ : ∀ i j : Fin n₁, i < j → b₁ i ≤ a₁ j := fun i j hij ↦ by
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    exact Real.toNNReal_le_toNNReal (by nlinarith)
  have hba₁ : ∀ k : Fin n₁, b₁ k - a₁ k = (2 * h).toNNReal := fun k ↦ by
    ext
    rw [NNReal.coe_sub (hab₁ k), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  let a₂ : Fin n₂ → ℝ≥0 := fun k ↦ ((2 * (k : ℝ) + 1) * h).toNNReal
  let b₂ : Fin n₂ → ℝ≥0 := fun k ↦ ((2 * (k : ℝ) + 3) * h).toNNReal
  have hab₂ : ∀ k : Fin n₂, a₂ k ≤ b₂ k := fun k ↦
    Real.toNNReal_le_toNNReal (by nlinarith [Nat.cast_nonneg (α := ℝ) k.1])
  have hsep₂ : ∀ i j : Fin n₂, i < j → b₂ i ≤ a₂ j := fun i j hij ↦ by
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    exact Real.toNNReal_le_toNNReal (by nlinarith)
  have hba₂ : ∀ k : Fin n₂, b₂ k - a₂ k = (2 * h).toNNReal := fun k ↦ by
    ext
    rw [NNReal.coe_sub (hab₂ k), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  have hev_sq : (fun om ↦ ev om ^ 2) = fun om ↦ ∏ k : Fin n₁,
      F (truncPath (b₁ k - a₁ k) (shiftPath (a₁ k) (gluedWienerPath om))) := funext fun om ↦ by
    dsimp only [ev, F]
    rw [sq, ← Real.exp_add, ← two_mul, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ by rw [hba₁ k]
  have hod_sq : (fun om ↦ od om ^ 2) = fun om ↦ ∏ k : Fin n₂,
      F (truncPath (b₂ k - a₂ k) (shiftPath (a₂ k) (gluedWienerPath om))) := funext fun om ↦ by
    dsimp only [od, F]
    rw [sq, ← Real.exp_add, ← two_mul, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ by rw [hba₂ k]
  have hint_ev2 : Integrable (fun om ↦ ev om ^ 2) stdWienerInfinitePi := by
    rw [hev_sq]
    exact integrable_prod_disjoint_blocks hab₁ hsep₁ (fun _ ↦ hF_m)
      (fun k ↦ by rw [hba₁ k]; exact hG_int)
  have hint_od2 : Integrable (fun om ↦ od om ^ 2) stdWienerInfinitePi := by
    rw [hod_sq]
    exact integrable_prod_disjoint_blocks hab₂ hsep₂ (fun _ ↦ hF_m)
      (fun k ↦ by rw [hba₂ k]; exact hG_int)
  have hev_bd : ∫ om, ev om ^ 2 ∂stdWienerInfinitePi ≤ Real.exp ((n₁ : ℝ) * M₀) ^ 2 := by
    rw [hev_sq, integral_prod_disjoint_blocks hab₁ hsep₁ (fun _ ↦ hF_m)
      (fun k ↦ by rw [hba₁ k]; exact hG_int)]
    simp_rw [hba₁]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (∫ om, F (truncPath (2 * h).toNNReal (gluedWienerPath om)) ∂stdWienerInfinitePi) ^ n₁
        ≤ Real.exp (2 * M₀) ^ n₁ :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.exp_nonneg _) hG_bd n₁
      _ = Real.exp ((n₁ : ℝ) * M₀) ^ 2 := by
          rw [← Real.exp_nat_mul, sq, ← Real.exp_add]; congr 1; ring
  have hod_bd : ∫ om, od om ^ 2 ∂stdWienerInfinitePi ≤ Real.exp ((n₂ : ℝ) * M₀) ^ 2 := by
    rw [hod_sq, integral_prod_disjoint_blocks hab₂ hsep₂ (fun _ ↦ hF_m)
      (fun k ↦ by rw [hba₂ k]; exact hG_int)]
    simp_rw [hba₂]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (∫ om, F (truncPath (2 * h).toNNReal (gluedWienerPath om)) ∂stdWienerInfinitePi) ^ n₂
        ≤ Real.exp (2 * M₀) ^ n₂ :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.exp_nonneg _) hG_bd n₂
      _ = Real.exp ((n₂ : ℝ) * M₀) ^ 2 := by
          rw [← Real.exp_nat_mul, sq, ← Real.exp_add]; congr 1; ring
  let A : ℝ := Real.exp ((n₁ : ℝ) * M₀)
  let B : ℝ := Real.exp ((n₂ : ℝ) * M₀)
  have hA_pos : 0 < A := Real.exp_pos _
  have hB_pos : 0 < B := Real.exp_pos _
  have hamgm : ∀ om, ev om * od om ≤ (B / (2 * A)) * ev om ^ 2 + (A / (2 * B)) * od om ^ 2 :=
    fun om ↦ by
      have hsq : 0 ≤ (B * ev om - A * od om) ^ 2 := sq_nonneg _
      have h2 : 2 * A * B * (ev om * od om) ≤ B ^ 2 * ev om ^ 2 + A ^ 2 * od om ^ 2 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 2 * A * B)
      calc ev om * od om = 2 * A * B * (ev om * od om) / (2 * A * B) := by
            field_simp [hA_pos.ne', hB_pos.ne']
        _ ≤ (B ^ 2 * ev om ^ 2 + A ^ 2 * od om ^ 2) / (2 * A * B) := hdiv
        _ = (B / (2 * A)) * ev om ^ 2 + (A / (2 * B)) * od om ^ 2 := by
            field_simp [hA_pos.ne', hB_pos.ne']
  have hmeas_lhs : Measurable fun om ↦ Real.exp (∑ j : Fin N,
      G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal (gluedWienerPath om)))) :=
    Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun j _ ↦
      hG_m.comp ((measurable_truncPath _).comp ((measurable_shiftPath _).comp
        measurable_gluedWienerPath)))
  have hint_rhs : Integrable (fun om ↦
      (B / (2 * A)) * ev om ^ 2 + (A / (2 * B)) * od om ^ 2) stdWienerInfinitePi :=
    (hint_ev2.const_mul _).add (hint_od2.const_mul _)
  have hint_lhs : Integrable (fun om ↦ Real.exp (∑ j : Fin N,
      G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal (gluedWienerPath om)))))
      stdWienerInfinitePi :=
    hint_rhs.mono' hmeas_lhs.aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), heq_prod om]; exact hamgm om)
  refine ⟨hint_lhs, ?_⟩
  calc ∫ om, Real.exp (∑ j : Fin N,
          G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal (gluedWienerPath om))))
          ∂stdWienerInfinitePi
      ≤ ∫ om, ((B / (2 * A)) * ev om ^ 2 + (A / (2 * B)) * od om ^ 2) ∂stdWienerInfinitePi :=
        integral_mono hint_lhs hint_rhs fun om ↦ by rw [heq_prod om]; exact hamgm om
    _ = (B / (2 * A)) * (∫ om, ev om ^ 2 ∂stdWienerInfinitePi) +
        (A / (2 * B)) * (∫ om, od om ^ 2 ∂stdWienerInfinitePi) := by
        rw [integral_add (hint_ev2.const_mul _) (hint_od2.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hev_bd (by positivity))
          (mul_le_mul_of_nonneg_left hod_bd (by positivity))
    _ = A * B := by field_simp [hA_pos.ne', hB_pos.ne']; ring
    _ = Real.exp ((N : ℝ) * M₀) := by
        dsimp only [A, B]
        rw [← Real.exp_add, ← add_mul]
        congr 2; exact_mod_cast hn_sum

end EvenOddBlockMGF

section ReflectionAndScaling

public lemma pathQuad_negPath {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    pathQuad ρ ε t (negPath γ) = pathQuad ρ ε t γ := by
  simp only [pathQuad_apply, negPath_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
    setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
  have heq : (torusQuotient 1 fun _ ↦ Real.sqrt 2 * (-γ u.toNNReal - -γ v.toNNReal)) =
      -(torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) := by
    ext i
    simp only [torusQuotient_apply, Pi.neg_apply]
    rw [← QuotientAddGroup.mk_neg]
    congr 1; ring
  rw [heq, torusPeriodizedKernel_even_space (mollCov_even_space hρ)]

public lemma pathQuadReal_negPath {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    pathQuadReal ρ ε t (negPath γ) = pathQuadReal ρ ε t γ := by
  simp only [pathQuadReal_apply, negPath_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
    setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
  rw [parabolicRescale_of_pos _ hε, parabolicRescale_of_pos _ hε]
  congr 1
  have heq : (ε⁻¹ • fun _ : Fin 1 ↦ Real.sqrt 2 * (-γ u.toNNReal - -γ v.toNNReal)) =
      -(ε⁻¹ • fun _ : Fin 1 ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) := by
    ext i; simp; ring
  rw [heq, mollCov_even_space hρ]

public lemma renormFactor_negPath {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    renormFactor ρ ε t (negPath γ) = renormFactor ρ ε t γ := by
  simp only [renormFactor_apply, pathQuad_negPath hρ]

public lemma renormFactorReal_negPath {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    renormFactorReal ρ ε t (negPath γ) = renormFactorReal ρ ε t γ := by
  simp only [renormFactorReal_apply, pathQuadReal_negPath hρ hε]

private lemma setIntegral_Ioc_zero_comp_mul_left {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (f : ℝ → ℝ) :
    ∫ u in Ioc (0 : ℝ) t, f u = c * ∫ s in Ioc (0 : ℝ) (t / c), f (c * s) := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t / c) f hc.ne'
  rw [mul_zero, mul_div_cancel₀ t hc.ne', smul_eq_mul,
    intervalIntegral.integral_of_le (div_nonneg ht hc.le),
    intervalIntegral.integral_of_le ht] at h1
  calc ∫ u in Ioc (0 : ℝ) t, f u
      = c * (c⁻¹ * ∫ u in Ioc (0 : ℝ) t, f u) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = c * ∫ s in Ioc (0 : ℝ) (t / c), f (c * s) := by rw [← h1]

private lemma integral_Ioc_sq_eq_two_mul_upper {S : ℝ} {F : ℝ × ℝ → ℝ}
    (hFc : Continuous F) (hFsym : ∀ u v, F (u, v) = F (v, u)) :
    ∫ u in Ioc (0 : ℝ) S, ∫ v in Ioc (0 : ℝ) S, F (u, v) =
      2 * ∫ u in Ioc (0 : ℝ) S, ∫ v in Ioc u S, F (u, v) := by
  let ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (0 : ℝ) S)).prod (volume.restrict (Ioc (0 : ℝ) S))
  let T : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hTm : MeasurableSet T := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hFint : Integrable F ν := by
    have hle : ν ≤ ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Icc (0 : ℝ) S ×ˢ Icc (0 : ℝ) S) := by
      rw [← Measure.prod_restrict]
      exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact Integrable.mono_measure
      (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle
  have hTint : Integrable (T.indicator F) ν := hFint.indicator hTm
  have hI1_pt : ∀ u ∈ Ioc (0 : ℝ) S,
      (∫ v in Ioc (0 : ℝ) u, F (u, v)) = ∫ v in Ioc (0 : ℝ) S, T.indicator F (u, v) := fun u hu ↦ by
    have hsub : Ioc (0 : ℝ) u = Ioc (0 : ℝ) S ∩ Iic u := by
      ext v; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hu.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    have hind : (fun v ↦ T.indicator F (u, v)) = (Iic u).indicator (fun v ↦ F (u, v)) :=
      funext fun v ↦ by by_cases h : v ≤ u <;> simp [T, h]
    rw [hind, integral_indicator isClosed_Iic.measurableSet, Measure.restrict_restrict
      isClosed_Iic.measurableSet, inter_comm, ← hsub]
  have hI1 : ∫ u in Ioc (0 : ℝ) S, ∫ v in Ioc (0 : ℝ) u, F (u, v) =
      ∫ p, T.indicator F p ∂ν := by
    rw [integral_prod _ hTint]
    exact setIntegral_congr_fun measurableSet_Ioc hI1_pt
  have hI2 : ∫ v in Ioc (0 : ℝ) S, ∫ u in Ioc v S, F (v, u) =
      ∫ p, T.indicator F p ∂ν := by
    rw [integral_prod_symm _ hTint]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hsub : Icc v S = Ioc (0 : ℝ) S ∩ Ici v := by
      ext u; simp only [mem_Icc, mem_Ioc, mem_inter_iff, mem_Ici]
      exact ⟨fun h ↦ ⟨⟨hv.1.trans_le h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
    have hind : (fun u ↦ T.indicator F (u, v)) = (Ici v).indicator (fun u ↦ F (u, v)) :=
      funext fun u ↦ by by_cases h : v ≤ u <;> simp [T, h]
    rw [hind, integral_indicator isClosed_Ici.measurableSet, Measure.restrict_restrict
      isClosed_Ici.measurableSet, inter_comm, ← hsub, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hFsym v u
  have hsplit : ∫ u in Ioc (0 : ℝ) S, ∫ v in Ioc (0 : ℝ) S, F (u, v) =
      (∫ u in Ioc (0 : ℝ) S, ∫ v in Ioc (0 : ℝ) u, F (u, v)) +
      (∫ u in Ioc (0 : ℝ) S, ∫ v in Ioc u S, F (u, v)) := by
    have hpt : ∀ u ∈ Ioc (0 : ℝ) S, ∫ v in Ioc (0 : ℝ) S, F (u, v) =
        (∫ v in Ioc (0 : ℝ) u, F (u, v)) + (∫ v in Ioc u S, F (u, v)) := fun u hu ↦ by
      have hunion : Ioc (0 : ℝ) S = Ioc (0 : ℝ) u ∪ Ioc u S :=
        (Ioc_union_Ioc_eq_Ioc hu.1.le hu.2).symm
      have hFu_c : Continuous fun v : ℝ ↦ F (u, v) :=
        hFc.comp (continuous_const.prodMk continuous_id)
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hFu_c.integrableOn_Ioc hFu_c.integrableOn_Ioc]
    rw [setIntegral_congr_fun measurableSet_Ioc hpt]
    have h1_int : IntegrableOn (fun u ↦ ∫ v in Ioc (0 : ℝ) u, F (u, v)) (Ioc (0 : ℝ) S) volume :=
      hTint.integral_prod_left.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ (hI1_pt u hu).symm)
    have h2_int : IntegrableOn (fun u ↦ ∫ v in Ioc u S, F (u, v)) (Ioc (0 : ℝ) S) volume :=
      (hFint.integral_prod_left.sub h1_int).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          simp only [Pi.sub_apply]; linarith [hpt u hu])
    exact integral_add h1_int h2_int
  rw [hsplit, hI1, ← hI2, two_mul]

/-- Exact Brownian-scaling upper-triangle identity for the unperiodized quadratic functional
$Q_\varepsilon^{\mathbb{R}}(t, \gamma)$. -/
public lemma pathQuadReal_eq_scaled_upper {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (γ : C(ℝ≥0, ℝ)) :
    pathQuadReal ρ ε t γ =
      ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2), ∫ τ in Ioc (0 : ℝ) (t / ε ^ 2 - s),
        mollCov ρ (τ, fun _ ↦ Real.sqrt 2 *
          (scalePath (ε ^ 2).toNNReal γ (s + τ).toNNReal -
            scalePath (ε ^ 2).toNNReal γ s.toNNReal)) := by
  let S : ℝ := t / ε ^ 2
  have hS : 0 ≤ S := div_nonneg ht (sq_nonneg ε)
  let γs : C(ℝ≥0, ℝ) := scalePath (ε ^ 2).toNNReal γ
  have hγs_val : ∀ r : ℝ, 0 ≤ r → γs r.toNNReal = ε⁻¹ * γ (ε ^ 2 * r).toNNReal := fun r hr ↦ by
    dsimp only [γs]
    rw [scalePath_apply, Real.coe_toNNReal _ (sq_nonneg ε), Real.sqrt_sq hε.le,
      ← Real.toNNReal_mul (sq_nonneg ε)]
  rw [pathQuadReal_apply, setIntegral_Ioc_zero_comp_mul_left (sq_pos_of_pos hε) ht]
  have hinner : ∀ s ∈ Ioc (0 : ℝ) S,
      (∫ v in Ioc (0 : ℝ) t, parabolicRescale 1 (mollCov ρ) ε
        (ε ^ 2 * s - v, fun _ ↦ Real.sqrt 2 * (γ (ε ^ 2 * s).toNNReal - γ v.toNNReal))) =
      ε⁻¹ * ∫ r in Ioc (0 : ℝ) S,
        mollCov ρ (s - r, fun _ ↦ Real.sqrt 2 * (γs s.toNNReal - γs r.toNNReal)) := fun s hs ↦ by
    rw [setIntegral_Ioc_zero_comp_mul_left (sq_pos_of_pos hε) ht]
    have hpt : ∀ r ∈ Ioc (0 : ℝ) S,
        parabolicRescale 1 (mollCov ρ) ε
          (ε ^ 2 * s - ε ^ 2 * r,
            fun _ ↦ Real.sqrt 2 * (γ (ε ^ 2 * s).toNNReal - γ (ε ^ 2 * r).toNNReal)) =
        (ε ^ 3)⁻¹ *
          mollCov ρ (s - r, fun _ ↦ Real.sqrt 2 * (γs s.toNNReal - γs r.toNNReal)) := fun r hr ↦ by
      rw [parabolicRescale_of_pos _ hε]
      congr 2
      refine Prod.ext (by rw [← mul_sub, mul_div_cancel_left₀ _ (sq_pos_of_pos hε).ne']) ?_
      ext _
      simp only [Pi.smul_apply, smul_eq_mul, hγs_val s hs.1.le, hγs_val r hr.1.le]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul, ← mul_assoc]
    congr 1; field_simp [hε.ne']
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_const_mul]
  let F : ℝ × ℝ → ℝ := fun p ↦
    mollCov ρ (p.1 - p.2, fun _ ↦ Real.sqrt 2 * (γs p.1.toNNReal - γs p.2.toNNReal))
  have hFc : Continuous F := (mollCov_continuous hρ).comp
    ((continuous_fst.sub continuous_snd).prodMk (continuous_pi fun _ ↦ continuous_const.mul
      ((γs.continuous.comp (continuous_real_toNNReal.comp continuous_fst)).sub
        (γs.continuous.comp (continuous_real_toNNReal.comp continuous_snd)))))
  have hFsym : ∀ u v, F (u, v) = F (v, u) := fun u v ↦ by
    dsimp only [F]
    have h1 : u - v = -(v - u) := by ring
    have h2 : (fun _ : Fin 1 ↦ Real.sqrt 2 * (γs u.toNNReal - γs v.toNNReal)) =
        -(fun _ : Fin 1 ↦ Real.sqrt 2 * (γs v.toNNReal - γs u.toNNReal)) := by
      ext _; simp; ring
    rw [h1, h2, mollCov_neg hρ]
  have hfold := integral_Ioc_sq_eq_two_mul_upper (S := S) hFc hFsym
  have hshift : ∀ s ∈ Ioc (0 : ℝ) S, (∫ r in Ioc s S, F (s, r)) =
      ∫ τ in Ioc (0 : ℝ) (S - s),
        mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal)) := fun s hs ↦ by
    rw [← intervalIntegral.integral_of_le hs.2,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    have hch := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := S - s)
      (fun r ↦ F (s, r)) s
    rw [add_zero, add_sub_cancel] at hch
    rw [← hch]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [hFsym s (s + τ)]
    dsimp only [F]; congr 2; ring
  have hfactor : (1 / 2 : ℝ) *
        (ε ^ 2 * (ε⁻¹ * (2 * ∫ s in Ioc (0 : ℝ) S, ∫ r in Ioc s S, F (s, r)))) =
      ε * ∫ s in Ioc (0 : ℝ) S, ∫ r in Ioc s S, F (s, r) := by
    field_simp [hε.ne']
  rw [hfold, hfactor]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc hshift

/-- Deterministic boundary remainder between $Q_\varepsilon^{\mathbb{R}}(t, \gamma)$ and the
scaled stationary integral
$\varepsilon \int_0^{t/\varepsilon^2} Z_s(\tilde{\gamma})\,\mathrm{d}s$. -/
public lemma abs_pathQuadReal_sub_scaled_kpzZ_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (γ : C(ℝ≥0, ℝ)) :
    |pathQuadReal ρ ε t γ -
        ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2), kpzZ ρ s (scalePath (ε ^ 2).toNNReal γ)| ≤
      ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) := by
  let S : ℝ := t / ε ^ 2
  have hS : 0 ≤ S := div_nonneg ht (sq_nonneg ε)
  let γs : C(ℝ≥0, ℝ) := scalePath (ε ^ 2).toNNReal γ
  rw [pathQuadReal_eq_scaled_upper hρ hε ht γ, ← mul_sub]
  have hcont_in : Continuous fun s : ℝ ↦ ∫ τ in Ioc (0 : ℝ) (S - s),
      mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal)) := by
    have hKc := mollCov_continuous hρ
    let g : ℝ × ℝ → ℝ := fun p ↦
      mollCov ρ (p.2, fun _ ↦ Real.sqrt 2 * (γs (p.1 + p.2).toNNReal - γs p.1.toNNReal))
    have hgc : Continuous g := hKc.comp (continuous_snd.prodMk (continuous_pi fun _ ↦
      continuous_const.mul ((γs.continuous.comp (continuous_real_toNNReal.comp
        (continuous_fst.add continuous_snd))).sub
        (γs.continuous.comp (continuous_real_toNNReal.comp continuous_fst)))))
    have heq : (fun s : ℝ ↦ ∫ τ in Ioc (0 : ℝ) (S - s), g (s, τ)) =
        fun s ↦ ∫ τ in (0 : ℝ)..(S - s), if s ≤ S then g (s, τ) else 0 := funext fun s ↦ by
      by_cases hs : s ≤ S
      · simp [hs, intervalIntegral.integral_of_le (sub_nonneg.mpr hs)]
      · simp [hs, Ioc_eq_empty (by linarith : ¬ (0 < S - s))]
    have hcont_raw : Continuous fun s : ℝ ↦ ∫ τ in (0 : ℝ)..(S - s), g (s, τ) := by
      rw [continuous_iff_continuousAt]
      intro s₀
      have hbd_c : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..(S - s), g (s, τ))
          (Icc (s₀ - 1) (s₀ + 1)) := by
        let M : ℝ := |S - s₀| + 2
        have hcomp : IsCompact (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (-M) M) :=
          isCompact_Icc.prod isCompact_Icc
        have huc := hcomp.uniformContinuousOn_of_continuous hgc.continuousOn
        rw [Metric.continuousOn_iff]
        intro s hs δ hδ
        have hδ' : 0 < δ / (2 * (M + 1) + 2 * (M_K + 1)) := by positivity
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨r, hr_pos, hr⟩ := huc (δ / (2 * (M + 1) + 2 * (M_K + 1))) hδ'
        refine ⟨min (min r 1) (δ / (2 * (M_K + 1))), by positivity, fun s' hs' hdist ↦ ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hss' : |s' - s| < r := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have hss'2 : |s' - s| < δ / (2 * (M_K + 1)) := hdist.trans_le (min_le_right _ _)
        have hdiff : (∫ τ in (0 : ℝ)..(S - s'), g (s', τ)) -
            (∫ τ in (0 : ℝ)..(S - s), g (s, τ)) =
            (∫ τ in (0 : ℝ)..(S - s), (g (s', τ) - g (s, τ))) +
            (∫ τ in (S - s)..(S - s'), g (s', τ)) := by
          have hi1 : IntervalIntegrable (fun τ ↦ g (s', τ)) volume 0 (S - s) :=
            (hgc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun τ ↦ g (s, τ)) volume 0 (S - s) :=
            (hgc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hi3 : IntervalIntegrable (fun τ ↦ g (s', τ)) volume (S - s) (S - s') :=
            (hgc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [intervalIntegral.integral_sub hi1 hi2,
            ← intervalIntegral.integral_add_adjacent_intervals hi1 hi3]
          ring
        rw [hdiff]
        refine (abs_add_le _ _).trans_lt ?_
        have ht1 : |∫ τ in (0 : ℝ)..(S - s), (g (s', τ) - g (s, τ))| ≤
            (δ / (2 * (M + 1) + 2 * (M_K + 1))) * |S - s| := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_).trans_eq
            (by rw [sub_zero])
          have hτM : τ ∈ Icc (-M) M := by
            have hs_bd : |S - s| ≤ M := by
              have : |s - s₀| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
              have htri := abs_sub_le S s₀ s
              have hM_def : M = |S - s₀| + 2 := rfl
              linarith [abs_sub_comm s s₀]
            rcases le_total 0 (S - s) with hle | hle
            · rw [uIoc_of_le hle] at hτ
              exact ⟨by linarith [hτ.1, abs_le.mp hs_bd], by linarith [hτ.2, abs_le.mp hs_bd]⟩
            · rw [uIoc_of_ge hle] at hτ
              exact ⟨by linarith [hτ.1, abs_le.mp hs_bd], by linarith [hτ.2, abs_le.mp hs_bd]⟩
          have hdp : dist (s', τ) (s, τ) < r := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hss'
          have hres := hr (s', τ) ⟨hs', hτM⟩ (s, τ) ⟨hs, hτM⟩ hdp
          rw [Real.dist_eq, ← Real.norm_eq_abs] at hres
          exact hres.le
        have ht2 : |∫ τ in (S - s)..(S - s'), g (s', τ)| ≤ M_K * |s' - s| := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
            (Real.norm_eq_abs _).trans_le (hbd _)).trans_eq ?_
          have : S - s' - (S - s) = -(s' - s) := by ring
          rw [this, abs_neg]
        have hs_bd : |S - s| ≤ M := by
          have : |s - s₀| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have htri := abs_sub_le S s₀ s
          have hM_def : M = |S - s₀| + 2 := rfl
          linarith [abs_sub_comm s s₀]
        have hp1 : (δ / (2 * (M + 1) + 2 * (M_K + 1))) * |S - s| < δ / 2 := by
          calc (δ / (2 * (M + 1) + 2 * (M_K + 1))) * |S - s|
              ≤ (δ / (2 * (M + 1) + 2 * (M_K + 1))) * M :=
                mul_le_mul_of_nonneg_left hs_bd (by positivity)
            _ < (δ / (2 * (M + 1) + 2 * (M_K + 1))) * (M + 1 + (M_K + 1)) :=
                mul_lt_mul_of_pos_left (by linarith) (by positivity)
            _ = δ / 2 := by
                have hden : 2 * (M + 1) + 2 * (M_K + 1) = 2 * (M + 1 + (M_K + 1)) := by ring
                rw [hden, div_mul_eq_mul_div,
                  mul_div_mul_right _ _ (by positivity : M + 1 + (M_K + 1) ≠ 0)]
        have hp2 : M_K * |s' - s| < δ / 2 := by
          calc M_K * |s' - s| ≤ (M_K + 1) * |s' - s| :=
                mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (M_K + 1) * (δ / (2 * (M_K + 1))) :=
                mul_lt_mul_of_pos_left hss'2 (by positivity)
            _ = δ / 2 := by field_simp [(by positivity : M_K + 1 ≠ 0)]
        linarith
      exact hbd_c.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hEqOn : EqOn (fun s ↦ ∫ τ in Ioc (0 : ℝ) (S - s), g (s, τ))
        (fun s ↦ ∫ τ in (0 : ℝ)..(S - s), g (s, τ)) (Iic S) := fun s hs ↦
      (intervalIntegral.integral_of_le (sub_nonneg.mpr hs)).symm
    exact continuous_iff_continuousAt.mpr fun s₀ ↦ by
      by_cases hlt : s₀ < S
      · exact hcont_raw.continuousAt.congr (by
          filter_upwards [Iio_mem_nhds hlt] with s hs; exact (hEqOn hs.le).symm)
      · by_cases hgt : S < s₀
        · exact (continuousAt_const (y := (0 : ℝ))).congr (by
            filter_upwards [Ioi_mem_nhds hgt] with s hs
            have hlt_s : S < s := mem_Ioi.mp hs
            simp [Ioc_eq_empty (by linarith : ¬ (0 < S - s))])
        · have hs₀ : s₀ = S := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst hs₀
          rw [Metric.continuousAt_iff]
          intro δ hδ
          refine ⟨δ / (M_K + 1), by positivity, fun s hs ↦ ?_⟩
          rw [Real.dist_eq, sub_self, Ioc_eq_empty (lt_irrefl 0), setIntegral_empty, sub_zero]
          by_cases hle : s ≤ S
          · rw [← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans_lt ?_
            have hle_c : ∫ τ in Ioc (0 : ℝ) (S - s), ‖g (s, τ)‖ ≤ (S - s) * M_K := by
              calc ∫ τ in Ioc (0 : ℝ) (S - s), ‖g (s, τ)‖
                  ≤ ∫ _ in Ioc (0 : ℝ) (S - s), M_K := setIntegral_mono_on
                      (hgc.comp (continuous_const.prodMk continuous_id)).norm.integrableOn_Ioc
                      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                      fun _ _ ↦ (Real.norm_eq_abs _).trans_le (hbd _)
                _ = (S - s) * M_K := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hs
            calc ∫ τ in Ioc (0 : ℝ) (S - s), ‖g (s, τ)‖ ≤ (S - s) * M_K := hle_c
              _ ≤ (S - s) * (M_K + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle)
              _ < (δ / (M_K + 1)) * (M_K + 1) := mul_lt_mul_of_pos_right hs (by positivity)
              _ = δ := div_mul_cancel₀ δ (by positivity)
          · simp [Ioc_eq_empty (by linarith : ¬ (0 < S - s)), hδ]
  have hZ_int : IntegrableOn (fun s ↦ kpzZ ρ s γs) (Ioc (0 : ℝ) S) volume := by
    have hc : Continuous fun s : ℝ ↦ kpzZ ρ s γs := by
      have heq : (fun s : ℝ ↦ kpzZ ρ s γs) = fun s ↦ ∫ τ in Ioc (0 : ℝ) R₀,
          mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal)) :=
        funext fun s ↦ kpzZ_eq_Ioc hR₀ hsupp s γs
      rw [heq]
      exact continuous_of_dominated (bound := fun _ ↦ M_K)
        (fun s ↦ ((mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
          continuous_const.mul ((γs.continuous.comp (continuous_real_toNNReal.comp
            (continuous_const.add continuous_id))).sub continuous_const)))).aestronglyMeasurable)
        (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hbd _))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun τ ↦ (mollCov_continuous hρ).comp (continuous_const.prodMk
          (continuous_pi fun _ ↦ continuous_const.mul ((γs.continuous.comp
            (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).sub
            (γs.continuous.comp continuous_real_toNNReal)))))
    exact hc.integrableOn_Ioc
  rw [abs_mul, abs_of_pos hε, ← integral_sub hcont_in.integrableOn_Ioc hZ_int, mul_assoc ε]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  let tailSet : Set ℝ := Ioc (max 0 (S - R₀)) S
  have htail_le : ∀ s ∈ Ioc (0 : ℝ) S,
      ‖(∫ τ in Ioc (0 : ℝ) (S - s),
          mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal))) -
        kpzZ ρ s γs‖ ≤ tailSet.indicator (fun _ ↦ R₀ * M_K) s := fun s hs ↦ by
    rw [kpzZ_eq_Ioc hR₀ hsupp s γs, Real.norm_eq_abs]
    by_cases hbig : R₀ ≤ S - s
    · have hzero : (∫ τ in Ioc (0 : ℝ) (S - s),
          mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal))) =
          ∫ τ in Ioc (0 : ℝ) R₀,
          mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal)) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Ioc_subset_Ioc_right hbig) fun τ hτ ↦ hsupp τ _ ?_
        have hgt : R₀ < τ := not_le.mp fun hle ↦ hτ.2 ⟨hτ.1.1, hle⟩
        rw [abs_of_pos (lt_of_le_of_lt hR₀ hgt)]; exact hgt.le
      rw [hzero, sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hR₀ hM) s
    · push Not at hbig
      have hmem : s ∈ tailSet := ⟨max_lt hs.1 (by linarith), hs.2⟩
      rw [Set.indicator_of_mem hmem]
      have hunion : Ioc (0 : ℝ) R₀ = Ioc (0 : ℝ) (S - s) ∪ Ioc (S - s) R₀ :=
        (Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr hs.2) hbig.le).symm
      have hf_c : Continuous fun τ : ℝ ↦
          mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal)) :=
        (mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
          continuous_const.mul ((γs.continuous.comp (continuous_real_toNNReal.comp
            (continuous_const.add continuous_id))).sub continuous_const)))
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hf_c.integrableOn_Ioc hf_c.integrableOn_Ioc, sub_add_cancel_left, abs_neg,
        ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ τ in Ioc (S - s) R₀,
              ‖mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γs (s + τ).toNNReal - γs s.toNNReal))‖
          ≤ ∫ _ in Ioc (S - s) R₀, M_K := setIntegral_mono_on hf_c.norm.integrableOn_Ioc
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun _ _ ↦ (Real.norm_eq_abs _).trans_le (hbd _)
        _ = (R₀ - (S - s)) * M_K := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]
        _ ≤ R₀ * M_K := mul_le_mul_of_nonneg_right (by linarith [hs.2]) hM
  have hind_int : IntegrableOn (tailSet.indicator (fun _ ↦ R₀ * M_K)) (Ioc (0 : ℝ) S) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  refine (setIntegral_mono_on (hcont_in.integrableOn_Ioc.sub hZ_int).norm hind_int
    measurableSet_Ioc htail_le).trans_eq ?_
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hinter : tailSet ∩ Ioc (0 : ℝ) S = tailSet :=
    inter_eq_left.mpr (Ioc_subset_Ioc_left (le_max_left 0 _))
  rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]
  have hlen : S - max 0 (S - R₀) = min S R₀ := by
    rcases le_total S R₀ with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, min_eq_left h]
    · rw [max_eq_right (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]
  rw [hlen, ENNReal.toReal_ofReal (le_min hS hR₀)]

end ReflectionAndScaling

section CenteredZSubgaussian

private lemma setIntegral_Ioc_eq_sum_blocks {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : Continuous f) : ∀ N : ℕ,
    ∫ s in Ioc (0 : ℝ) ((N : ℝ) * h), f s =
      ∑ j : Fin N, ∫ s in Ioc ((j : ℝ) * h) (((j : ℝ) + 1) * h), f s
  | 0 => by simp
  | N + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← setIntegral_Ioc_eq_sum_blocks hh hf N]
      have hcast : (((N + 1 : ℕ) : ℝ) * h) = ((N : ℝ) + 1) * h := by push_cast; rfl
      rw [hcast]
      have hunion : Ioc (0 : ℝ) (((N : ℝ) + 1) * h) =
          Ioc (0 : ℝ) ((N : ℝ) * h) ∪ Ioc ((N : ℝ) * h) (((N : ℝ) + 1) * h) :=
        (Ioc_union_Ioc_eq_Ioc (by positivity) (by nlinarith)).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hf.integrableOn_Ioc hf.integrableOn_Ioc]

public lemma continuous_kpzZ_time {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    (γ : C(ℝ≥0, ℝ)) : Continuous fun s : ℝ ↦ kpzZ ρ s γ := by
  obtain ⟨R₀, M_K, hR₀, _, hsupp, hbd, _⟩ := exists_mollCov_support_bound hρ
  have heq : (fun s : ℝ ↦ kpzZ ρ s γ) = fun s ↦ ∫ τ in Ioc (0 : ℝ) R₀,
      mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γ (s + τ).toNNReal - γ s.toNNReal)) :=
    funext fun s ↦ kpzZ_eq_Ioc (by linarith) (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) s γ
  rw [heq]
  exact continuous_of_dominated (bound := fun _ ↦ M_K)
    (fun s ↦ ((mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
      continuous_const.mul ((γ.continuous.comp (continuous_real_toNNReal.comp
        (continuous_const.add continuous_id))).sub continuous_const)))).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hbd _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (.of_forall fun τ ↦ (mollCov_continuous hρ).comp (continuous_const.prodMk
      (continuous_pi fun _ ↦ continuous_const.mul ((γ.continuous.comp
        (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).sub
        (γ.continuous.comp continuous_real_toNNReal)))))

private lemma continuous_integral_kpzZ_sub_c0 {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (S : ℝ) :
    Continuous fun γ : C(ℝ≥0, ℝ) ↦ ∫ s in Ioc (0 : ℝ) S, (kpzZ ρ s γ - kpzC0 ρ) := by
  obtain ⟨R₀, M_K, hR₀, _, hsupp, hbd, _⟩ := exists_mollCov_support_bound hρ
  exact continuous_of_dominated (bound := fun _ ↦ R₀ * M_K + |kpzC0 ρ|)
    (fun γ ↦ ((continuous_kpzZ_time hρ γ).sub continuous_const).aestronglyMeasurable)
    (fun γ ↦ .of_forall fun s ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add
        (abs_kpzZ_le hρ (by linarith) (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd s γ) le_rfl))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (.of_forall fun s ↦ (kpzZ_continuous hρ s).sub continuous_const)

public lemma integral_kpzZ_shift_eq_c0 {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ om, kpzZ ρ s (gluedWienerPath om) ∂stdWienerInfinitePi = kpzC0 ρ := by
  simp_rw [kpzZ_shift hs]
  rw [integral_gluedWienerPath_shift s.toNNReal (kpzZ_continuous hρ 0).measurable, kpzC0_apply]

private lemma integral_integral_kpzZ_sub_c0_eq_zero {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (S : ℝ) :
    ∫ om, (∫ s in Ioc (0 : ℝ) S, (kpzZ ρ s (gluedWienerPath om) - kpzC0 ρ))
        ∂stdWienerInfinitePi = 0 := by
  obtain ⟨R₀, M_K, hR₀, _, hsupp, hbd, _⟩ := exists_mollCov_support_bound hρ
  let F : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun p ↦
    kpzZ ρ p.2 (gluedWienerPath p.1) - kpzC0 ρ
  have hF_c : Continuous fun p : C(ℝ≥0, ℝ) × ℝ ↦ kpzZ ρ p.2 p.1 - kpzC0 ρ := by
    refine Continuous.sub ?_ continuous_const
    have heq : (fun p : C(ℝ≥0, ℝ) × ℝ ↦ kpzZ ρ p.2 p.1) =
        fun p ↦ ∫ τ in Ioc (0 : ℝ) R₀,
          mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (p.1 (p.2 + τ).toNNReal - p.1 p.2.toNNReal)) :=
      funext fun p ↦ kpzZ_eq_Ioc (by linarith) (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) p.2 p.1
    rw [heq]
    exact continuous_of_dominated (bound := fun _ ↦ M_K)
      (fun p ↦ ((mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
        continuous_const.mul ((p.1.continuous.comp (continuous_real_toNNReal.comp
          (continuous_const.add continuous_id))).sub continuous_const)))).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hbd _))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun τ ↦ (mollCov_continuous hρ).comp (continuous_const.prodMk
        (continuous_pi fun _ ↦ continuous_const.mul
          ((continuous_eval.comp (continuous_fst.prodMk
            (continuous_real_toNNReal.comp (continuous_snd.add continuous_const)))).sub
            (continuous_eval.comp (continuous_fst.prodMk
              (continuous_real_toNNReal.comp continuous_snd)))))))
  have hF_m : Measurable F :=
    hF_c.measurable.comp (measurable_gluedWienerPath.prodMap measurable_id)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) S)
  have hF_int : Integrable F (stdWienerInfinitePi.prod ν) :=
    Integrable.of_bound hF_m.aestronglyMeasurable (R₀ * M_K + |kpzC0 ρ|) (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add
        (abs_kpzZ_le hρ (by linarith) (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd p.2 _) le_rfl))
  rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have hint_z : Integrable (fun om ↦ kpzZ ρ s (gluedWienerPath om)) stdWienerInfinitePi :=
    Integrable.of_bound
      ((kpzZ_continuous hρ s).measurable.comp measurable_gluedWienerPath).aestronglyMeasurable
      (R₀ * M_K) (.of_forall fun om ↦ (Real.norm_eq_abs _).trans_le
        (abs_kpzZ_le hρ (by linarith) (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd s _))
  dsimp only [F]
  rw [integral_sub hint_z (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_kpzZ_shift_eq_c0 hρ hs.1.le, sub_self]

/-- **Sub-Gaussian MGF bound for the centered $Z$-integral**: for all $S \ge 0$ and
$\lambda \in \mathbb{R}$,
$\mathbb{E}[\exp(\lambda \int_0^S (Z_s(B) - c_0)\,\mathrm{d}s)] \le
\exp(8 R_0^3 M_K^2 \lambda^2 S)$. -/
public theorem integral_exp_kpzZ_sub_c0_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {S : ℝ} (hS : 0 ≤ S) (lam : ℝ) :
    Integrable (fun om ↦
        Real.exp (lam * ∫ s in Ioc (0 : ℝ) S, (kpzZ ρ s (gluedWienerPath om) - kpzC0 ρ)))
      stdWienerInfinitePi ∧
    ∫ om, Real.exp (lam * ∫ s in Ioc (0 : ℝ) S, (kpzZ ρ s (gluedWienerPath om) - kpzC0 ρ))
        ∂stdWienerInfinitePi ≤ Real.exp (8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * S) := by
  have hc0_bd : |kpzC0 ρ| ≤ R₀ * M_K := by
    rw [kpzC0_apply, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_n : Integrable (fun om ↦ ‖kpzZ ρ 0 (gluedWienerPath om)‖) stdWienerInfinitePi :=
      Integrable.of_bound
        (((kpzZ_continuous hρ 0).measurable.comp
          measurable_gluedWienerPath).norm).aestronglyMeasurable
        (R₀ * M_K) (.of_forall fun om ↦ by
          rw [norm_norm, Real.norm_eq_abs]
          exact abs_kpzZ_le hρ (by linarith) hsupp hbd 0 _)
    refine (integral_mono hint_n (integrable_const (R₀ * M_K)) fun om ↦
      (Real.norm_eq_abs _).trans_le (abs_kpzZ_le hρ (by linarith) hsupp hbd 0 _)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hY_bd : ∀ (L : ℝ), 0 ≤ L → ∀ γ : C(ℝ≥0, ℝ),
      |∫ s in Ioc (0 : ℝ) L, (kpzZ ρ s γ - kpzC0 ρ)| ≤ L * (2 * R₀ * M_K) := fun L hL γ ↦ by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ s in Ioc (0 : ℝ) L, ‖kpzZ ρ s γ - kpzC0 ρ‖
        ≤ ∫ _ in Ioc (0 : ℝ) L, 2 * R₀ * M_K := setIntegral_mono_on
            ((continuous_kpzZ_time hρ γ).sub continuous_const).norm.integrableOn_Ioc
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ ↦ by
              rw [Real.norm_eq_abs]
              have h1 := abs_kpzZ_le hρ (by linarith) hsupp hbd s γ
              linarith [abs_sub (kpzZ ρ s γ) (kpzC0 ρ)]
      _ = L * (2 * R₀ * M_K) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hL]
  have hint_gen : ∀ (L : ℝ), 0 ≤ L → ∀ c : ℝ, Integrable (fun om ↦
      Real.exp (c * ∫ s in Ioc (0 : ℝ) L, (kpzZ ρ s (gluedWienerPath om) - kpzC0 ρ)))
      stdWienerInfinitePi := fun L hL c ↦
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        ((continuous_integral_kpzZ_sub_c0 hρ L).measurable.comp
          measurable_gluedWienerPath))).aestronglyMeasurable
      (Real.exp (|c| * (L * (2 * R₀ * M_K)))) (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hY_bd L hL _) (abs_nonneg _))))
  refine ⟨hint_gen S hS lam, ?_⟩
  by_cases hSR : S ≤ R₀
  · have hhoef := integral_exp_mul_le_of_bounded_zero_mean (P := stdWienerInfinitePi)
      (A := S * (2 * R₀ * M_K)) (by positivity)
      ((continuous_integral_kpzZ_sub_c0 hρ S).measurable.comp
        measurable_gluedWienerPath).aestronglyMeasurable
      (fun om ↦ hY_bd S hS (gluedWienerPath om))
      (integral_integral_kpzZ_sub_c0_eq_zero hρ S) lam
    refine hhoef.trans (Real.exp_le_exp.mpr ?_)
    have h1 : lam ^ 2 * (S * (2 * R₀ * M_K)) ^ 2 / 2 = 2 * R₀ ^ 2 * M_K ^ 2 * lam ^ 2 * S * S := by
      ring
    rw [h1]
    have h2 : 2 * R₀ ^ 2 * M_K ^ 2 * lam ^ 2 * S * S ≤ 2 * R₀ ^ 2 * M_K ^ 2 * lam ^ 2 * S * R₀ :=
      mul_le_mul_of_nonneg_left hSR (by positivity)
    have h3 : 2 * R₀ ^ 2 * M_K ^ 2 * lam ^ 2 * S * R₀ = 2 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * S := by
      ring
    nlinarith [sq_nonneg M_K, sq_nonneg lam, pow_nonneg (by linarith : (0 : ℝ) ≤ R₀) 3]
  · push Not at hSR
    let N : ℕ := Nat.floor (S / R₀)
    have hN_ge1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
      have h1 : (1 : ℝ) ≤ S / R₀ := (one_le_div (by linarith)).mpr hSR.le
      exact (Nat.floor_pos.mpr h1).ne')
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
    let h : ℝ := S / (N : ℝ)
    have hh_pos : 0 < h := div_pos (by linarith) hN_pos
    have hNh : (N : ℝ) * h = S := mul_div_cancel₀ S hN_pos.ne'
    have hR_le_h : R₀ ≤ h := by
      have hfl : (N : ℝ) ≤ S / R₀ := Nat.floor_le (by positivity)
      have hmul : (N : ℝ) * R₀ ≤ S := (le_div_iff₀ (by linarith)).mp hfl
      exact (le_div_iff₀ hN_pos).mpr (by linarith)
    have hh_le_2R : h ≤ 2 * R₀ := by
      have hlt : S / R₀ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : S ≤ ((N : ℝ) + 1) * R₀ := ((div_lt_iff₀ (by linarith)).mp hlt).le
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      exact (div_le_iff₀ hN_pos).mpr (by nlinarith)
    let G : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ lam * ∫ u in Ioc (0 : ℝ) h, (kpzZ ρ u γ - kpzC0 ρ)
    have hG_m : Measurable G :=
      measurable_const.mul (continuous_integral_kpzZ_sub_c0 hρ h).measurable
    have hG_trunc : ∀ γ : C(ℝ≥0, ℝ), G (truncPath (2 * h).toNNReal γ) = G γ := fun γ ↦ by
      dsimp only [G]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      congr 1
      rw [kpzZ_eq_Ioc (by linarith) hsupp u, kpzZ_eq_Ioc (by linarith) hsupp u]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      simp only [truncPath_apply]
      have h1 : (u + τ).toNNReal ≤ (2 * h).toNNReal :=
        Real.toNNReal_le_toNNReal (by linarith [hu.2, hτ.2, hR_le_h])
      have h2 : u.toNNReal ≤ (2 * h).toNNReal :=
        Real.toNNReal_le_toNNReal (by linarith [hu.2])
      rw [min_eq_left h1, min_eq_left h2]
    have hsum_eq : ∀ γ : C(ℝ≥0, ℝ),
        lam * ∫ s in Ioc (0 : ℝ) S, (kpzZ ρ s γ - kpzC0 ρ) =
        ∑ j : Fin N, G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal γ)) :=
      fun γ ↦ by
        have hcont_sub : Continuous fun s : ℝ ↦ kpzZ ρ s γ - kpzC0 ρ :=
          (continuous_kpzZ_time hρ γ).sub continuous_const
        rw [← hNh, setIntegral_Ioc_eq_sum_blocks hh_pos.le hcont_sub N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hG_trunc]
        dsimp only [G]; congr 1
        have hj_nn : 0 ≤ (j : ℝ) * h := by positivity
        rw [← intervalIntegral.integral_of_le (by nlinarith : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h),
          ← intervalIntegral.integral_of_le hh_pos.le]
        have hch := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h)
          (fun s ↦ kpzZ ρ s γ - kpzC0 ρ) ((j : ℝ) * h)
        have hadd : (j : ℝ) * h + h = ((j : ℝ) + 1) * h := by ring
        rw [add_zero, hadd] at hch
        rw [← hch]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hh_pos.le] at hu
        congr 1
        rw [kpzZ_shift (add_nonneg hj_nn hu.1), kpzZ_shift hu.1]
        congr 1; ext t
        simp only [shiftPath_apply]
        have hsum_nn : ((j : ℝ) * h + u).toNNReal = ((j : ℝ) * h).toNNReal + u.toNNReal :=
          Real.toNNReal_add hj_nn hu.1
        rw [hsum_nn, add_assoc]
        ring
    let M₀ : ℝ := (2 * lam) ^ 2 * (h * (2 * R₀ * M_K)) ^ 2 / 4
    have hG_int : Integrable (fun om ↦
        Real.exp (2 * G (truncPath (2 * h).toNNReal (gluedWienerPath om))))
        stdWienerInfinitePi := by
      simp_rw [hG_trunc]
      have heq : (fun om ↦ Real.exp (2 * G (gluedWienerPath om))) =
          fun om ↦ Real.exp ((2 * lam) *
            ∫ u in Ioc (0 : ℝ) h, (kpzZ ρ u (gluedWienerPath om) - kpzC0 ρ)) :=
        funext fun om ↦ by dsimp only [G]; rw [mul_assoc]
      rw [heq]; exact hint_gen h hh_pos.le (2 * lam)
    have hG_bd : ∫ om, Real.exp (2 * G (truncPath (2 * h).toNNReal (gluedWienerPath om)))
        ∂stdWienerInfinitePi ≤ Real.exp (2 * M₀) := by
      simp_rw [hG_trunc]
      have heq : (fun om ↦ Real.exp (2 * G (gluedWienerPath om))) =
          fun om ↦ Real.exp ((2 * lam) *
            ∫ u in Ioc (0 : ℝ) h, (kpzZ ρ u (gluedWienerPath om) - kpzC0 ρ)) :=
        funext fun om ↦ by dsimp only [G]; rw [mul_assoc]
      rw [heq]
      refine (integral_exp_mul_le_of_bounded_zero_mean (P := stdWienerInfinitePi)
        (A := h * (2 * R₀ * M_K)) (by positivity)
        ((continuous_integral_kpzZ_sub_c0 hρ h).measurable.comp
          measurable_gluedWienerPath).aestronglyMeasurable
        (fun om ↦ hY_bd h hh_pos.le (gluedWienerPath om))
        (integral_integral_kpzZ_sub_c0_eq_zero hρ h) (2 * lam)).trans_eq ?_
      congr 1; dsimp only [M₀]; ring
    have hblk := (integral_exp_sum_shift_blocks_le (N := N) hh_pos.le hG_m hG_int hG_bd).2
    simp_rw [hsum_eq]
    refine hblk.trans (Real.exp_le_exp.mpr ?_)
    have heqM : (N : ℝ) * M₀ = 4 * R₀ ^ 2 * M_K ^ 2 * lam ^ 2 * ((N : ℝ) * h) * h := by
      dsimp only [M₀]; ring
    rw [heqM, hNh]
    calc 4 * R₀ ^ 2 * M_K ^ 2 * lam ^ 2 * S * h
        ≤ 4 * R₀ ^ 2 * M_K ^ 2 * lam ^ 2 * S * (2 * R₀) :=
          mul_le_mul_of_nonneg_left hh_le_2R (by positivity)
      _ = 8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * S := by ring

/-- **Scaled sub-Gaussian MGF bound**: for every $\varepsilon > 0$, $t \ge 0$, and
$\lambda \in \mathbb{R}$,
$\mathbb{E}[\exp(\lambda \varepsilon \int_0^{t/\varepsilon^2} (Z_s(\tilde{B}) - c_0)\,\mathrm{d}s)]
\le \exp(8 R_0^3 M_K^2 \lambda^2 t)$. -/
public theorem integral_exp_scaled_kpzZ_sub_c0_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (lam : ℝ) :
    Integrable (fun om ↦ Real.exp (lam * (ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
        (kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)) - kpzC0 ρ))))
      stdWienerInfinitePi ∧
    ∫ om, Real.exp (lam * (ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
        (kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)) - kpzC0 ρ)))
        ∂stdWienerInfinitePi ≤ Real.exp (8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * t) := by
  let S : ℝ := t / ε ^ 2
  have hS : 0 ≤ S := div_nonneg ht (sq_nonneg ε)
  let F : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
    Real.exp ((lam * ε) * ∫ s in Ioc (0 : ℝ) S, (kpzZ ρ s γ - kpzC0 ρ))
  have hF_m : Measurable F := Real.continuous_exp.measurable.comp
    (measurable_const.mul (continuous_integral_kpzZ_sub_c0 hρ S).measurable)
  have hc_ne : (ε ^ 2).toNNReal ≠ 0 := by
    intro h0; have := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal _ (sq_nonneg ε), NNReal.coe_zero] at this
    exact (sq_pos_of_pos hε).ne' this
  obtain ⟨hint, hbd_int⟩ := integral_exp_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hS (lam * ε)
  have heq_f : (fun om ↦ Real.exp (lam * (ε * ∫ s in Ioc (0 : ℝ) S,
        (kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)) - kpzC0 ρ)))) =
      fun om ↦ F (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)) := funext fun om ↦ by
    dsimp only [F]; rw [mul_assoc]
  rw [heq_f]
  have hint_sc : Integrable (fun om ↦ F (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)))
      stdWienerInfinitePi := by
    have hmap : Integrable F (stdWienerInfinitePi.map gluedWienerPath) :=
      (integrable_map_measure hF_m.aestronglyMeasurable
        measurable_gluedWienerPath.aemeasurable).mpr hint
    rw [← map_scalePath_gluedWienerPath hc_ne] at hmap
    exact (integrable_map_measure hF_m.aestronglyMeasurable
      ((measurable_scalePath _).comp measurable_gluedWienerPath).aemeasurable).mp hmap
  refine ⟨hint_sc, ?_⟩
  rw [integral_gluedWienerPath_scale hc_ne hF_m]
  refine hbd_int.trans_eq ?_
  congr 1; dsimp only [S]; field_simp [hε.ne']

end CenteredZSubgaussian


end ProbabilityTheory.KpzColeHopf
