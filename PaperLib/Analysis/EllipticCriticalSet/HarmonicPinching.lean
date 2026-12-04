module

public import PaperLib.Analysis.EllipticCriticalSet.SphericalExpansion
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Harmonic Solid-Ball Frequency Pinching

This module establishes exact solid-ball doubling monotonicity and radial homogeneity pinching
bounds for harmonic functions on balls in $\mathbb{R}^d$ ($d \ge 2$).

## Main declarations

- `harmonicSolidOsc`: normalized solid-ball $L^2$ oscillation $\mathcal{H}_h(r)$.
- `harmonic_solidBall_doubling_mono`: exact log-convexity
  $\mathcal{H}_h(2r)^2 \le \mathcal{H}_h(r) \mathcal{H}_h(4r)$.
- `four_mul_harmonicSolidOsc_le`: lower doubling bound $4 \, \mathcal{H}_h(r) \le
  \mathcal{H}_h(2r)$.
- `harmonic_homogeneity_error_le_pinching`: quantitative control of the radial homogeneity defect
  on $B_{2r}(0)$ by the solid-ball doubling-index drop $\theta_h(2r) - \theta_h(r)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace TauCeti
open scoped Gradient RealInnerProductSpace

section ElementaryInequalities

private lemma sq_le_exp_add_exp_neg_sub_two (t : ℝ) :
    t ^ 2 ≤ Real.exp t + Real.exp (-t) - 2 := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ Real.exp s + Real.exp (-s) - 2 := by
    intro s hs
    let f : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (-x) - 2 - x ^ 2
    let g : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
    have hderiv_g : ∀ x, HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
      have h1 := Real.hasDerivAt_exp x
      have h2 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
    have hderiv_f : ∀ x, HasDerivAt f (g x) x := fun x ↦ by
      have h1 := Real.hasDerivAt_exp x
      have h2 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have h3 := hasDerivAt_pow 2 x
      exact (((h1.add h2).sub_const 2).sub h3).congr_deriv (by dsimp only [g]; ring)
    have hg'_nonneg : ∀ x, 0 ≤ Real.exp x + Real.exp (-x) - 2 := fun x ↦ by
      have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; ring_nf
      have he3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hg_mono : Monotone g := monotone_of_deriv_nonneg
      (fun x ↦ (hderiv_g x).differentiableAt)
      (fun x ↦ by rw [(hderiv_g x).deriv]; exact hg'_nonneg x)
    have hg_nonneg : ∀ x, 0 ≤ x → 0 ≤ g x := fun x hx ↦ by
      have h0 : g 0 = 0 := by simp [g]
      exact h0 ▸ hg_mono hx
    have hf_mono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv_f x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv_f x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv_f x).deriv]
        rw [interior_Ici] at hx
        exact hg_nonneg x (le_of_lt hx))
    have h0 : f 0 = 0 := by simp [f]; norm_num
    have hfs : 0 ≤ f s := h0 ▸ hf_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
    dsimp only [f] at hfs
    linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have := hnonneg (-t) (neg_nonneg.mpr ht)
    simpa [neg_sq, add_comm] using this

private lemma sub_one_le_mul_log {u M : ℝ} (hu1 : 1 ≤ u) (huM : u ≤ M) :
    u - 1 ≤ M * Real.log u := by
  let g : ℝ → ℝ := fun t ↦ M * Real.log t - (t - 1)
  have hderiv : ∀ t ∈ Ioo 1 M, HasDerivAt g (M / t - 1) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := (Real.hasDerivAt_log ht0).const_mul M
    have h2 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    exact (h1.sub h2).congr_deriv (by rw [div_eq_mul_inv])
  have hcont : ContinuousOn g (Icc 1 M) := by
    refine ContinuousOn.sub (continuousOn_const.mul ?_) (continuousOn_id.sub continuousOn_const)
    exact Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  have hdiff : DifferentiableOn ℝ g (interior (Icc 1 M)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Icc 1 M) := monotoneOn_of_deriv_nonneg (convex_Icc 1 M) hcont hdiff
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
      rw [sub_nonneg, le_div_iff₀ ht_pos, one_mul]
      exact ht.2.le)
  have h1M : (1 : ℝ) ≤ M := hu1.trans huM
  have h0 : g 1 = 0 := by simp [g]
  have hgu : 0 ≤ g u := h0 ▸ hmono ⟨le_rfl, h1M⟩ ⟨hu1, huM⟩ hu1
  dsimp only [g] at hgu
  linarith

private lemma four_rpow_ge_one_add (x : ℝ) : 1 + Real.log 4 * x ≤ (4 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [Real.add_one_le_exp (Real.log 4 * x)]

end ElementaryInequalities


section SolidBallPinching

/-- Normalized solid-ball $L^2$ oscillation of $h$ around $0$ at radius $r$:
$\mathcal{H}_h(r) = \fint_{B_r(0)} (h(x) - h(0))^2 \, dx$. -/
def harmonicSolidOsc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, (h x - h 0) ^ 2

private lemma harmonicSolidOsc_eq_tsum {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : HarmonicOnNhd h (closedBall 0 R)) :
    ∃ w : ℕ → ℝ,
      (∀ k, 0 ≤ w k) ∧
      (∀ r, 0 < r → r < R →
        Summable (fun k : ℕ ↦ w k * r ^ (2 * (k + 1))) ∧
        harmonicSolidOsc h r = ∑' k : ℕ, w k * r ^ (2 * (k + 1))) ∧
      (∀ r, 0 < r → r < R → ∀ N : ℝ,
        Summable (fun k : ℕ ↦ ((k + 1 : ℝ) - N) ^ 2 * (w k * r ^ (2 * (k + 1)))) ∧
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r,
            (⟪x, ∇ h x⟫_ℝ - N * (h x - h 0)) ^ 2 =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) *
            ∑' k : ℕ, ((k + 1 : ℝ) - N) ^ 2 * (w k * r ^ (2 * (k + 1)))) := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  obtain ⟨a, ha0, hosc, hrad⟩ := harmonic_solidBall_parseval hd hR hh
  let vol1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol1 : 0 < vol1 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol : ∀ r : ℝ, 0 < r →
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) = vol1 * r ^ d := fun r hr ↦ by
    rw [Measure.real, Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin d)) hr.le,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hr.le d), mul_comm]
    rfl
  let w : ℕ → ℝ := fun k ↦ vol1⁻¹ * (a (k + 1) / (2 * (k + 1 : ℝ) + d))
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (inv_nonneg.mpr hvol1.le)
    (div_nonneg (ha0 _) (by positivity))
  refine ⟨w, hw0, ?_, ?_⟩
  · intro r hr hrR
    obtain ⟨hsum, heq⟩ := hosc r hr hrR
    have hterm : ∀ k : ℕ, (vol1 * r ^ d)⁻¹ *
        (a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d)) =
        w k * r ^ (2 * (k + 1)) := fun k ↦ by
      dsimp only [w]
      rw [pow_add]
      field_simp [hvol1.ne', hr.ne']
    refine ⟨(hsum.mul_left (vol1 * r ^ d)⁻¹).congr hterm, ?_⟩
    rw [harmonicSolidOsc, hvol r hr, heq, ← tsum_mul_left]
    exact tsum_congr hterm
  · intro r hr hrR N
    obtain ⟨hsum, heq⟩ := hrad r hr hrR N
    have hterm : ∀ k : ℕ,
        (vol1 * r ^ d) * (((k + 1 : ℝ) - N) ^ 2 * (w k * r ^ (2 * (k + 1)))) =
        ((k + 1 : ℝ) - N) ^ 2 *
          (a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d)) := fun k ↦ by
      dsimp only [w]
      rw [pow_add]
      field_simp [hvol1.ne', hr.ne']
    have hsum' : Summable
        (fun k : ℕ ↦ ((k + 1 : ℝ) - N) ^ 2 * (w k * r ^ (2 * (k + 1)))) := by
      refine (hsum.mul_left (vol1 * r ^ d)⁻¹).congr fun k ↦ ?_
      rw [← hterm k, inv_mul_cancel_left₀ (by positivity)]
    refine ⟨hsum', ?_⟩
    rw [hvol r hr, heq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ (hterm k).symm

/-- **Exact solid-ball doubling monotonicity** for harmonic functions:
$\mathcal{H}_h(2r)^2 \le \mathcal{H}_h(r) \mathcal{H}_h(4r)$ whenever $0 < r$ and $4r < R$. -/
theorem harmonic_solidBall_doubling_mono {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {R r : ℝ} (hr : 0 < r) (h4r : 4 * r < R)
    (hh : HarmonicOnNhd h (closedBall 0 R)) :
    harmonicSolidOsc h (2 * r) ^ 2 ≤ harmonicSolidOsc h r * harmonicSolidOsc h (4 * r) := by
  obtain ⟨w, hw0, hosc, -⟩ := harmonicSolidOsc_eq_tsum hd (by linarith) hh
  obtain ⟨hs1, he1⟩ := hosc r hr (by linarith)
  obtain ⟨hs2, he2⟩ := hosc (2 * r) (by linarith) (by linarith)
  obtain ⟨hs4, he4⟩ := hosc (4 * r) (by linarith) h4r
  rw [he1, he2, he4]
  have hpart : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, w k * (2 * r) ^ (2 * (k + 1))) ^ 2 ≤
        (∑ k ∈ Finset.range M, w k * r ^ (2 * (k + 1))) *
          (∑ k ∈ Finset.range M, w k * (4 * r) ^ (2 * (k + 1))) := by
    intro M
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
      (fun k ↦ Real.sqrt (w k * r ^ (2 * (k + 1))))
      (fun k ↦ Real.sqrt (w k * (4 * r) ^ (2 * (k + 1))))
    refine le_trans (le_of_eq ?_) (hcs.trans_eq ?_)
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.sqrt_mul (mul_nonneg (hw0 k) (pow_nonneg hr.le _))]
      have hsq : w k * r ^ (2 * (k + 1)) * (w k * (4 * r) ^ (2 * (k + 1))) =
          (w k * (2 * r) ^ (2 * (k + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow]
        have h4 : (4 : ℝ) ^ (2 * (k + 1)) = ((2 : ℝ) ^ (2 * (k + 1))) ^ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          congr 1; ring
        rw [h4]; ring
      rw [hsq, Real.sqrt_sq (mul_nonneg (hw0 k) (pow_nonneg (by linarith) _))]
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦
          Real.sq_sqrt (mul_nonneg (hw0 k) (pow_nonneg hr.le _))
      · refine Finset.sum_congr rfl fun k _ ↦
          Real.sq_sqrt (mul_nonneg (hw0 k) (pow_nonneg (by linarith) _))
  exact le_of_tendsto_of_tendsto (hs2.hasSum.tendsto_sum_nat.pow 2)
    (hs1.hasSum.tendsto_sum_nat.mul hs4.hasSum.tendsto_sum_nat)
    (Eventually.of_forall hpart)

/-- Lower bound on the solid-ball doubling ratio of a harmonic function:
$4 \, \mathcal{H}_h(r) \le \mathcal{H}_h(2r)$ (corresponding to frequency $\ge 1$). -/
theorem four_mul_harmonicSolidOsc_le {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {R r : ℝ} (hr : 0 < r) (h2r : 2 * r < R)
    (hh : HarmonicOnNhd h (closedBall 0 R)) :
    4 * harmonicSolidOsc h r ≤ harmonicSolidOsc h (2 * r) := by
  obtain ⟨w, hw0, hosc, -⟩ := harmonicSolidOsc_eq_tsum hd (by linarith) hh
  obtain ⟨hs1, he1⟩ := hosc r hr (by linarith)
  obtain ⟨hs2, he2⟩ := hosc (2 * r) (by linarith) h2r
  rw [he1, he2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (hs1.mul_left 4) hs2
  rw [mul_pow, ← mul_assoc, mul_comm 4 (w k), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1)) := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (k + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  nlinarith [pow_nonneg hr.le (2 * (k + 1))]

/-- **Harmonic solid-ball pinching controls radial homogeneity error**: if $h$ is harmonic on
$\overline{B_R(0)}$ ($4r < R$), $\mathcal{H}_h(2r) > 0$, and
$\mathcal{H}_h(4r) / \mathcal{H}_h(2r) \le 4^{\Theta_0}$ ($\Theta_0 \ge 1$), then there exists
$N \in [1, \Theta_0]$ such that
$$\int_{B_{2r}(0)} \big(\langle x, \nabla h(x)\rangle - N(h(x) - h(0))\big)^2 \, dx \le
  \frac{4^{\Theta_0}}{2 \log 2} \left(\int_{B_{2r}(0)} (h(x) - h(0))^2 \, dx\right)
  \left(\frac{\log(\mathcal{H}_h(4r)/\mathcal{H}_h(2r))}{2 \log 2} -
    \frac{\log(\mathcal{H}_h(2r)/\mathcal{H}_h(r))}{2 \log 2}\right).$$ -/
theorem harmonic_homogeneity_error_le_pinching {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {R r Θ₀ : ℝ}
    (hr : 0 < r) (h4r : 4 * r < R)
    (hh : HarmonicOnNhd h (closedBall 0 R))
    (hH2_pos : 0 < harmonicSolidOsc h (2 * r))
    (hH4_le : harmonicSolidOsc h (4 * r) / harmonicSolidOsc h (2 * r) ≤ (4 : ℝ) ^ Θ₀) :
    ∃ N : ℝ, 1 ≤ N ∧ N ≤ Θ₀ ∧
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r),
          (⟪x, ∇ h x⟫_ℝ - N * (h x - h 0)) ^ 2 ≤
        ((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) *
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), (h x - h 0) ^ 2) *
          (Real.log (harmonicSolidOsc h (4 * r) / harmonicSolidOsc h (2 * r)) / (2 * Real.log 2) -
            Real.log (harmonicSolidOsc h (2 * r) / harmonicSolidOsc h r) / (2 * Real.log 2)) := by
  obtain ⟨w, hw0, hosc, hrad⟩ := harmonicSolidOsc_eq_tsum hd (by linarith) hh
  obtain ⟨hs1, he1⟩ := hosc r hr (by linarith)
  obtain ⟨hs2, he2⟩ := hosc (2 * r) (by linarith) (by linarith)
  obtain ⟨hs4, he4⟩ := hosc (4 * r) (by linarith) h4r
  let H1 := harmonicSolidOsc h r
  let H2 := harmonicSolidOsc h (2 * r)
  let H4 := harmonicSolidOsc h (4 * r)
  have hH1_pos : 0 < H1 := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ H1 := by
      dsimp only [H1, harmonicSolidOsc]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have h0 : H1 = 0 := le_antisymm hle hnonneg
    have hmono := harmonic_solidBall_doubling_mono hd hr h4r hh
    have hH2_sq : H2 ^ 2 ≤ 0 := by simpa [H1, H2, H4, h0] using hmono
    nlinarith [sq_pos_of_pos hH2_pos]
  have hH4_pos : 0 < H4 := by
    have := four_mul_harmonicSolidOsc_le hd (by linarith : 0 < 2 * r) (by linarith) hh
    rw [show 2 * (2 * r) = 4 * r by ring] at this
    linarith
  let p : ℕ → ℝ := fun k ↦ w k * (2 * r) ^ (2 * (k + 1)) / H2
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦
    div_nonneg (mul_nonneg (hw0 k) (by positivity)) hH2_pos.le
  have hp_sum : Summable p := hs2.div_const H2
  have hp_tsum : ∑' k, p k = 1 := by
    rw [tsum_div_const, ← he2, div_self hH2_pos.ne']
  have h4p_eq : ∀ k : ℕ,
      (4 : ℝ) ^ (k + 1) * p k = w k * (4 * r) ^ (2 * (k + 1)) / H2 := fun k ↦ by
    dsimp only [p]
    have h4 : (4 * r) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) * (2 * r) ^ (2 * (k + 1)) := by
      have h2 : (4 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k + 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      rw [mul_pow, mul_pow, h2]; ring
    rw [h4]; ring
  have h4p_sum : Summable (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1) * p k) :=
    (hs4.div_const H2).congr fun k ↦ (h4p_eq k).symm
  have h4p_tsum : ∑' k : ℕ, (4 : ℝ) ^ (k + 1) * p k = H4 / H2 := by
    rw [tsum_congr h4p_eq, tsum_div_const, ← he4]
  have h4inv_eq : ∀ k : ℕ, (4 : ℝ) ^ (-(k + 1 : ℝ)) * p k =
      w k * r ^ (2 * (k + 1)) / H2 := fun k ↦ by
    dsimp only [p]
    have hpow : (2 * r) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1)) := by
      rw [mul_pow, pow_mul]; norm_num
    rw [hpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)).ne']
  have h4inv_sum : Summable (fun k : ℕ ↦ (4 : ℝ) ^ (-(k + 1 : ℝ)) * p k) :=
    (hs1.div_const H2).congr fun k ↦ (h4inv_eq k).symm
  have h4inv_tsum : ∑' k : ℕ, (4 : ℝ) ^ (-(k + 1 : ℝ)) * p k = H1 / H2 := by
    rw [tsum_congr h4inv_eq, tsum_div_const, ← he1]
  have hk_le_4 : ∀ k : ℕ, (k + 1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ m ih =>
      push_cast at ih ⊢
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (m + 1)]
  have hkp_sum : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * p k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hp_nonneg k))
      (fun k ↦ mul_le_mul_of_nonneg_right (hk_le_4 k) (hp_nonneg k)) h4p_sum
  let N : ℝ := ∑' k : ℕ, (k + 1 : ℝ) * p k
  have hN_ge : 1 ≤ N := by
    rw [← hp_tsum]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hp_sum hkp_sum
    have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    nlinarith [hp_nonneg k]
  let A : ℝ := (H4 / H2) * (4 : ℝ) ^ (-N)
  let B : ℝ := (H1 / H2) * (4 : ℝ) ^ N
  have hA_eq : ∑' k : ℕ, (4 : ℝ) ^ ((k + 1 : ℝ) - N) * p k = A := by
    have hterm : ∀ k : ℕ, (4 : ℝ) ^ ((k + 1 : ℝ) - N) * p k =
        (4 : ℝ) ^ (-N) * ((4 : ℝ) ^ (k + 1) * p k) := fun k ↦ by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
    rw [tsum_congr hterm, tsum_mul_left, h4p_tsum]; dsimp only [A]; ring
  have hB_eq : ∑' k : ℕ, (4 : ℝ) ^ (-((k + 1 : ℝ) - N)) * p k = B := by
    have hterm : ∀ k : ℕ, (4 : ℝ) ^ (-((k + 1 : ℝ) - N)) * p k =
        (4 : ℝ) ^ N * ((4 : ℝ) ^ (-(k + 1 : ℝ)) * p k) := fun k ↦ by
      rw [show -((k + 1 : ℝ) - N) = N + -(k + 1 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; ring
    rw [tsum_congr hterm, tsum_mul_left, h4inv_tsum]; dsimp only [B]; ring
  have hA_sum : Summable (fun k : ℕ ↦ (4 : ℝ) ^ ((k + 1 : ℝ) - N) * p k) :=
    (h4p_sum.mul_left ((4 : ℝ) ^ (-N))).congr fun k ↦ by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
  have hB_sum : Summable (fun k : ℕ ↦ (4 : ℝ) ^ (-((k + 1 : ℝ) - N)) * p k) :=
    (h4inv_sum.mul_left ((4 : ℝ) ^ N)).congr fun k ↦ by
      rw [show -((k + 1 : ℝ) - N) = N + -(k + 1 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; ring
  have hlin_sum : Summable (fun k : ℕ ↦ (1 + Real.log 4 * ((k + 1 : ℝ) - N)) * p k) := by
    have : (fun k : ℕ ↦ (1 + Real.log 4 * ((k + 1 : ℝ) - N)) * p k) =
        fun k ↦ (1 - Real.log 4 * N) * p k + Real.log 4 * ((k + 1 : ℝ) * p k) := by
      ext k; ring
    rw [this]
    exact (hp_sum.mul_left _).add (hkp_sum.mul_left _)
  have hA_ge_one : 1 ≤ A := by
    have hts : ∑' k : ℕ, (1 + Real.log 4 * ((k + 1 : ℝ) - N)) * p k = 1 := by
      have : (fun k : ℕ ↦ (1 + Real.log 4 * ((k + 1 : ℝ) - N)) * p k) =
          fun k ↦ (1 - Real.log 4 * N) * p k + Real.log 4 * ((k + 1 : ℝ) * p k) := by
        ext k; ring
      rw [this, Summable.tsum_add (hp_sum.mul_left _) (hkp_sum.mul_left _),
        tsum_mul_left, tsum_mul_left, hp_tsum]
      change (1 - Real.log 4 * N) * 1 + Real.log 4 * N = 1
      ring
    calc (1 : ℝ) = ∑' k : ℕ, (1 + Real.log 4 * ((k + 1 : ℝ) - N)) * p k := hts.symm
      _ ≤ ∑' k : ℕ, (4 : ℝ) ^ ((k + 1 : ℝ) - N) * p k := Summable.tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_right (four_rpow_ge_one_add _) (hp_nonneg k))
          hlin_sum hA_sum
      _ = A := hA_eq
  have hlin_neg_sum : Summable
      (fun k : ℕ ↦ (1 + Real.log 4 * (-((k + 1 : ℝ) - N))) * p k) := by
    have : (fun k : ℕ ↦ (1 + Real.log 4 * (-((k + 1 : ℝ) - N))) * p k) =
        fun k ↦ (1 + Real.log 4 * N) * p k + (-Real.log 4) * ((k + 1 : ℝ) * p k) := by
      ext k; ring
    rw [this]
    exact (hp_sum.mul_left _).add (hkp_sum.mul_left _)
  have hB_ge_one : 1 ≤ B := by
    have hts : ∑' k : ℕ, (1 + Real.log 4 * (-((k + 1 : ℝ) - N))) * p k = 1 := by
      have : (fun k : ℕ ↦ (1 + Real.log 4 * (-((k + 1 : ℝ) - N))) * p k) =
          fun k ↦ (1 + Real.log 4 * N) * p k + (-Real.log 4) * ((k + 1 : ℝ) * p k) := by
        ext k; ring
      rw [this, Summable.tsum_add (hp_sum.mul_left _) (hkp_sum.mul_left _),
        tsum_mul_left, tsum_mul_left, hp_tsum]
      change (1 + Real.log 4 * N) * 1 + (-Real.log 4) * N = 1
      ring
    calc (1 : ℝ) = ∑' k : ℕ, (1 + Real.log 4 * (-((k + 1 : ℝ) - N))) * p k := hts.symm
      _ ≤ ∑' k : ℕ, (4 : ℝ) ^ (-((k + 1 : ℝ) - N)) * p k := Summable.tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_right (four_rpow_ge_one_add _) (hp_nonneg k))
          hlin_neg_sum hB_sum
      _ = B := hB_eq
  have h4N_le : (4 : ℝ) ^ N ≤ H4 / H2 := by
    have hpos4N : 0 < (4 : ℝ) ^ N := Real.rpow_pos_of_pos (by norm_num) N
    have hmul := mul_le_mul_of_nonneg_right hA_ge_one hpos4N.le
    dsimp only [A] at hmul
    rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel,
      Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hN_le : N ≤ Θ₀ := by
    have h1 : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ Θ₀ := h4N_le.trans hH4_le
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 4)).mp h1
  have hA_le : A ≤ (4 : ℝ) ^ Θ₀ := by
    have h4neg : (4 : ℝ) ^ (-N) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    dsimp only [A]
    exact (mul_le_of_le_one_right (div_nonneg hH4_pos.le hH2_pos.le) h4neg).trans hH4_le
  have hB_le : B ≤ (4 : ℝ) ^ Θ₀ := by
    have hH1_le : H1 / H2 ≤ 1 := by
      have h4 := four_mul_harmonicSolidOsc_le hd hr (by linarith) hh
      rw [div_le_one hH2_pos]; linarith
    dsimp only [B]
    have h4N_le_Θ : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ Θ₀ := h4N_le.trans hH4_le
    exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos (by norm_num) N).le hH1_le).trans h4N_le_Θ
  have hvar_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) - N) ^ 2 * p k) := by
    obtain ⟨hsum_r, -⟩ := hrad (2 * r) (by linarith) (by linarith) N
    exact (hsum_r.div_const H2).congr fun k ↦ by dsimp only [p]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hvar_le : (Real.log 4) ^ 2 * ∑' k : ℕ, ((k + 1 : ℝ) - N) ^ 2 * p k ≤
      (A - 1) + (B - 1) := by
    rw [← tsum_mul_left]
    have hterm_le : ∀ k : ℕ,
        (Real.log 4) ^ 2 * (((k + 1 : ℝ) - N) ^ 2 * p k) ≤
          ((4 : ℝ) ^ ((k + 1 : ℝ) - N) * p k +
            (4 : ℝ) ^ (-((k + 1 : ℝ) - N)) * p k - 2 * p k) := by
      intro k
      have hsq := sq_le_exp_add_exp_neg_sub_two (Real.log 4 * ((k + 1 : ℝ) - N))
      have he1 : Real.exp (Real.log 4 * ((k + 1 : ℝ) - N)) = (4 : ℝ) ^ ((k + 1 : ℝ) - N) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      have he2 : Real.exp (-(Real.log 4 * ((k + 1 : ℝ) - N))) =
          (4 : ℝ) ^ (-((k + 1 : ℝ) - N)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_neg]
      rw [he1, he2, mul_pow] at hsq
      nlinarith [mul_le_mul_of_nonneg_right hsq (hp_nonneg k)]
    have htsum_rhs : ∑' k : ℕ, ((4 : ℝ) ^ ((k + 1 : ℝ) - N) * p k +
        (4 : ℝ) ^ (-((k + 1 : ℝ) - N)) * p k - 2 * p k) = (A - 1) + (B - 1) := by
      rw [Summable.tsum_sub (hA_sum.add hB_sum) (hp_sum.mul_left 2),
        Summable.tsum_add hA_sum hB_sum, tsum_mul_left, hA_eq, hB_eq, hp_tsum]
      ring
    rw [← htsum_rhs]
    exact Summable.tsum_le_tsum hterm_le (hvar_sum.mul_left _)
      ((hA_sum.add hB_sum).sub (hp_sum.mul_left 2))
  have hAB_log : (A - 1) + (B - 1) ≤ (4 : ℝ) ^ Θ₀ *
      (Real.log (H4 / H2) - Real.log (H2 / H1)) := by
    have h1 := sub_one_le_mul_log hA_ge_one hA_le
    have h2 := sub_one_le_mul_log hB_ge_one hB_le
    have hAB_eq : A * B = (H4 / H2) / (H2 / H1) := by
      dsimp only [A, B]
      have h4cancel : (4 : ℝ) ^ (-N) * (4 : ℝ) ^ N = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel, Real.rpow_zero]
      have : (H4 / H2 * (4 : ℝ) ^ (-N)) * (H1 / H2 * (4 : ℝ) ^ N) =
          (H4 / H2) * (H1 / H2) * ((4 : ℝ) ^ (-N) * (4 : ℝ) ^ N) := by ring
      rw [this, h4cancel, mul_one]
      field_simp [hH1_pos.ne', hH2_pos.ne']
    have hlogAB : Real.log A + Real.log B = Real.log (H4 / H2) - Real.log (H2 / H1) := by
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge_one
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
      rw [← Real.log_mul hA_pos.ne' hB_pos.ne', hAB_eq,
        Real.log_div (div_pos hH4_pos hH2_pos).ne' (div_pos hH2_pos hH1_pos).ne']
    rw [← hlogAB, mul_add]; linarith
  refine ⟨N, hN_ge, hN_le, ?_⟩
  obtain ⟨-, hrad_eq⟩ := hrad (2 * r) (by linarith) (by linarith) N
  rw [hrad_eq]
  have hvar_eq : ∑' k : ℕ, ((k + 1 : ℝ) - N) ^ 2 * (w k * (2 * r) ^ (2 * (k + 1))) =
      H2 * ∑' k : ℕ, ((k + 1 : ℝ) - N) ^ 2 * p k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [p]
    have hmul : H2 * (((k + 1 : ℝ) - N) ^ 2 * (w k * (2 * r) ^ (2 * (k + 1)) / H2)) =
        ((k + 1 : ℝ) - N) ^ 2 * (w k * (2 * r) ^ (2 * (k + 1))) * (H2 / H2) := by ring
    rw [hmul, div_self hH2_pos.ne', mul_one]
  rw [hvar_eq]
  have hvol_H2 : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r)) * H2 =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), (h x - h 0) ^ 2 := by
    dsimp only [H2, harmonicSolidOsc]
    have hvp : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r)) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ (by linarith)).ne' measure_ball_lt_top.ne
    rw [← mul_assoc, mul_inv_cancel₀ hvp.ne', one_mul]
  rw [← mul_assoc, hvol_H2]
  have hbound_var : ∑' k : ℕ, ((k + 1 : ℝ) - N) ^ 2 * p k ≤
      ((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) *
        (Real.log (H4 / H2) / (2 * Real.log 2) - Real.log (H2 / H1) / (2 * Real.log 2)) := by
    have hcomb := hvar_le.trans hAB_log
    rw [hlog4_eq] at hcomb
    have hpos_sq : 0 < (2 * Real.log 2) ^ 2 := by positivity
    rw [← sub_div, show ((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) *
        ((Real.log (H4 / H2) - Real.log (H2 / H1)) / (2 * Real.log 2)) =
        ((4 : ℝ) ^ Θ₀ * (Real.log (H4 / H2) - Real.log (H2 / H1))) /
          (2 * Real.log 2) ^ 2 by ring]
    exact (le_div_iff₀' hpos_sq).mpr hcomb
  have hint_nonneg : 0 ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), (h x - h 0) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), (h x - h 0) ^ 2) *
        ∑' k : ℕ, ((k + 1 : ℝ) - N) ^ 2 * p k
      ≤ (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), (h x - h 0) ^ 2) *
        (((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) *
          (Real.log (H4 / H2) / (2 * Real.log 2) - Real.log (H2 / H1) / (2 * Real.log 2))) :=
        mul_le_mul_of_nonneg_left hbound_var hint_nonneg
    _ = _ := by ring

end SolidBallPinching
