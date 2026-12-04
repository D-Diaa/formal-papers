module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.Basic
public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongRadialODE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kwong's Non-Oscillation and Uniqueness Theorem for the Radial Ground-State ODE

Proves Kwong's (1989) uniqueness theorem for positive radial decaying solutions of
$u'' + \frac{n}{r} u' - u + u^q = 0$ in the energy-subcritical regime
$\frac{n + 1}{q + 1} > \frac{n - 1}{2}$, via Pohozaev positivity, monotonicity of
$-r u' / u$, Wronskian non-oscillation of the shooting variation $v = \partial_\alpha u$,
and shooting neighborhood separation.
-/

public section
noncomputable section

namespace TauCeti

open Filter Metric Set Topology

section KwongShooting

private lemma tendsto_pow_mul_exp_neg_half (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-(1 / 2) * r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ r / 2) atTop atTop :=
    tendsto_id.atTop_div_const zero_lt_two
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1).const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun r ↦ ?_
  dsimp only [Function.comp_def]
  rw [div_pow, ← mul_assoc, mul_div_left_comm, div_self (pow_ne_zero k two_ne_zero), mul_one]
  congr 2; ring

private lemma hasDerivAt_lt_of_neg {f : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt f d a) (hdneg : d < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ Ioo a (a + δ), f x < f a) ∧ (∀ x ∈ Ioo (a - δ) a, f a < f x) := by
  have hev := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Iio_mem_nhds hdneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  refine ⟨δ, hδpos, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsl : slope f a x < 0 := hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]) hx.1.ne'
    rw [slope_def_field] at hsl
    have hdiff : 0 < x - a := sub_pos.mpr hx.1
    have := mul_neg_of_neg_of_pos hsl hdiff
    rw [div_mul_cancel₀ _ hdiff.ne'] at this; linarith
  · have hsl : slope f a x < 0 := hδ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]; linarith [hx.1]) hx.2.ne
    rw [slope_def_field] at hsl
    have hdiff : x - a < 0 := sub_neg.mpr hx.2
    have := mul_pos_of_neg_of_neg hsl hdiff
    rw [div_mul_cancel₀ _ hdiff.ne] at this; linarith

private lemma hasDerivAt_gt_of_pos {f : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt f d a) (hdpos : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ Ioo a (a + δ), f a < f x) ∧ (∀ x ∈ Ioo (a - δ) a, f x < f a) := by
  obtain ⟨δ, hδpos, hR, hL⟩ := hasDerivAt_lt_of_neg hd.neg (neg_neg_of_pos hdpos)
  refine ⟨δ, hδpos, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := hR x hx; dsimp only [Pi.neg_apply] at h; linarith
  · have h := hL x hx; dsimp only [Pi.neg_apply] at h; linarith

private lemma radialShot_strictAntiOn {n : ℕ} {q α₀ : ℝ} (hq : 1 < q)
    (hG : α₀ ∈ kwongGset n q) :
    StrictAntiOn (kwongRadialShot n q α₀) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (kwong_radialShot_continuousOn hq α₀) fun r hr ↦ ?_
  rw [interior_Ici, mem_Ioi] at hr
  rw [(kwong_radialShot_hasDerivAt hq α₀ hr).deriv]
  exact hG.2.2.1 r hr

/-- Positivity of the Pohozaev energy and strict monotonicity of $z(r) = -r u'(r) / u(r)$ on
$(0, \infty)$ for every ground-state shot $\alpha_0 \in G$. -/
private lemma z_strictMonoOn_of_Gset {n : ℕ} {q α₀ : ℝ} (hq : 1 < q)
    (hc₀ : 0 < ((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2)
    (hG : α₀ ∈ kwongGset n q) :
    StrictMonoOn
      (fun r : ℝ ↦ -r * kwongRadialShotDeriv n q α₀ r / kwongRadialShot n q α₀ r)
      (Ioi 0) := by
  obtain ⟨hα1, hu_pos, hu'_neg, hu_lim⟩ := hG
  let u := kwongRadialShot n q α₀
  let u' := kwongRadialShotDeriv n q α₀
  let c₀ : ℝ := ((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2
  have hu_anti : StrictAntiOn u (Ici 0) :=
    radialShot_strictAntiOn hq ⟨hα1, hu_pos, hu'_neg, hu_lim⟩
  let P : ℝ → ℝ := fun r ↦
    r ^ (n + 1) * ((u' r) ^ 2 / 2 + kwongRadialPot q (u r)) +
      (((n : ℝ) - 1) / 2) * ((r ^ n * u' r) * u r)
  have hP_cont : ContinuousOn P (Ici 0) := by
    have hpot_c : Continuous (kwongRadialPot q) :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _).sub
        ((continuous_pow 2).div_const 2)
    exact (((continuous_pow (n + 1)).continuousOn).mul
      ((((kwong_radialShotDeriv_continuousOn hq α₀).pow 2).div_const 2).add
        (hpot_c.comp_continuousOn (kwong_radialShot_continuousOn hq α₀)))).add
      (continuousOn_const.mul ((((continuous_pow n).continuousOn).mul
        (kwong_radialShotDeriv_continuousOn hq α₀)).mul
        (kwong_radialShot_continuousOn hq α₀)))
  have hP_zero : P 0 = 0 := by
    dsimp only [P, u']
    rw [zero_pow (Nat.succ_ne_zero n), zero_mul, kwong_radialShotDeriv_zero hq α₀]
    ring
  have hP_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt P (r ^ n * (u r) ^ 2 * (c₀ * (u r) ^ (q - 1) - 1)) r := fun r hr ↦ by
    have hu_d := kwong_radialShot_hasDerivAt (n := n) hq α₀ hr
    have hu'_d := kwong_radialShotDeriv_hasDerivAt (n := n) hq α₀ hr
    have hrn_d := kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α₀ hr
    have hE_d : HasDerivAt (fun s ↦ (u' s) ^ 2 / 2 + kwongRadialPot q (u s))
        (-(n : ℝ) * (u' r) ^ 2 / r) r := by
      have h1 : HasDerivAt (fun s ↦ (u' s) ^ 2 / 2)
          (u' r * (-kwongRadialNonlin q (u r) - (n : ℝ) * u' r / r)) r :=
        ((hu'_d.pow 2).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s ↦ kwongRadialPot q (u s))
          (kwongRadialNonlin q (u r) * u' r) r :=
        (kwong_radialPot_hasDerivAt hq (u r)).comp r hu_d
      exact (h1.add h2).congr_deriv (by ring)
    have hterm1 := (hasDerivAt_pow (n + 1) r).mul hE_d
    have hterm2 := (hrn_d.mul hu_d).const_mul (((n : ℝ) - 1) / 2)
    refine (hterm1.add hterm2).congr_deriv ?_
    have hur : 0 < u r := hu_pos r hr.le
    have hpot : kwongRadialPot q (u r) = (u r) ^ (q + 1) / (q + 1) - (u r) ^ 2 / 2 := by
      rw [kwong_radialPot_def]; rw [abs_of_pos hur]
    have hnf : kwongRadialNonlin q (u r) = (u r) ^ q - u r := kwong_radialNonlin_pos hur
    have hpow1 : (u r) ^ q * u r = (u r) ^ (q + 1) := by
      rw [← Real.rpow_add_one hur.ne']
    have hpow2 : (u r) ^ 2 * (u r) ^ (q - 1) = (u r) ^ (q + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_add hur]; congr 1; ring
    have hdiv : r ^ (n + 1) * (-(n : ℝ) * (u' r) ^ 2 / r) = -(n : ℝ) * r ^ n * (u' r) ^ 2 := by
      rw [pow_succ]; field_simp [hr.ne']
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [hdiv, hpot, hnf]
    dsimp only [c₀]
    linear_combination (((n : ℝ) - 1) / 2 * (-r ^ n)) * hpow1 -
      (r ^ n * (((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2)) * hpow2
  have hP_lim : Tendsto P atTop (𝓝 0) := by
    obtain ⟨C, hCpos, hC⟩ := kwong_Gset_exp_decay hq ⟨hα1, hu_pos, hu'_neg, hu_lim⟩
    let K : ℝ := C ^ 2 / 2 + α₀ ^ q * C / (q + 1) + α₀ * C / 2 +
      |((n : ℝ) - 1) / 2| * (α₀ * C)
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hbound : ∀ r : ℝ, 0 ≤ r →
        |P r| ≤ K * (r ^ (n + 1) * Real.exp (-(1 / 2) * r) +
          r ^ n * Real.exp (-(1 / 2) * r)) := by
      intro r hr
      have hur_pos : 0 < u r := hu_pos r hr
      have hur_leα : u r ≤ α₀ := by
        rw [← kwong_radialShot_zero (n := n) hq α₀]
        exact hu_anti.antitoneOn le_rfl hr hr
      have hdecay := hC r hr
      have hexp1 : Real.exp (-(1 / 2) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hu'_sq : |(u' r) ^ 2 / 2| ≤ (C ^ 2 / 2) * Real.exp (-(1 / 2) * r) := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : (u' r) ^ 2 ≤ (C * Real.exp (-(1 / 2) * r)) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u' r), hdecay.2]) hdecay.2
        have h2 : (C * Real.exp (-(1 / 2) * r)) ^ 2 ≤ C ^ 2 * Real.exp (-(1 / 2) * r) := by
          have : (Real.exp (-(1 / 2) * r)) ^ 2 ≤ Real.exp (-(1 / 2) * r) := by
            nlinarith [Real.exp_pos (-(1 / 2) * r)]
          nlinarith [sq_nonneg C]
        linarith
      have hpot_bd : |kwongRadialPot q (u r)| ≤
          (α₀ ^ q * C / (q + 1) + α₀ * C / 2) * Real.exp (-(1 / 2) * r) := by
        rw [kwong_radialPot_def]
        rw [abs_of_pos hur_pos]
        have h1 : (u r) ^ (q + 1) ≤ α₀ ^ q * (C * Real.exp (-(1 / 2) * r)) := by
          rw [Real.rpow_add_one hur_pos.ne']
          exact mul_le_mul (Real.rpow_le_rpow hur_pos.le hur_leα (by linarith))
            hdecay.1 hur_pos.le (by positivity)
        have h2 : (u r) ^ 2 ≤ α₀ * (C * Real.exp (-(1 / 2) * r)) := by
          rw [sq]; exact mul_le_mul hur_leα hdecay.1 hur_pos.le (by linarith)
        calc |(u r) ^ (q + 1) / (q + 1) - (u r) ^ 2 / 2|
            ≤ |(u r) ^ (q + 1) / (q + 1)| + |(u r) ^ 2 / 2| := abs_sub _ _
          _ = (u r) ^ (q + 1) / (q + 1) + (u r) ^ 2 / 2 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ α₀ ^ q * (C * Real.exp (-(1 / 2) * r)) / (q + 1) +
              α₀ * (C * Real.exp (-(1 / 2) * r)) / 2 := by gcongr
          _ = (α₀ ^ q * C / (q + 1) + α₀ * C / 2) * Real.exp (-(1 / 2) * r) := by ring
      have hterm1_bd : |r ^ (n + 1) * ((u' r) ^ 2 / 2 + kwongRadialPot q (u r))| ≤
          K * (r ^ (n + 1) * Real.exp (-(1 / 2) * r)) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr _)]
        have hsum : |(u' r) ^ 2 / 2 + kwongRadialPot q (u r)| ≤
            K * Real.exp (-(1 / 2) * r) := by
          calc |(u' r) ^ 2 / 2 + kwongRadialPot q (u r)|
              ≤ |(u' r) ^ 2 / 2| + |kwongRadialPot q (u r)| := abs_add_le _ _
            _ ≤ (C ^ 2 / 2) * Real.exp (-(1 / 2) * r) +
                (α₀ ^ q * C / (q + 1) + α₀ * C / 2) * Real.exp (-(1 / 2) * r) :=
                add_le_add hu'_sq hpot_bd
            _ ≤ K * Real.exp (-(1 / 2) * r) := by
              dsimp only [K]; nlinarith [Real.exp_pos (-(1 / 2) * r),
                show 0 ≤ |((n : ℝ) - 1) / 2| * (α₀ * C) by positivity]
        calc r ^ (n + 1) * |(u' r) ^ 2 / 2 + kwongRadialPot q (u r)|
            ≤ r ^ (n + 1) * (K * Real.exp (-(1 / 2) * r)) :=
              mul_le_mul_of_nonneg_left hsum (pow_nonneg hr _)
          _ = K * (r ^ (n + 1) * Real.exp (-(1 / 2) * r)) := by ring
      have hterm2_bd : |(((n : ℝ) - 1) / 2) * ((r ^ n * u' r) * u r)| ≤
          K * (r ^ n * Real.exp (-(1 / 2) * r)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr _), abs_of_pos hur_pos]
        have h1 : |u' r| * u r ≤ α₀ * C * Real.exp (-(1 / 2) * r) := by
          have := mul_le_mul hdecay.2 hur_leα hur_pos.le (by positivity)
          linarith
        have h2 : |((n : ℝ) - 1) / 2| * (α₀ * C) ≤ K := by
          dsimp only [K]
          linarith [show 0 ≤ C ^ 2 / 2 + α₀ ^ q * C / (q + 1) + α₀ * C / 2 by positivity]
        calc |((n : ℝ) - 1) / 2| * (r ^ n * |u' r| * u r)
            = r ^ n * (|((n : ℝ) - 1) / 2| * (|u' r| * u r)) := by ring
          _ ≤ r ^ n * (|((n : ℝ) - 1) / 2| * (α₀ * C * Real.exp (-(1 / 2) * r))) := by gcongr
          _ = (|((n : ℝ) - 1) / 2| * (α₀ * C)) * (r ^ n * Real.exp (-(1 / 2) * r)) := by ring
          _ ≤ K * (r ^ n * Real.exp (-(1 / 2) * r)) := by gcongr
      calc |P r| ≤ |r ^ (n + 1) * ((u' r) ^ 2 / 2 + kwongRadialPot q (u r))| +
              |(((n : ℝ) - 1) / 2) * ((r ^ n * u' r) * u r)| := abs_add_le _ _
        _ ≤ K * (r ^ (n + 1) * Real.exp (-(1 / 2) * r)) +
              K * (r ^ n * Real.exp (-(1 / 2) * r)) := add_le_add hterm1_bd hterm2_bd
        _ = K * (r ^ (n + 1) * Real.exp (-(1 / 2) * r) + r ^ n * Real.exp (-(1 / 2) * r)) := by
            ring
    have htop0 : Tendsto (fun r : ℝ ↦
        K * (r ^ (n + 1) * Real.exp (-(1 / 2) * r) + r ^ n * Real.exp (-(1 / 2) * r)))
        atTop (𝓝 0) := by
      have := ((tendsto_pow_mul_exp_neg_half (n + 1)).add
        (tendsto_pow_mul_exp_neg_half n)).const_mul K
      simpa only [add_zero, mul_zero] using this
    exact squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun r hr ↦ by
      simpa only [Real.norm_eq_abs] using hbound r hr⟩) htop0
  have hP_pos : ∀ r₀ : ℝ, 0 < r₀ → 0 < P r₀ := fun r₀ hr₀ ↦ by
    let ψ : ℝ → ℝ := fun r ↦ c₀ * (u r) ^ (q - 1) - 1
    have hc₀_pos : 0 < c₀ := hc₀
    have hψ_anti : StrictAntiOn ψ (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
      dsimp only [ψ]
      have hlt_u : u r₂ < u r₁ := hu_anti hr₁ hr₂ hlt
      have hpow : (u r₂) ^ (q - 1) < (u r₁) ^ (q - 1) :=
        Real.rpow_lt_rpow (hu_pos r₂ hr₂).le hlt_u (by linarith : 0 < q - 1)
      nlinarith
    rcases le_or_gt 0 (ψ r₀) with hge | hlt
    · have hmono : StrictMonoOn P (Icc 0 r₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
          (hP_cont.mono (fun s hs ↦ hs.1)) fun s hs ↦ ?_
        rw [interior_Icc] at hs
        rw [(hP_deriv s hs.1).deriv]
        have hψs : 0 < ψ s := lt_of_le_of_lt hge (hψ_anti hs.1.le hr₀.le hs.2)
        have h1 : 0 < s ^ n * (u s) ^ 2 :=
          mul_pos (pow_pos hs.1 n) (sq_pos_of_pos (hu_pos s hs.1.le))
        exact mul_pos h1 hψs
      have h := hmono ⟨le_rfl, hr₀.le⟩ ⟨hr₀.le, le_rfl⟩ hr₀
      rwa [hP_zero] at h
    · have hanti : StrictAntiOn P (Ici r₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici r₀)
          (hP_cont.mono (fun s hs ↦ le_trans hr₀.le hs)) fun s hs ↦ ?_
        rw [interior_Ici, mem_Ioi] at hs
        have hspos : 0 < s := lt_trans hr₀ hs
        rw [(hP_deriv s hspos).deriv]
        have hψs : ψ s < 0 := lt_trans (hψ_anti hr₀.le hspos.le hs) hlt
        have h1 : 0 < s ^ n * (u s) ^ 2 :=
          mul_pos (pow_pos hspos n) (sq_pos_of_pos (hu_pos s hspos.le))
        exact mul_neg_of_pos_of_neg h1 hψs
      have hstep : P (r₀ + 1) < P r₀ :=
        hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith)
      have hle0 : (0 : ℝ) ≤ P (r₀ + 1) :=
        le_of_tendsto hP_lim (eventually_atTop.mpr ⟨r₀ + 1, fun r hr ↦
          hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hr⟩)
      linarith
  -- Now z(r) = -r u'(r) / u(r) satisfies z'(r) = (2 P + ((q-1)/(q+1)) r^(n+1) u^(q+1)) / (r^n u^2)
  let z : ℝ → ℝ := fun r ↦ -r * u' r / u r
  have hz_cont : ContinuousOn z (Ioi 0) :=
    ((continuousOn_id.neg.mul
      ((kwong_radialShotDeriv_continuousOn hq α₀).mono Ioi_subset_Ici_self)).div
      ((kwong_radialShot_continuousOn hq α₀).mono Ioi_subset_Ici_self)
      fun r hr ↦ (hu_pos r hr.le).ne')
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hz_cont fun r hr ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hr
  have hu_d := kwong_radialShot_hasDerivAt (n := n) hq α₀ hr
  have hu'_d := kwong_radialShotDeriv_hasDerivAt (n := n) hq α₀ hr
  have hnum_d : HasDerivAt (fun s ↦ -s * u' s)
      (((n : ℝ) - 1) * u' r + r * kwongRadialNonlin q (u r)) r := by
    refine (((hasDerivAt_id r).neg).mul hu'_d).congr_deriv ?_
    dsimp only [u, u', Pi.neg_apply, id_eq]
    field_simp [hr.ne']; ring
  have hz_d : HasDerivAt z
      ((2 * P r + ((q - 1) / (q + 1)) * r ^ (n + 1) * (u r) ^ (q + 1)) /
        (r ^ n * (u r) ^ 2)) r := by
    refine (hnum_d.div hu_d (hu_pos r hr.le).ne').congr_deriv ?_
    have hur : 0 < u r := hu_pos r hr.le
    have hpot : kwongRadialPot q (u r) = (u r) ^ (q + 1) / (q + 1) - (u r) ^ 2 / 2 := by
      rw [kwong_radialPot_def]; rw [abs_of_pos hur]
    have hnf : kwongRadialNonlin q (u r) = (u r) ^ q - u r := kwong_radialNonlin_pos hur
    have hpow1 : (u r) ^ q * u r = (u r) ^ (q + 1) := by rw [← Real.rpow_add_one hur.ne']
    have hne1 : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
    have hne2 : (u r) ^ 2 ≠ 0 := pow_ne_zero 2 hur.ne'
    have hq1 : q + 1 ≠ 0 := by linarith
    have hnum_eq :
        ((((n : ℝ) - 1) * u' r + r * ((u r) ^ q - u r)) * u r - -r * u' r * u' r) * r ^ n =
          2 * P r + (q - 1) / (q + 1) * r ^ (n + 1) * (u r) ^ (q + 1) := by
      dsimp only [P]
      rw [hpot, ← hpow1, pow_succ]
      field_simp [hq1]; ring
    rw [hnf, div_eq_div_iff hne2 (mul_ne_zero hne1 hne2)]
    linear_combination (u r) ^ 2 * hnum_eq
  rw [hz_d.deriv]
  have hnum_pos : 0 < 2 * P r + ((q - 1) / (q + 1)) * r ^ (n + 1) * (u r) ^ (q + 1) := by
    have h1 := hP_pos r hr
    have h2 : 0 < ((q - 1) / (q + 1)) * r ^ (n + 1) * (u r) ^ (q + 1) := by
      have := hu_pos r hr.le; positivity
    linarith
  have hden_pos : 0 < r ^ n * (u r) ^ 2 :=
    mul_pos (pow_pos hr n) (sq_pos_of_pos (hu_pos r hr.le))
  exact div_pos hnum_pos hden_pos

private lemma variation_not_zero_deriv {n : ℕ} {q α₀ r₀ : ℝ} (hq : 1 < q)
    (hG : α₀ ∈ kwongGset n q) {v v' : ℝ → ℝ}
    (hv0 : v 0 = 1) (hv_cont : ContinuousOn v (Ici 0)) (hv'_cont : ContinuousOn v' (Ici 0))
    (hdv : ∀ r : ℝ, 0 < r → HasDerivAt v (v' r) r)
    (hdv' : ∀ r : ℝ, 0 < r →
      HasDerivAt v'
        (-kwongRadialNonlinDeriv q (kwongRadialShot n q α₀ r) * v r - (n : ℝ) * v' r / r) r)
    (hr₀ : 0 < r₀) (hvr₀ : v r₀ = 0) (hv'r₀ : v' r₀ = 0) : False := by
  let u := kwongRadialShot n q α₀
  have hu_anti := radialShot_strictAntiOn hq hG
  have hv_zero : ∀ a : ℝ, 0 < a → a ≤ r₀ → v a = 0 := fun a ha har ↦ by
    have hsub : Icc a r₀ ⊆ Ici (0 : ℝ) := fun s hs ↦ le_trans ha.le hs.1
    let M : ℝ := (q * α₀ ^ (q - 1) + 1) + (n : ℝ) / a
    have hM : 0 ≤ M := by dsimp only [M]; have := hG.1; positivity
    have hzero := kwong_gronwall_zero_of_ode (y := v) (y' := v')
      (y'' := fun s ↦ -kwongRadialNonlinDeriv q (u s) * v s - (n : ℝ) * v' s / s)
      har le_rfl hM (hv_cont.mono hsub) (hv'_cont.mono hsub)
      (fun s hs ↦ hdv s (lt_trans ha hs.1)) (fun s hs ↦ hdv' s (lt_trans ha hs.1))
      (fun s hs ↦ by
        have hspos : 0 < s := lt_trans ha hs.1
        have hus_pos : 0 < u s := hG.2.1 s hspos.le
        have hus_le : u s ≤ α₀ := by
          rw [← kwong_radialShot_zero (n := n) hq α₀]
          exact hu_anti.antitoneOn le_rfl hspos.le hspos.le
        have hfp : |kwongRadialNonlinDeriv q (u s)| ≤ q * α₀ ^ (q - 1) + 1 := by
          rw [kwong_radialNonlinDeriv_def]
          rw [abs_of_pos hus_pos]
          have hp : (u s) ^ (q - 1) ≤ α₀ ^ (q - 1) :=
            Real.rpow_le_rpow hus_pos.le hus_le (by linarith)
          calc |q * (u s) ^ (q - 1) - 1| ≤ |q * (u s) ^ (q - 1)| + 1 := by
                simpa only [abs_one] using abs_sub (q * (u s) ^ (q - 1)) 1
            _ = q * (u s) ^ (q - 1) + 1 := by
                rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hus_pos.le _))]
            _ ≤ q * α₀ ^ (q - 1) + 1 := by gcongr
        have hdiv : |(n : ℝ) * v' s / s| ≤ ((n : ℝ) / a) * |v' s| := by
          rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hspos,
            mul_div_right_comm]
          have hle : (n : ℝ) / s ≤ (n : ℝ) / a := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · exact div_le_div_of_nonneg_left (by positivity) ha hs.1.le
          exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        calc |-kwongRadialNonlinDeriv q (u s) * v s - (n : ℝ) * v' s / s|
            ≤ |-kwongRadialNonlinDeriv q (u s) * v s| + |(n : ℝ) * v' s / s| := abs_sub _ _
          _ = |kwongRadialNonlinDeriv q (u s)| * |v s| + |(n : ℝ) * v' s / s| := by
              rw [abs_mul, abs_neg]
          _ ≤ (q * α₀ ^ (q - 1) + 1) * |v s| + ((n : ℝ) / a) * |v' s| :=
              add_le_add (mul_le_mul_of_nonneg_right hfp (abs_nonneg _)) hdiv
          _ ≤ M * (|v s| + |v' s|) := by
              dsimp only [M]
              have h1 : 0 ≤ q * α₀ ^ (q - 1) + 1 := by have := hG.1; positivity
              have h2 : 0 ≤ (n : ℝ) / a := by positivity
              nlinarith [abs_nonneg (v s), abs_nonneg (v' s)])
      hvr₀ hv'r₀
    exact (hzero a ⟨le_rfl, har⟩).1
  have hlim1 : Tendsto v (𝓝[>] 0) (𝓝 1) := by
    rw [← hv0]
    exact (hv_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hlim0 : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with a ha
    exact (hv_zero a ha.1 ha.2.le).symm
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

private lemma exists_first_zero_of_pos_at_left {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hfa : 0 < f a) (hex : ∃ r : ℝ, a < r ∧ f r ≤ 0) :
    ∃ r₀ : ℝ, a < r₀ ∧ f r₀ = 0 ∧ ∀ r : ℝ, a ≤ r → r < r₀ → 0 < f r := by
  let S : Set ℝ := {r : ℝ | a < r ∧ f r ≤ 0}
  have hS_ne : S.Nonempty := hex
  have hS_bdd : BddBelow S := ⟨a, fun _ hr ↦ hr.1.le⟩
  have hev := (hf a (mem_Ici.mpr le_rfl)).eventually (Ioi_mem_nhds hfa)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hlb : ∀ r ∈ S, a + δ ≤ r := fun r hr ↦ by
    by_contra hlt; push Not at hlt
    have hpos : 0 < f r := hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith) hr.1.le
    linarith [hr.2]
  let r₀ : ℝ := sInf S
  have hr₀_gt : a < r₀ := lt_of_lt_of_le (by linarith) (le_csInf hS_ne hlb)
  have hpos_lt : ∀ r : ℝ, a ≤ r → r < r₀ → 0 < f r := fun r har hlt ↦ by
    rcases eq_or_lt_of_le har with rfl | hgt
    · exact hfa
    · by_contra hle; push Not at hle
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hgt, hle⟩) hlt
  have hf_at : ContinuousAt f r₀ := hf.continuousAt (Ici_mem_nhds hr₀_gt)
  have hge0 : 0 ≤ f r₀ := by
    have hlim : Tendsto f (𝓝[<] r₀) (𝓝 (f r₀)) :=
      hf_at.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hr₀_gt] with r hr
    exact (hpos_lt r hr.1.le hr.2).le
  have hle0 : f r₀ ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hev2 := hf_at.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev2
    obtain ⟨ε, hεpos, hε⟩ := hev2
    obtain ⟨r, hrS, hrlt⟩ := Real.lt_sInf_add_pos hS_ne hεpos
    have hrge : r₀ ≤ r := csInf_le hS_bdd hrS
    have hpos : 0 < f r := hε (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrge)]; linarith)
    linarith [hrS.2]
  exact ⟨r₀, hr₀_gt, le_antisymm hle0 hge0, hpos_lt⟩

private lemma exists_rpow_small_tail {n : ℕ} {q α₀ : ℝ} (hq : 1 < q)
    (hG : α₀ ∈ kwongGset n q) (c Rmin : ℝ) (hc : 0 < c) :
    ∃ R₁ : ℝ, Rmin ≤ R₁ ∧
      ∀ r : ℝ, R₁ ≤ r → q * (c * kwongRadialShot n q α₀ r) ^ (q - 1) ≤ 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  let ε : ℝ := (1 / (2 * q)) ^ (1 / (q - 1)) / c
  have hεpos : 0 < ε := div_pos (Real.rpow_pos_of_pos (by positivity) _) hc
  have hev := hG.2.2.2.eventually (Iio_mem_nhds hεpos)
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  refine ⟨max (max R₀ Rmin) 0, (le_max_right R₀ Rmin).trans (le_max_left _ _),
    fun r hr ↦ ?_⟩
  have hr₀ : R₀ ≤ r := ((le_max_left R₀ Rmin).trans (le_max_left _ _)).trans hr
  have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
  have hlt : kwongRadialShot n q α₀ r < ε := hR₀ r hr₀
  have hur_nn : 0 ≤ kwongRadialShot n q α₀ r := (hG.2.1 r hr0).le
  have hcu_le : c * kwongRadialShot n q α₀ r ≤ (1 / (2 * q)) ^ (1 / (q - 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hlt.le hc.le
    dsimp only [ε] at h1
    rwa [mul_div_cancel₀ _ hc.ne'] at h1
  have hpow : (c * kwongRadialShot n q α₀ r) ^ (q - 1) ≤ 1 / (2 * q) := by
    calc (c * kwongRadialShot n q α₀ r) ^ (q - 1)
        ≤ ((1 / (2 * q)) ^ (1 / (q - 1))) ^ (q - 1) :=
          Real.rpow_le_rpow (mul_nonneg hc.le hur_nn) hcu_le hqm1.le
      _ = (1 / (2 * q)) ^ (1 / (q - 1) * (q - 1)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = 1 / (2 * q) := by rw [one_div_mul_cancel hqm1.ne', Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hpow hq0.le
  have hsimp : q * (1 / (2 * q)) = 1 / 2 := by field_simp [hq0.ne']
  linarith

/-- The shooting variation $v = \partial_\alpha u$ for $\alpha_0 \in G$ has a first positive
zero $\tau_1 > 0$ with $v'(\tau_1) < 0$. -/
private lemma variation_exists_first_zero {n : ℕ} {q α₀ : ℝ} (hq : 1 < q)
    (hG : α₀ ∈ kwongGset n q) {v v' : ℝ → ℝ}
    (hv0 : v 0 = 1) (hv'0 : v' 0 = 0)
    (hv_cont : ContinuousOn v (Ici 0)) (hv'_cont : ContinuousOn v' (Ici 0))
    (hdv : ∀ r : ℝ, 0 < r → HasDerivAt v (v' r) r)
    (hdv' : ∀ r : ℝ, 0 < r →
      HasDerivAt v'
        (-kwongRadialNonlinDeriv q (kwongRadialShot n q α₀ r) * v r -
          (n : ℝ) * v' r / r) r) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ v τ₁ = 0 ∧
      (∀ r : ℝ, 0 ≤ r → r < τ₁ → 0 < v r) ∧ v' τ₁ < 0 := by
  let u := kwongRadialShot n q α₀
  let u' := kwongRadialShotDeriv n q α₀
  have hu_anti := radialShot_strictAntiOn hq hG
  have hα0 : 0 < α₀ := by linarith [hG.1]
  have hex : ∃ r : ℝ, 0 < r ∧ v r ≤ 0 := by
    by_contra hno; push Not at hno
    have hv_pos : ∀ r : ℝ, 0 ≤ r → 0 < v r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr with rfl | hgt
      · linarith
      · exact hno r hgt
    let W : ℝ → ℝ := fun r ↦ (r ^ n * u' r) * v r - u r * (r ^ n * v' r)
    have hW0 : W 0 = 0 := by
      dsimp only [W, u']
      rw [kwong_radialShotDeriv_zero hq α₀, hv'0]; ring
    have hW_cont : ContinuousOn W (Ici 0) :=
      ((((continuous_pow n).continuousOn).mul (kwong_radialShotDeriv_continuousOn hq α₀)).mul
        hv_cont).sub ((kwong_radialShot_continuousOn hq α₀).mul
        (((continuous_pow n).continuousOn).mul hv'_cont))
    have hW_d : ∀ r : ℝ, 0 < r →
        HasDerivAt W ((q - 1) * r ^ n * (u r) ^ q * v r) r := fun r hr ↦ by
      have hu_d := kwong_radialShot_hasDerivAt (n := n) hq α₀ hr
      have hrnu'_d := kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α₀ hr
      have hrnv'_d : HasDerivAt (fun s : ℝ ↦ s ^ n * v' s)
          (r ^ n * (-kwongRadialNonlinDeriv q (u r) * v r)) r :=
        kwong_pow_mul_deriv_hasDerivAt (n := n)
          (a := fun s ↦ -kwongRadialNonlinDeriv q (u s) * v s) hr (hdv' r hr)
      refine ((hrnu'_d.mul (hdv r hr)).sub (hu_d.mul hrnv'_d)).congr_deriv ?_
      have hur : 0 < u r := hG.2.1 r hr.le
      have hnf : kwongRadialNonlin q (u r) = (u r) ^ q - u r := kwong_radialNonlin_pos hur
      have hnfd : kwongRadialNonlinDeriv q (u r) = q * (u r) ^ (q - 1) - 1 := by
        rw [kwong_radialNonlinDeriv_def]; rw [abs_of_pos hur]
      have hpow : (u r) ^ (q - 1) * u r = (u r) ^ q := by
        calc (u r) ^ (q - 1) * u r = (u r) ^ (q - 1) * (u r) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (u r) ^ (q - 1 + 1) := (Real.rpow_add hur _ _).symm
          _ = (u r) ^ q := by congr 1; ring
      rw [hnf, hnfd]
      linear_combination q * r ^ n * v r * hpow
    have hW_mono : StrictMonoOn W (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hW_cont fun r hr ↦ ?_
      rw [interior_Ici, mem_Ioi] at hr
      rw [(hW_d r hr).deriv]
      have hur := hG.2.1 r hr.le
      have hvr := hv_pos r hr.le
      have hq1 : 0 < q - 1 := by linarith
      positivity
    have hW1_pos : 0 < W 1 := by
      have := hW_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
      rwa [hW0] at this
    have hratio_anti : StrictAntiOn (fun s ↦ v s / u s) (Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 0)
        (hv_cont.div (kwong_radialShot_continuousOn hq α₀) fun r hr ↦ (hG.2.1 r hr).ne')
        fun r hr ↦ ?_
      rw [interior_Ici, mem_Ioi] at hr
      have hd_div : HasDerivAt (fun s ↦ v s / u s)
          ((v' r * u r - v r * u' r) / (u r) ^ 2) r :=
        (hdv r hr).div (kwong_radialShot_hasDerivAt (n := n) hq α₀ hr) (hG.2.1 r hr.le).ne'
      rw [hd_div.deriv]
      have hWr : 0 < W r := by
        have := hW_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
        rwa [hW0] at this
      have hnum : v' r * u r - v r * u' r < 0 := by
        have hmul : r ^ n * (v' r * u r - v r * u' r) = -W r := by dsimp only [W]; ring
        have hneg : r ^ n * (v' r * u r - v r * u' r) < 0 := by linarith
        exact (mul_neg_iff.mp hneg).resolve_right
          (fun h ↦ not_lt_of_ge (pow_pos hr n).le h.1) |>.2
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (hG.2.1 r hr.le))
    have hv_le_u : ∀ r : ℝ, 0 ≤ r → v r ≤ (1 / α₀) * u r := fun r hr ↦ by
      have hle := hratio_anti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
      have hu0 : u 0 = α₀ := kwong_radialShot_zero hq α₀
      rw [hv0, hu0] at hle
      have hur := hG.2.1 r hr
      have := mul_le_mul_of_nonneg_right hle hur.le
      rwa [div_mul_cancel₀ _ hur.ne'] at this
    have hv_lim : Tendsto v atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun r hr ↦ (hv_pos r hr).le⟩)
        (eventually_atTop.mpr ⟨0, fun r hr ↦ hv_le_u r hr⟩) ?_
      simpa only [mul_zero] using hG.2.2.2.const_mul (1 / α₀)
    obtain ⟨R₁, hR₁ge1, hsmall⟩ := exists_rpow_small_tail hq hG 1 1 zero_lt_one
    have hR₁pos : 0 < R₁ := by linarith
    have hrnv'_mono : StrictMonoOn (fun s ↦ s ^ n * v' s) (Ici R₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici R₁)
        ((((continuous_pow n).continuousOn).mul hv'_cont).mono
          (fun s hs ↦ le_trans hR₁pos.le hs))
        fun r hr ↦ ?_
      rw [interior_Ici, mem_Ioi] at hr
      have hrpos : 0 < r := lt_trans hR₁pos hr
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ n * v' s)
          (r ^ n * (-kwongRadialNonlinDeriv q (u r) * v r)) r :=
        kwong_pow_mul_deriv_hasDerivAt (n := n)
          (a := fun s ↦ -kwongRadialNonlinDeriv q (u s) * v s) hrpos (hdv' r hrpos)
      rw [hd.deriv]
      have hsm := hsmall r hr.le
      rw [one_mul] at hsm
      have hcoeff : 1 / 2 ≤ -kwongRadialNonlinDeriv q (u r) := by
        rw [kwong_radialNonlinDeriv_def]; rw [abs_of_pos (hG.2.1 r hrpos.le)]; linarith
      exact mul_pos (pow_pos hrpos n) (mul_pos (by linarith) (hv_pos r hrpos.le))
    have hv'_nonpos : ∀ r : ℝ, R₁ ≤ r → v' r ≤ 0 := fun r hr ↦ by
      by_contra hgt; push Not at hgt
      have hrpos : 0 < r := lt_of_lt_of_le hR₁pos hr
      have hv_inc : StrictMonoOn v (Ici r) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici r)
          (hv_cont.mono (fun s hs ↦ le_trans hrpos.le hs)) fun s hs ↦ ?_
        rw [interior_Ici, mem_Ioi] at hs
        have hspos : 0 < s := lt_trans hrpos hs
        rw [(hdv s hspos).deriv]
        have hlt := hrnv'_mono hr (le_trans hr hs.le) hs
        have hpos : 0 < s ^ n * v' s := lt_trans (mul_pos (pow_pos hrpos n) hgt) hlt
        exact (mul_pos_iff.mp hpos).resolve_right
          (fun h ↦ not_lt_of_ge (pow_pos hspos n).le h.1) |>.2
      have hle0 : v r ≤ 0 := ge_of_tendsto hv_lim
        (eventually_atTop.mpr ⟨r, fun s hs ↦ hv_inc.monotoneOn le_rfl hs hs⟩)
      linarith [hv_pos r hrpos.le]
    obtain ⟨C, hCpos, hC⟩ := kwong_Gset_exp_decay hq hG
    let B : ℝ := |R₁ ^ n * v' R₁|
    have hW_lim : Tendsto W atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun r ↦ C * (r ^ n * Real.exp (-(1 / 2) * r)) + B * u r)
        (eventually_atTop.mpr ⟨R₁, fun r hr ↦ ?_⟩) ?_
      · have hrpos : 0 < r := lt_of_lt_of_le hR₁pos hr
        have hur_le : u r ≤ α₀ := by
          rw [← kwong_radialShot_zero (n := n) hq α₀]
          exact hu_anti.antitoneOn le_rfl hrpos.le hrpos.le
        have hvr_le1 : v r ≤ 1 := by
          have h1 := hv_le_u r hrpos.le
          have h2 : (1 / α₀) * u r ≤ (1 / α₀) * α₀ := by gcongr
          rw [one_div_mul_cancel hα0.ne'] at h2; linarith
        have hrnv'_bd : |r ^ n * v' r| ≤ B := by
          have hlo : R₁ ^ n * v' R₁ ≤ r ^ n * v' r := hrnv'_mono.monotoneOn le_rfl hr hr
          have hhi : r ^ n * v' r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hrpos.le _)
            (hv'_nonpos r hr)
          rw [abs_of_nonpos hhi]
          dsimp only [B]
          rw [abs_of_nonpos (le_trans hlo hhi)]; linarith
        rw [Real.norm_eq_abs]
        calc |W r| ≤ |(r ^ n * u' r) * v r| + |u r * (r ^ n * v' r)| := abs_sub _ _
          _ = r ^ n * |u' r| * v r + u r * |r ^ n * v' r| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hrpos.le _),
                abs_of_pos (hv_pos r hrpos.le), abs_of_pos (hG.2.1 r hrpos.le)]
          _ ≤ r ^ n * (C * Real.exp (-(1 / 2) * r)) * 1 + u r * B := by
              have hvr0 : 0 ≤ v r := (hv_pos r hrpos.le).le
              have hur0 : 0 ≤ u r := (hG.2.1 r hrpos.le).le
              have hu'bd : |u' r| ≤ C * Real.exp (-(1 / 2) * r) := (hC r hrpos.le).2
              gcongr
          _ = C * (r ^ n * Real.exp (-(1 / 2) * r)) + B * u r := by ring
      · have h1 := (tendsto_pow_mul_exp_neg_half n).const_mul C
        have h2 := hG.2.2.2.const_mul B
        simpa only [mul_zero, add_zero] using h1.add h2
    have hW1_le : W 1 ≤ 0 := ge_of_tendsto hW_lim (eventually_atTop.mpr ⟨1, fun r hr ↦
      hW_mono.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) hr⟩)
    linarith
  obtain ⟨τ₁, hτ₁_pos, hvτ₁, hv_pos_lt⟩ :=
    exists_first_zero_of_pos_at_left hv_cont (by linarith) hex
  have hv'τ₁_le : v' τ₁ ≤ 0 := by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδpos, _, hL⟩ := hasDerivAt_gt_of_pos (hdv τ₁ hτ₁_pos) hgt
    let x : ℝ := max (τ₁ / 2) (τ₁ - δ / 2)
    have hx_mem : x ∈ Ioo (τ₁ - δ) τ₁ :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    have hx_pos : 0 ≤ x := le_trans (by linarith) (le_max_left _ _)
    have hlt := hL x hx_mem
    rw [hvτ₁] at hlt
    linarith [hv_pos_lt x hx_pos hx_mem.2]
  have hv'τ₁_ne : v' τ₁ ≠ 0 := fun h0 ↦
    variation_not_zero_deriv hq hG hv0 hv_cont hv'_cont hdv hdv' hτ₁_pos hvτ₁ h0
  exact ⟨τ₁, hτ₁_pos, hvτ₁, hv_pos_lt, lt_of_le_of_ne hv'τ₁_le hv'τ₁_ne⟩

/-- After its first zero $\tau_1$, the shooting variation $v$ stays strictly negative on
$(\tau_1, \infty)$ and reaches a point $R > \tau_1$ where $v(R) < 0$, $v'(R) < 0$, and
$q (2 u(R))^{q-1} \le 1/2$. -/
private lemma variation_neg_after_first_zero {n : ℕ} {q α₀ τ₁ : ℝ} (hq : 1 < q)
    (hc₀ : 0 < ((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2)
    (hG : α₀ ∈ kwongGset n q) {v v' : ℝ → ℝ}
    (hv'0 : v' 0 = 0)
    (hv_cont : ContinuousOn v (Ici 0)) (hv'_cont : ContinuousOn v' (Ici 0))
    (hdv : ∀ r : ℝ, 0 < r → HasDerivAt v (v' r) r)
    (hdv' : ∀ r : ℝ, 0 < r →
      HasDerivAt v'
        (-kwongRadialNonlinDeriv q (kwongRadialShot n q α₀ r) * v r -
          (n : ℝ) * v' r / r) r)
    (hτ₁ : 0 < τ₁) (hvτ₁ : v τ₁ = 0)
    (hv_pos_lt : ∀ r : ℝ, 0 ≤ r → r < τ₁ → 0 < v r)
    (hv'τ₁ : v' τ₁ < 0) :
    ∃ R : ℝ, 0 < R ∧ q * (2 * kwongRadialShot n q α₀ R) ^ (q - 1) ≤ 1 / 2 ∧
      v R < 0 ∧ v' R < 0 := by
  let u := kwongRadialShot n q α₀
  let u' := kwongRadialShotDeriv n q α₀
  have hu_anti := radialShot_strictAntiOn hq hG
  have hz_mono := z_strictMonoOn_of_Gset hq hc₀ hG
  let z : ℝ → ℝ := fun r ↦ -r * u' r / u r
  let β₁ : ℝ := z τ₁
  have hβ₁_pos : 0 < β₁ := by
    dsimp only [β₁, z]
    have h1 : 0 < -τ₁ * u' τ₁ := by nlinarith [hG.2.2.1 τ₁ hτ₁]
    exact div_pos h1 (hG.2.1 τ₁ hτ₁.le)
  let w : ℝ → ℝ := fun r ↦ r * u' r + β₁ * u r
  let rn_w' : ℝ → ℝ := fun r ↦
    (1 - (n : ℝ) + β₁) * (r ^ n * u' r) - r ^ (n + 1) * kwongRadialNonlin q (u r)
  let h : ℝ → ℝ := fun r ↦ 2 - (2 - β₁ * (q - 1)) * (u r) ^ (q - 1)
  let W : ℝ → ℝ := fun r ↦ rn_w' r * v r - w r * (r ^ n * v' r)
  have hw_cont : ContinuousOn w (Ici 0) :=
    (continuousOn_id.mul (kwong_radialShotDeriv_continuousOn hq α₀)).add
      (continuousOn_const.mul (kwong_radialShot_continuousOn hq α₀))
  have hrnw'_cont : ContinuousOn rn_w' (Ici 0) :=
    (continuousOn_const.mul (((continuous_pow n).continuousOn).mul
      (kwong_radialShotDeriv_continuousOn hq α₀))).sub
      (((continuous_pow (n + 1)).continuousOn).mul
        ((kwong_radialNonlin_continuous hq).comp_continuousOn
          (kwong_radialShot_continuousOn hq α₀)))
  have hW_cont : ContinuousOn W (Ici 0) :=
    (hrnw'_cont.mul hv_cont).sub
      (hw_cont.mul (((continuous_pow n).continuousOn).mul hv'_cont))
  have hW0 : W 0 = 0 := by
    dsimp only [W, rn_w', u']
    rw [kwong_radialShotDeriv_zero hq α₀, hv'0, zero_pow (Nat.succ_ne_zero n)]; ring
  have hwτ₁ : w τ₁ = 0 := by
    dsimp only [w, β₁, z]
    rw [div_mul_cancel₀ _ (hG.2.1 τ₁ hτ₁.le).ne']; ring
  have hWτ₁ : W τ₁ = 0 := by dsimp only [W]; rw [hvτ₁, hwτ₁]; ring
  have hW_d : ∀ r : ℝ, 0 < r → HasDerivAt W (r ^ n * u r * h r * v r) r := fun r hr ↦ by
    have hu_d := kwong_radialShot_hasDerivAt (n := n) hq α₀ hr
    have hu'_d := kwong_radialShotDeriv_hasDerivAt (n := n) hq α₀ hr
    have hrnu'_d := kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α₀ hr
    have hrnv'_d : HasDerivAt (fun s : ℝ ↦ s ^ n * v' s)
        (r ^ n * (-kwongRadialNonlinDeriv q (u r) * v r)) r :=
      kwong_pow_mul_deriv_hasDerivAt (n := n)
        (a := fun s ↦ -kwongRadialNonlinDeriv q (u s) * v s) hr (hdv' r hr)
    have hw_d : HasDerivAt w
        ((1 - (n : ℝ) + β₁) * u' r - r * kwongRadialNonlin q (u r)) r := by
      have h1 := ((hasDerivAt_id r).mul hu'_d).add (hu_d.const_mul β₁)
      refine h1.congr_deriv ?_
      simp only [id_eq]; field_simp [hr.ne']; ring
    have hf_d : HasDerivAt (fun s : ℝ ↦ kwongRadialNonlin q (u s))
        (kwongRadialNonlinDeriv q (u r) * u' r) r :=
      (kwong_radialNonlin_hasDerivAt hq (u r)).comp r hu_d
    have hrnw'_d : HasDerivAt rn_w'
        (-r ^ n * kwongRadialNonlinDeriv q (u r) * w r + r ^ n * u r * h r) r := by
      have h1 :=
        (hrnu'_d.const_mul (1 - (n : ℝ) + β₁)).sub ((hasDerivAt_pow (n + 1) r).mul hf_d)
      refine h1.congr_deriv ?_
      have hur : 0 < u r := hG.2.1 r hr.le
      have hnf : kwongRadialNonlin q (u r) = (u r) ^ q - u r := kwong_radialNonlin_pos hur
      have hnfd : kwongRadialNonlinDeriv q (u r) = q * (u r) ^ (q - 1) - 1 := by
        rw [kwong_radialNonlinDeriv_def]; rw [abs_of_pos hur]
      have hpow : (u r) ^ (q - 1) * u r = (u r) ^ q := by
        calc (u r) ^ (q - 1) * u r = (u r) ^ (q - 1) * (u r) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (u r) ^ (q - 1 + 1) := (Real.rpow_add hur _ _).symm
          _ = (u r) ^ q := by congr 1; ring
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      dsimp only [w, h]
      rw [pow_succ, hnf, hnfd]
      linear_combination (2 - β₁ * (q - 1) + β₁ * q) * r ^ n * hpow
    refine ((hrnw'_d.mul (hdv r hr)).sub (hw_d.mul hrnv'_d)).congr_deriv ?_
    dsimp only [rn_w']; rw [pow_succ]; ring
  obtain ⟨rstar, hrstar, hW'0⟩ := exists_hasDerivAt_eq_zero hτ₁
    (hW_cont.mono (fun s hs ↦ hs.1)) (by rw [hW0, hWτ₁])
    (fun s hs ↦ hW_d s hs.1)
  have hhrstar : h rstar = 0 := by
    have h1 : rstar ^ n ≠ 0 := (pow_pos hrstar.1 n).ne'
    have h2 : u rstar ≠ 0 := (hG.2.1 rstar hrstar.1.le).ne'
    have h3 : v rstar ≠ 0 := (hv_pos_lt rstar hrstar.1.le hrstar.2).ne'
    have := mul_eq_zero.mp hW'0
    rcases this with h123 | h3'
    · rcases mul_eq_zero.mp h123 with h12 | hh
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact absurd h1' h1
        · exact absurd h2' h2
      · exact hh
    · exact absurd h3' h3
  have hcoeff_pos : 0 < 2 - β₁ * (q - 1) := by
    dsimp only [h] at hhrstar
    have hpow_pos : 0 < (u rstar) ^ (q - 1) :=
      Real.rpow_pos_of_pos (hG.2.1 rstar hrstar.1.le) _
    nlinarith
  have hh_pos : ∀ r : ℝ, τ₁ ≤ r → 0 < h r := fun r hr ↦ by
    have hlt_u : u r < u rstar :=
      hu_anti hrstar.1.le (le_trans hτ₁.le hr) (lt_of_lt_of_le hrstar.2 hr)
    have hlt_pow : (u r) ^ (q - 1) < (u rstar) ^ (q - 1) :=
      Real.rpow_lt_rpow (hG.2.1 r (le_trans hτ₁.le hr)).le hlt_u (by linarith)
    dsimp only [h] at hhrstar ⊢
    nlinarith
  have hv_neg_after : ∀ r : ℝ, τ₁ < r → v r < 0 := by
    by_contra hno; push Not at hno
    obtain ⟨r₀, hr₀_gt, hvr₀⟩ := hno
    obtain ⟨δ, hδpos, hR, _⟩ := hasDerivAt_lt_of_neg (hdv τ₁ hτ₁) hv'τ₁
    have hδ_le : τ₁ + δ ≤ r₀ := by
      by_contra hlt; push Not at hlt
      have := hR r₀ ⟨hr₀_gt, hlt⟩
      rw [hvτ₁] at this; linarith
    let a' : ℝ := τ₁ + δ / 2
    have ha'_mem : a' ∈ Ioo τ₁ (τ₁ + δ) :=
      ⟨by dsimp only [a']; linarith, by dsimp only [a']; linarith⟩
    have hva'_neg : v a' < 0 := by simpa only [hvτ₁] using hR a' ha'_mem
    obtain ⟨τ₂, hτ₂_gt, hvτ₂_neg, hv_neg_mid⟩ := exists_first_zero_of_pos_at_left
      (f := fun s ↦ -v s) (a := a')
      (hv_cont.neg.mono (fun s hs ↦ le_trans (le_trans hτ₁.le ha'_mem.1.le) hs))
      (by linarith) ⟨r₀, by linarith [ha'_mem.2], by linarith⟩
    have hτ₂_gt_τ₁ : τ₁ < τ₂ := lt_trans ha'_mem.1 hτ₂_gt
    have hτ₂_pos : 0 < τ₂ := lt_trans hτ₁ hτ₂_gt_τ₁
    have hvτ₂ : v τ₂ = 0 := by linarith
    have hv_neg_Ioo : ∀ s ∈ Ioo τ₁ τ₂, v s < 0 := fun s hs ↦ by
      by_cases hsa' : a' ≤ s
      · have := hv_neg_mid s hsa' hs.2; linarith
      · push Not at hsa'
        have := hR s ⟨hs.1, lt_trans hsa' ha'_mem.2⟩
        rwa [hvτ₁] at this
    have hv'τ₂_nn : 0 ≤ v' τ₂ := by
      by_contra hlt; push Not at hlt
      obtain ⟨ε, hεpos, _, hL⟩ := hasDerivAt_lt_of_neg (hdv τ₂ hτ₂_pos) hlt
      let x : ℝ := max ((τ₁ + τ₂) / 2) (τ₂ - ε / 2)
      have hx_L : x ∈ Ioo (τ₂ - ε) τ₂ :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
      have hx_Ioo : x ∈ Ioo τ₁ τ₂ :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hx_L.2⟩
      have hgt := hL x hx_L
      rw [hvτ₂] at hgt
      linarith [hv_neg_Ioo x hx_Ioo]
    have hW_anti : StrictAntiOn W (Icc τ₁ τ₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc τ₁ τ₂)
        (hW_cont.mono (fun s hs ↦ le_trans hτ₁.le hs.1)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hspos : 0 < s := lt_trans hτ₁ hs.1
      rw [(hW_d s hspos).deriv]
      have h1 : 0 < s ^ n * u s * h s :=
        mul_pos (mul_pos (pow_pos hspos n) (hG.2.1 s hspos.le)) (hh_pos s hs.1.le)
      exact mul_neg_of_pos_of_neg h1 (hv_neg_Ioo s hs)
    have hWτ₂_neg : W τ₂ < 0 := by
      have := hW_anti (⟨le_rfl, hτ₂_gt_τ₁.le⟩ : τ₁ ∈ Icc τ₁ τ₂)
        ⟨hτ₂_gt_τ₁.le, le_rfl⟩ hτ₂_gt_τ₁
      rwa [hWτ₁] at this
    have hwτ₂_neg : w τ₂ < 0 := by
      have hz_lt : β₁ < z τ₂ := hz_mono hτ₁ hτ₂_pos hτ₂_gt_τ₁
      have huτ₂ := hG.2.1 τ₂ hτ₂_pos.le
      have h1 : β₁ * u τ₂ < z τ₂ * u τ₂ := mul_lt_mul_of_pos_right hz_lt huτ₂
      dsimp only [z] at h1
      rw [div_mul_cancel₀ _ huτ₂.ne'] at h1
      dsimp only [w]; linarith
    have hWτ₂_nn : 0 ≤ W τ₂ := by
      dsimp only [W]; rw [hvτ₂, mul_zero, zero_sub]
      have h1 : 0 ≤ -w τ₂ := by linarith
      have h2 : 0 ≤ τ₂ ^ n * v' τ₂ := mul_nonneg (pow_nonneg hτ₂_pos.le _) hv'τ₂_nn
      nlinarith
    linarith
  obtain ⟨R₁, hR₁ge, hsmall⟩ := exists_rpow_small_tail hq hG 2 (τ₁ + 1) zero_lt_two
  have hR₁_gt : τ₁ < R₁ := by linarith
  have hR₁_pos : 0 < R₁ := lt_trans hτ₁ hR₁_gt
  have hW_anti : StrictAntiOn W (Ici τ₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici τ₁)
      (hW_cont.mono (fun s hs ↦ le_trans hτ₁.le hs)) fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs
    have hspos : 0 < s := lt_trans hτ₁ hs
    rw [(hW_d s hspos).deriv]
    have h1 : 0 < s ^ n * u s * h s :=
      mul_pos (mul_pos (pow_pos hspos n) (hG.2.1 s hspos.le)) (hh_pos s hs.le)
    exact mul_neg_of_pos_of_neg h1 (hv_neg_after s hs)
  have hWR₁_neg : W R₁ < 0 := by
    have := hW_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hR₁_gt.le) hR₁_gt
    rwa [hWτ₁] at this
  have hex_neg : ∃ R : ℝ, R₁ ≤ R ∧ v' R < 0 := by
    by_contra hno; push Not at hno
    have hv_mono : MonotoneOn v (Ici R₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici R₁)
        (hv_cont.mono (fun s hs ↦ le_trans hR₁_pos.le hs))
        (fun s hs ↦ by
          rw [interior_Ici, mem_Ioi] at hs
          exact (hdv s (lt_trans hR₁_pos hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici, mem_Ioi] at hs
          rw [(hdv s (lt_trans hR₁_pos hs)).deriv]
          exact hno s hs.le)
    have hrnv'_anti : StrictAntiOn (fun s ↦ s ^ n * v' s) (Ici R₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici R₁)
        ((((continuous_pow n).continuousOn).mul hv'_cont).mono
          (fun s hs ↦ le_trans hR₁_pos.le hs))
        fun s hs ↦ ?_
      rw [interior_Ici, mem_Ioi] at hs
      have hspos : 0 < s := lt_trans hR₁_pos hs
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ n * v' t)
          (s ^ n * (-kwongRadialNonlinDeriv q (u s) * v s)) s :=
        kwong_pow_mul_deriv_hasDerivAt (n := n)
          (a := fun t ↦ -kwongRadialNonlinDeriv q (u t) * v t) hspos (hdv' s hspos)
      rw [hd.deriv]
      have hus : 0 < u s := hG.2.1 s hspos.le
      have hsm : q * (u s) ^ (q - 1) ≤ 1 / 2 := by
        have h1 : (u s) ^ (q - 1) ≤ (2 * u s) ^ (q - 1) :=
          Real.rpow_le_rpow hus.le (by linarith) (by linarith)
        have h2 := hsmall s hs.le
        nlinarith [show 0 < q by linarith]
      have hcoeff : 1 / 2 ≤ -kwongRadialNonlinDeriv q (u s) := by
        rw [kwong_radialNonlinDeriv_def]; rw [abs_of_pos hus]; linarith
      exact mul_neg_of_pos_of_neg (pow_pos hspos n)
        (mul_neg_of_pos_of_neg (by linarith) (hv_neg_after s (lt_trans hR₁_gt hs)))
    obtain ⟨C, hCpos, hC⟩ := kwong_Gset_exp_decay hq hG
    let B₁ : ℝ := |v R₁|
    let B₂ : ℝ := R₁ ^ n * v' R₁
    have hB₁_nn : 0 ≤ B₁ := abs_nonneg _
    have hB₂_nn : 0 ≤ B₂ := mul_nonneg (pow_nonneg hR₁_pos.le _) (hno R₁ le_rfl)
    let K₁ : ℝ := |1 - (n : ℝ) + β₁| * C
    let K₂ : ℝ := (α₀ ^ (q - 1) + 1) * C
    have hW_lim : Tendsto W atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun r ↦
          (K₁ * (r ^ n * Real.exp (-(1 / 2) * r)) +
            K₂ * (r ^ (n + 1) * Real.exp (-(1 / 2) * r))) * B₁ +
          (C * (r ^ 1 * Real.exp (-(1 / 2) * r)) +
            β₁ * C * (r ^ 0 * Real.exp (-(1 / 2) * r))) * B₂)
        (eventually_atTop.mpr ⟨R₁, fun r hr ↦ ?_⟩) ?_
      · have hrpos : 0 < r := lt_of_lt_of_le hR₁_pos hr
        have hur : 0 < u r := hG.2.1 r hrpos.le
        have hur_le : u r ≤ α₀ := by
          rw [← kwong_radialShot_zero (n := n) hq α₀]
          exact hu_anti.antitoneOn le_rfl hrpos.le hrpos.le
        have hv_bd : |v r| ≤ B₁ := by
          have hlo : v R₁ ≤ v r := hv_mono le_rfl hr hr
          have hhi : v r < 0 := hv_neg_after r (lt_of_lt_of_le hR₁_gt hr)
          rw [abs_of_neg hhi]; dsimp only [B₁]; rw [abs_of_neg (lt_of_le_of_lt hlo hhi)]; linarith
        have hrnv'_bd : |r ^ n * v' r| ≤ B₂ := by
          have hlo : 0 ≤ r ^ n * v' r := mul_nonneg (pow_nonneg hrpos.le _) (hno r hr)
          have hhi : r ^ n * v' r ≤ B₂ := hrnv'_anti.antitoneOn le_rfl hr hr
          rwa [abs_of_nonneg hlo]
        have hdecay := hC r hrpos.le
        have hw_bd : |w r| ≤ C * (r ^ 1 * Real.exp (-(1 / 2) * r)) +
            β₁ * C * (r ^ 0 * Real.exp (-(1 / 2) * r)) := by
          dsimp only [w]
          calc |r * u' r + β₁ * u r| ≤ |r * u' r| + |β₁ * u r| := abs_add_le _ _
            _ = r * |u' r| + β₁ * u r := by
                rw [abs_mul, abs_mul, abs_of_pos hrpos, abs_of_pos hβ₁_pos, abs_of_pos hur]
            _ ≤ r * (C * Real.exp (-(1 / 2) * r)) + β₁ * (C * Real.exp (-(1 / 2) * r)) := by
                gcongr
                · exact hdecay.2
                · exact hdecay.1
            _ = C * (r ^ 1 * Real.exp (-(1 / 2) * r)) +
                β₁ * C * (r ^ 0 * Real.exp (-(1 / 2) * r)) := by rw [pow_one, pow_zero]; ring
        have hnf_bd : |kwongRadialNonlin q (u r)| ≤ K₂ * Real.exp (-(1 / 2) * r) := by
          rw [kwong_radialNonlin_pos hur]
          have hpow_le : (u r) ^ q ≤ α₀ ^ (q - 1) * u r := by
            have h1 : (u r) ^ (q - 1) ≤ α₀ ^ (q - 1) :=
              Real.rpow_le_rpow hur.le hur_le (by linarith)
            have h2 : (u r) ^ (q - 1) * u r = (u r) ^ q := by
              calc (u r) ^ (q - 1) * u r
                  = (u r) ^ (q - 1) * (u r) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (u r) ^ (q - 1 + 1) := (Real.rpow_add hur _ _).symm
                _ = (u r) ^ q := by congr 1; ring
            rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hur.le
          calc |(u r) ^ q - u r| ≤ |(u r) ^ q| + |u r| := abs_sub _ _
            _ = (u r) ^ q + u r := by
                rw [abs_of_pos (Real.rpow_pos_of_pos hur _), abs_of_pos hur]
            _ ≤ (α₀ ^ (q - 1) + 1) * u r := by linarith
            _ ≤ (α₀ ^ (q - 1) + 1) * (C * Real.exp (-(1 / 2) * r)) := by
                have hα0 : 0 < α₀ := by linarith [hG.1]
                exact mul_le_mul_of_nonneg_left hdecay.1 (by positivity)
            _ = K₂ * Real.exp (-(1 / 2) * r) := by dsimp only [K₂]; ring
        have hrnw'_bd : |rn_w' r| ≤ K₁ * (r ^ n * Real.exp (-(1 / 2) * r)) +
            K₂ * (r ^ (n + 1) * Real.exp (-(1 / 2) * r)) := by
          dsimp only [rn_w']
          calc |(1 - (n : ℝ) + β₁) * (r ^ n * u' r) - r ^ (n + 1) * kwongRadialNonlin q (u r)|
              ≤ |(1 - (n : ℝ) + β₁) * (r ^ n * u' r)| +
                  |r ^ (n + 1) * kwongRadialNonlin q (u r)| := abs_sub _ _
            _ = |1 - (n : ℝ) + β₁| * (r ^ n * |u' r|) +
                  r ^ (n + 1) * |kwongRadialNonlin q (u r)| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hrpos.le _),
                  abs_of_nonneg (pow_nonneg hrpos.le _)]
            _ ≤ |1 - (n : ℝ) + β₁| * (r ^ n * (C * Real.exp (-(1 / 2) * r))) +
                  r ^ (n + 1) * (K₂ * Real.exp (-(1 / 2) * r)) := by
                gcongr; exact hdecay.2
            _ = K₁ * (r ^ n * Real.exp (-(1 / 2) * r)) +
                  K₂ * (r ^ (n + 1) * Real.exp (-(1 / 2) * r)) := by dsimp only [K₁]; ring
        rw [Real.norm_eq_abs]
        calc |W r| ≤ |rn_w' r * v r| + |w r * (r ^ n * v' r)| := abs_sub _ _
          _ = |rn_w' r| * |v r| + |w r| * |r ^ n * v' r| := by rw [abs_mul, abs_mul]
          _ ≤ (K₁ * (r ^ n * Real.exp (-(1 / 2) * r)) +
                K₂ * (r ^ (n + 1) * Real.exp (-(1 / 2) * r))) * B₁ +
              (C * (r ^ 1 * Real.exp (-(1 / 2) * r)) +
                β₁ * C * (r ^ 0 * Real.exp (-(1 / 2) * r))) * B₂ :=
              add_le_add (mul_le_mul hrnw'_bd hv_bd (abs_nonneg _)
                (add_nonneg (mul_nonneg (by dsimp only [K₁]; positivity) (by positivity))
                  (mul_nonneg (by dsimp only [K₂]; have := hG.1; positivity) (by positivity))))
                (mul_le_mul hw_bd hrnv'_bd (abs_nonneg _) (by positivity))
      · have h1 := (((tendsto_pow_mul_exp_neg_half n).const_mul K₁).add
          ((tendsto_pow_mul_exp_neg_half (n + 1)).const_mul K₂)).mul_const B₁
        have h2 := (((tendsto_pow_mul_exp_neg_half 1).const_mul C).add
          ((tendsto_pow_mul_exp_neg_half 0).const_mul (β₁ * C))).mul_const B₂
        simpa only [mul_zero, zero_mul, add_zero] using h1.add h2
    have hWR₁_ge : 0 ≤ W R₁ :=
      le_of_tendsto hW_lim (eventually_atTop.mpr ⟨R₁, fun r hr ↦
        hW_anti.antitoneOn (mem_Ici.mpr hR₁_gt.le) (mem_Ici.mpr (le_trans hR₁_gt.le hr)) hr⟩)
    linarith
  obtain ⟨R, hRge, hv'R⟩ := hex_neg
  exact ⟨R, lt_of_lt_of_le hR₁_pos hRge, hsmall R hRge,
    hv_neg_after R (lt_of_lt_of_le hR₁_gt hRge), hv'R⟩

private lemma radialNonlin_sub_ge_half {q B x y : ℝ} (hq : 1 < q)
    (hsmall : q * (2 * B) ^ (q - 1) ≤ 1 / 2) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * B) :
    (1 / 2) * (y - x) ≤ kwongRadialNonlin q x - kwongRadialNonlin q y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (kwongRadialNonlin q)
      (kwongRadialNonlinDeriv q) hlt (kwong_radialNonlin_continuous hq).continuousOn
      fun s _ ↦ kwong_radialNonlin_hasDerivAt hq s
    have hξ_pos : 0 < ξ := lt_of_le_of_lt hx0 hξ.1
    have hξ_le : ξ ≤ 2 * B := le_trans hξ.2.le hy
    have hderiv_le : kwongRadialNonlinDeriv q ξ ≤ -(1 / 2) := by
      rw [kwong_radialNonlinDeriv_def]
      rw [abs_of_pos hξ_pos]
      have hpow := Real.rpow_le_rpow hξ_pos.le hξ_le (by linarith : 0 ≤ q - 1)
      nlinarith [show 0 < q by linarith]
    have hdiff : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff hdiff.ne'] at hsl
    nlinarith

private lemma not_bddAbove_of_pow_mul_deriv_lower {n : ℕ} {R c M : ℝ}
    (hR : 0 < R) (hc : 0 < c) {d d' : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Ici R)) (hd'_cont : ContinuousOn d' (Ici R))
    (hd : ∀ s : ℝ, R < s → HasDerivAt d (d' s) s) (hd'0 : 0 ≤ d' R)
    (hderiv_rn : ∀ s : ℝ, R < s →
      ∃ g : ℝ, c * s ^ n ≤ g ∧ HasDerivAt (fun t ↦ t ^ n * d' t) g s)
    (hM : ∀ s : ℝ, R ≤ s → d s ≤ M) : False := by
  let F : ℝ → ℝ := fun s ↦ s ^ n * d' s - c * (s ^ (n + 1) - R ^ (n + 1)) / ((n : ℝ) + 1)
  have hpoly : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ ↦ c * (t ^ (n + 1) - R ^ (n + 1)) / ((n : ℝ) + 1))
      (c * s ^ n) s := fun s ↦ by
    refine ((((hasDerivAt_pow (n + 1) s).sub_const _).const_mul c).div_const _).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  have hF_mono : MonotoneOn F (Ici R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R)
      ((((continuous_pow n).continuousOn).mul hd'_cont).sub
        (((continuousOn_const.mul (((continuous_pow (n + 1)).continuousOn).sub
          continuousOn_const)).div_const _)))
      (fun s hs ↦ by
        rw [interior_Ici, mem_Ioi] at hs
        obtain ⟨g, _, hdg⟩ := hderiv_rn s hs
        have hFd : HasDerivAt F (g - c * s ^ n) s := hdg.sub (hpoly s)
        exact hFd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici, mem_Ioi] at hs
        obtain ⟨g, hge, hdg⟩ := hderiv_rn s hs
        have hFd : HasDerivAt F (g - c * s ^ n) s := hdg.sub (hpoly s)
        rw [hFd.deriv]; linarith)
  have hF0 : 0 ≤ F R := by
    dsimp only [F]; rw [sub_self, mul_zero, zero_div, sub_zero]
    exact mul_nonneg (pow_nonneg hR.le _) hd'0
  let k : ℝ := c * R / ((n : ℝ) + 1)
  have hk_pos : 0 < k := div_pos (mul_pos hc hR) (by positivity)
  have hd'_lower : ∀ s : ℝ, 2 * R ≤ s → k ≤ d' s := fun s hs ↦ by
    have hsR : R ≤ s := by linarith
    have hspos : 0 < s := by linarith
    have hFs : 0 ≤ F s := le_trans hF0 (hF_mono le_rfl hsR hsR)
    have hpow_half : R ^ (n + 1) ≤ s ^ (n + 1) / 2 := by
      have h1 : R ^ (n + 1) ≤ (s / 2) ^ (n + 1) := pow_le_pow_left₀ hR.le (by linarith) _
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le n))
      rw [div_pow] at h1
      have h3 : s ^ (n + 1) / (2 : ℝ) ^ (n + 1) ≤ s ^ (n + 1) / 2 :=
        div_le_div_of_nonneg_left (pow_nonneg hspos.le _) zero_lt_two h2
      linarith
    have hnum : c * (s ^ (n + 1) / 2) / ((n : ℝ) + 1) ≤ s ^ n * d' s := by
      dsimp only [F] at hFs
      have hsub : s ^ (n + 1) / 2 ≤ s ^ (n + 1) - R ^ (n + 1) := by linarith
      have h1 : c * (s ^ (n + 1) / 2) / ((n : ℝ) + 1) ≤
          c * (s ^ (n + 1) - R ^ (n + 1)) / ((n : ℝ) + 1) := by gcongr
      linarith
    have hmul : s ^ n * k ≤ s ^ n * d' s := by
      have h2 : s ^ n * k = c * (s ^ n * R) / ((n : ℝ) + 1) := by dsimp only [k]; ring
      have h3 : s ^ n * R ≤ s ^ (n + 1) / 2 := by
        rw [pow_succ]; nlinarith [pow_nonneg hspos.le n]
      have h4 : c * (s ^ n * R) / ((n : ℝ) + 1) ≤ c * (s ^ (n + 1) / 2) / ((n : ℝ) + 1) := by
        gcongr
      linarith
    exact le_of_mul_le_mul_left hmul (pow_pos hspos n)
  have hlin_mono : MonotoneOn (fun s ↦ d s - k * s) (Ici (2 * R)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (2 * R))
      ((hd_cont.mono (fun s hs ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hs]))).sub
        (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ by
        rw [interior_Ici, mem_Ioi] at hs
        have h1 : HasDerivAt (fun t ↦ d t - k * t) (d' s - k) s :=
          ((hd s (by linarith)).sub ((hasDerivAt_id s).const_mul k)).congr_deriv (by ring)
        exact h1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici, mem_Ioi] at hs
        have h1 : HasDerivAt (fun t ↦ d t - k * t) (d' s - k) s :=
          ((hd s (by linarith)).sub ((hasDerivAt_id s).const_mul k)).congr_deriv (by ring)
        rw [h1.deriv]; linarith [hd'_lower s hs.le])
  let s₀ : ℝ := max (2 * R) ((M - d (2 * R) + 1) / k + 2 * R)
  have hs₀_ge : 2 * R ≤ s₀ := le_max_left _ _
  have hstep := hlin_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs₀_ge) hs₀_ge
  have hk_mul : M - d (2 * R) + 1 ≤ k * (s₀ - 2 * R) := by
    have h1 : (M - d (2 * R) + 1) / k ≤ s₀ - 2 * R := by
      have := le_max_right (2 * R) ((M - d (2 * R) + 1) / k + 2 * R)
      dsimp only [s₀]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
    rwa [mul_div_cancel₀ _ hk_pos.ne'] at h2
  have hbound := hM s₀ (by linarith)
  linarith

private lemma Gset_right_nbhd_Nset {n : ℕ} {q α₀ : ℝ} (hq : 1 < q)
    (hc₀ : 0 < ((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2)
    (hG : α₀ ∈ kwongGset n q) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo α₀ (α₀ + δ) ⊆ kwongNset n q := by
  let u := kwongRadialShot n q α₀
  let u' := kwongRadialShotDeriv n q α₀
  have hu_anti := radialShot_strictAntiOn hq hG
  obtain ⟨v, v', hv0, hv'0, hv_cont, hv'_cont, hdv, hdv', hvar⟩ :=
    kwong_radialShot_exists_variation (n := n) hq α₀
  obtain ⟨τ₁, hτ₁, hvτ₁, hv_pos_lt, hv'τ₁⟩ :=
    variation_exists_first_zero hq hG hv0 hv'0 hv_cont hv'_cont hdv hdv'
  obtain ⟨R, hR, hsmall, hvR, hv'R⟩ :=
    variation_neg_after_first_zero hq hc₀ hG hv'0 hv_cont hv'_cont hdv hdv'
      hτ₁ hvτ₁ hv_pos_lt hv'τ₁
  obtain ⟨δ₁, hδ₁, hR₁, _⟩ := hasDerivAt_lt_of_neg (hvar R hR.le).1 hvR
  obtain ⟨δ₂, hδ₂, hR₂, _⟩ := hasDerivAt_lt_of_neg (hvar R hR.le).2 hv'R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun α hα ↦ ?_⟩
  have hα1 : 1 < α := lt_trans hG.1 hα.1
  have huR_lt : kwongRadialShot n q α R < u R :=
    hR₁ α ⟨hα.1, lt_of_lt_of_le hα.2 (by linarith [min_le_left δ₁ δ₂])⟩
  have hu'R_lt : kwongRadialShotDeriv n q α R < u' R :=
    hR₂ α ⟨hα.1, lt_of_lt_of_le hα.2 (by linarith [min_le_right δ₁ δ₂])⟩
  refine ⟨hα1, ?_⟩
  by_contra hno; push Not at hno
  let uα := kwongRadialShot n q α
  let uα' := kwongRadialShotDeriv n q α
  let d : ℝ → ℝ := fun s ↦ u s - uα s
  let d' : ℝ → ℝ := fun s ↦ u' s - uα' s
  have hd_cont : ContinuousOn d (Ici R) :=
    ((kwong_radialShot_continuousOn hq α₀).sub (kwong_radialShot_continuousOn hq α)).mono
      (fun s hs ↦ le_trans hR.le hs)
  have hd'_cont : ContinuousOn d' (Ici R) :=
    ((kwong_radialShotDeriv_continuousOn hq α₀).sub
      (kwong_radialShotDeriv_continuousOn hq α)).mono (fun s hs ↦ le_trans hR.le hs)
  have hd_d : ∀ s : ℝ, R < s → HasDerivAt d (d' s) s := fun s hs ↦
    (kwong_radialShot_hasDerivAt hq α₀ (lt_trans hR hs)).sub
      (kwong_radialShot_hasDerivAt hq α (lt_trans hR hs))
  have hrnd'_d : ∀ s : ℝ, R < s → HasDerivAt (fun t ↦ t ^ n * d' t)
      (s ^ n * (kwongRadialNonlin q (uα s) - kwongRadialNonlin q (u s))) s := fun s hs ↦ by
    have h1 := (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α₀ (lt_trans hR hs)).sub
      (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α (lt_trans hR hs))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [d', u', uα', Pi.sub_apply]; ring)).congr_deriv (by ring)
  have hdR_pos : 0 < d R := sub_pos.mpr huR_lt
  have hd'R_pos : 0 < d' R := sub_pos.mpr hu'R_lt
  have hd'_pos : ∀ r : ℝ, R ≤ r → 0 < d' r := by
    by_contra hex; push Not at hex
    obtain ⟨r₁, hr₁ge, hdr₁⟩ := hex
    have hr₁gt : R < r₁ := lt_of_le_of_ne hr₁ge (fun h ↦ by subst h; linarith)
    obtain ⟨rstar, hrstar_gt, hd'rstar, hd'_pos_lt⟩ :=
      exists_first_zero_of_pos_at_left hd'_cont hd'R_pos ⟨r₁, hr₁gt, hdr₁⟩
    have hd_mono : StrictMonoOn d (Icc R rstar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc R rstar)
        (hd_cont.mono (fun s hs ↦ hs.1)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hd_d s hs.1).deriv]
      exact hd'_pos_lt s hs.1.le hs.2
    have hrnd'_mono : StrictMonoOn (fun t ↦ t ^ n * d' t) (Icc R rstar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc R rstar)
        ((continuous_pow n).continuousOn.mul (hd'_cont.mono (fun s hs ↦ hs.1))) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hrnd'_d s hs.1).deriv]
      have hspos : 0 < s := lt_trans hR hs.1
      have hds : d R ≤ d s :=
        hd_mono.monotoneOn ⟨le_rfl, hrstar_gt.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
      have hu_le : u s ≤ u R := hu_anti.antitoneOn hR.le hspos.le hs.1.le
      have hsub := radialNonlin_sub_ge_half hq hsmall (hno s hspos)
        (show uα s ≤ u s by dsimp only [d] at hds; linarith)
        (show u s ≤ 2 * u R by linarith [hG.2.1 R hR.le])
      have hsn : 0 < s ^ n := pow_pos hspos n
      dsimp only [d] at hds; nlinarith
    have hlt := hrnd'_mono ⟨le_rfl, hrstar_gt.le⟩ ⟨hrstar_gt.le, le_rfl⟩ hrstar_gt
    dsimp only at hlt
    rw [hd'rstar, mul_zero] at hlt
    linarith [mul_pos (pow_pos hR n) hd'R_pos]
  have hd_mono : StrictMonoOn d (Ici R) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici R) hd_cont fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hd_d s hs).deriv]
    exact hd'_pos s hs.le
  refine not_bddAbove_of_pow_mul_deriv_lower (n := n) (c := (1 / 2) * d R) (M := u R)
    hR (by positivity) hd_cont hd'_cont hd_d hd'R_pos.le (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · refine ⟨s ^ n * (kwongRadialNonlin q (uα s) - kwongRadialNonlin q (u s)),
      ?_, hrnd'_d s hs⟩
    have hspos : 0 < s := lt_trans hR hs
    have hds : d R ≤ d s := hd_mono.monotoneOn le_rfl hs.le hs.le
    have hu_le : u s ≤ u R := hu_anti.antitoneOn hR.le hspos.le hs.le
    have hsub := radialNonlin_sub_ge_half hq hsmall (hno s hspos)
      (show uα s ≤ u s by dsimp only [d] at hds; linarith)
      (show u s ≤ 2 * u R by linarith [hG.2.1 R hR.le])
    have hsn : 0 ≤ s ^ n := pow_nonneg hspos.le n
    dsimp only [d] at hds; nlinarith
  · have hspos : 0 < s := lt_of_lt_of_le hR hs
    have hu_le : u s ≤ u R := hu_anti.antitoneOn hR.le hspos.le hs
    dsimp only [d]; linarith [hno s hspos]

private lemma Gset_left_nbhd_Pset {n : ℕ} {q α₀ : ℝ} (hq : 1 < q)
    (hc₀ : 0 < ((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2)
    (hG : α₀ ∈ kwongGset n q) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (α₀ - δ) α₀ ⊆ kwongPset n q := by
  let u := kwongRadialShot n q α₀
  let u' := kwongRadialShotDeriv n q α₀
  have hu_anti := radialShot_strictAntiOn hq hG
  obtain ⟨v, v', hv0, hv'0, hv_cont, hv'_cont, hdv, hdv', hvar⟩ :=
    kwong_radialShot_exists_variation (n := n) hq α₀
  obtain ⟨τ₁, hτ₁, hvτ₁, hv_pos_lt, hv'τ₁⟩ :=
    variation_exists_first_zero hq hG hv0 hv'0 hv_cont hv'_cont hdv hdv'
  obtain ⟨R, hR, hsmall, hvR, hv'R⟩ :=
    variation_neg_after_first_zero hq hc₀ hG hv'0 hv_cont hv'_cont hdv hdv'
      hτ₁ hvτ₁ hv_pos_lt hv'τ₁
  obtain ⟨δ₁, hδ₁, _, hL₁⟩ := hasDerivAt_lt_of_neg (hvar R hR.le).1 hvR
  obtain ⟨δ₂, hδ₂, _, hL₂⟩ := hasDerivAt_lt_of_neg (hvar R hR.le).2 hv'R
  obtain ⟨C, hCpos, hLip⟩ := kwong_radialShot_lipschitz (n := n) hq (|α₀| + 1) R hR
  have huR_pos : 0 < u R := hG.2.1 R hR.le
  let δ : ℝ := min (min (α₀ - 1) 1) (min (u R / C) (min δ₁ δ₂))
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min (by linarith [hG.1]) zero_lt_one)
      (lt_min (div_pos huR_pos hCpos) (lt_min hδ₁ hδ₂))
  refine ⟨δ, hδpos, fun α hα ↦ ?_⟩
  have hdiff_lt : |α - α₀| < δ := by
    rw [abs_of_neg (sub_neg.mpr hα.2)]; linarith [hα.1]
  have hα1 : 1 < α := by
    have : |α - α₀| < α₀ - 1 :=
      lt_of_lt_of_le hdiff_lt ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp this).1]
  have hα_bd : |α| ≤ |α₀| + 1 := by
    have h1 : |α - α₀| < 1 :=
      lt_of_lt_of_le hdiff_lt ((min_le_left _ _).trans (min_le_right _ _))
    calc |α| = |(α - α₀) + α₀| := by ring_nf
      _ ≤ |α - α₀| + |α₀| := abs_add_le _ _
      _ ≤ |α₀| + 1 := by linarith
  have hCdiff : C * |α - α₀| < u R := by
    have h1 : |α - α₀| < u R / C :=
      lt_of_lt_of_le hdiff_lt ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_lt_mul_of_pos_left h1 hCpos
    rwa [mul_div_cancel₀ _ hCpos.ne'] at h2
  have hδ_le1 : δ ≤ δ₁ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left δ₁ δ₂)
  have hδ_le2 : δ ≤ δ₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right δ₁ δ₂)
  have huR_lt : u R < kwongRadialShot n q α R :=
    hL₁ α ⟨by linarith [hα.1], hα.2⟩
  have hu'R_lt : u' R < kwongRadialShotDeriv n q α R :=
    hL₂ α ⟨by linarith [hα.1], hα.2⟩
  let uα := kwongRadialShot n q α
  let uα' := kwongRadialShotDeriv n q α
  have huα_pos_Icc : ∀ s ∈ Icc (0 : ℝ) R, 0 < uα s := fun s hs ↦ by
    have hlip := (hLip α α₀ hα_bd (by linarith) s hs).1
    have hle : u R ≤ u s := hu_anti.antitoneOn hs.1 hR.le hs.2
    linarith [(abs_le.mp hlip).1]
  have huαR_lt2 : uα R < 2 * u R := by
    have hlip := (hLip α α₀ hα_bd (by linarith) R ⟨hR.le, le_rfl⟩).1
    linarith [(abs_le.mp hlip).2]
  let d : ℝ → ℝ := fun s ↦ uα s - u s
  let d' : ℝ → ℝ := fun s ↦ uα' s - u' s
  have hd_cont : ContinuousOn d (Ici R) :=
    ((kwong_radialShot_continuousOn hq α).sub (kwong_radialShot_continuousOn hq α₀)).mono
      (fun s hs ↦ le_trans hR.le hs)
  have hd'_cont : ContinuousOn d' (Ici R) :=
    ((kwong_radialShotDeriv_continuousOn hq α).sub
      (kwong_radialShotDeriv_continuousOn hq α₀)).mono (fun s hs ↦ le_trans hR.le hs)
  have hd_d : ∀ s : ℝ, R < s → HasDerivAt d (d' s) s := fun s hs ↦
    (kwong_radialShot_hasDerivAt hq α (lt_trans hR hs)).sub
      (kwong_radialShot_hasDerivAt hq α₀ (lt_trans hR hs))
  have hrnd'_d : ∀ s : ℝ, R < s → HasDerivAt (fun t ↦ t ^ n * d' t)
      (s ^ n * (kwongRadialNonlin q (u s) - kwongRadialNonlin q (uα s))) s := fun s hs ↦ by
    have h1 := (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α (lt_trans hR hs)).sub
      (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α₀ (lt_trans hR hs))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [d', u', uα', Pi.sub_apply]; ring)).congr_deriv (by ring)
  have hdR_pos : 0 < d R := sub_pos.mpr huR_lt
  have hd'R_pos : 0 < d' R := sub_pos.mpr hu'R_lt
  let S : Set ℝ := {r : ℝ | R < r ∧ (d' r ≤ 0 ∨ 2 * u R ≤ uα r)}
  have hS_ne : S.Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hgood : ∀ s : ℝ, R < s → 0 < d' s ∧ uα s < 2 * u R := fun s hs ↦ by
      by_contra hbad
      have hmem : s ∈ S := ⟨hs, (not_and_or.mp hbad).imp not_lt.mp not_lt.mp⟩
      rw [hno] at hmem; exact hmem
    have hd_mono : StrictMonoOn d (Ici R) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici R) hd_cont fun s hs ↦ ?_
      rw [interior_Ici, mem_Ioi] at hs
      rw [(hd_d s hs).deriv]; exact (hgood s hs).1
    refine not_bddAbove_of_pow_mul_deriv_lower (n := n) (c := (1 / 2) * d R) (M := 2 * u R)
      hR (by positivity) hd_cont hd'_cont hd_d hd'R_pos.le (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · refine ⟨s ^ n * (kwongRadialNonlin q (u s) - kwongRadialNonlin q (uα s)),
        ?_, hrnd'_d s hs⟩
      have hspos : 0 < s := lt_trans hR hs
      have hds : d R ≤ d s := hd_mono.monotoneOn le_rfl hs.le hs.le
      have hsub := radialNonlin_sub_ge_half hq hsmall (hG.2.1 s hspos.le).le
        (show u s ≤ uα s by dsimp only [d] at hds; linarith) (hgood s hs).2.le
      have hsn : 0 ≤ s ^ n := pow_nonneg hspos.le n
      dsimp only [d] at hds; nlinarith
    · rcases eq_or_lt_of_le hs with rfl | hgt
      · dsimp only [d]; linarith [huαR_lt2, huR_pos]
      · dsimp only [d]; linarith [(hgood s hgt).2, hG.2.1 s (lt_trans hR hgt).le]
  have hS_bdd : BddBelow S := ⟨R, fun _ hr ↦ hr.1.le⟩
  have hev1 := (hd'_cont R (mem_Ici.mpr le_rfl)).eventually (Ioi_mem_nhds hd'R_pos)
  have hev2 := ((kwong_radialShot_continuousOn hq α).mono (fun s hs ↦ le_trans hR.le hs)
    R (mem_Ici.mpr le_rfl)).eventually (Iio_mem_nhds huαR_lt2)
  have hev := hev1.and hev2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hεpos, hε⟩ := hev
  let rstar : ℝ := sInf S
  have hrstar_gt : R < rstar := by
    refine lt_of_lt_of_le (show R < R + ε by linarith) (le_csInf hS_ne fun r hr ↦ ?_)
    by_contra hlt; push Not at hlt
    have hok := hε (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith) hr.1.le
    rcases hr.2 with h1 | h2 <;> linarith [hok.1, hok.2]
  have hgood_lt : ∀ s : ℝ, R ≤ s → s < rstar → 0 < d' s ∧ uα s < 2 * u R := by
    intro s hRs hlt
    rcases eq_or_lt_of_le hRs with rfl | hgt
    · exact ⟨hd'R_pos, huαR_lt2⟩
    · by_contra hbad
      have hmem : s ∈ S := ⟨hgt, (not_and_or.mp hbad).imp not_lt.mp not_lt.mp⟩
      exact not_lt_of_ge (csInf_le hS_bdd hmem) hlt
  have hd_mono : StrictMonoOn d (Icc R rstar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc R rstar) (hd_cont.mono (fun s hs ↦ hs.1))
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hd_d s hs.1).deriv]; exact (hgood_lt s hs.1.le hs.2).1
  have hrnd'_mono : StrictMonoOn (fun t ↦ t ^ n * d' t) (Icc R rstar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc R rstar)
      ((continuous_pow n).continuousOn.mul (hd'_cont.mono (fun s hs ↦ hs.1))) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hrnd'_d s hs.1).deriv]
    have hspos : 0 < s := lt_trans hR hs.1
    have hds : d R ≤ d s :=
      hd_mono.monotoneOn ⟨le_rfl, hrstar_gt.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
    have hsub := radialNonlin_sub_ge_half hq hsmall (hG.2.1 s hspos.le).le
      (show u s ≤ uα s by dsimp only [d] at hds; linarith) (hgood_lt s hs.1.le hs.2).2.le
    have hsn : 0 < s ^ n := pow_pos hspos n
    dsimp only [d] at hds; nlinarith
  have hd'rstar_pos : 0 < d' rstar := by
    have hlt := hrnd'_mono ⟨le_rfl, hrstar_gt.le⟩ ⟨hrstar_gt.le, le_rfl⟩ hrstar_gt
    have hpos : 0 < rstar ^ n * d' rstar := lt_trans (mul_pos (pow_pos hR n) hd'R_pos) hlt
    exact (mul_pos_iff.mp hpos).resolve_right
      (fun h ↦ not_lt_of_ge (pow_pos (lt_trans hR hrstar_gt) n).le h.1) |>.2
  have huαrstar_ge : 2 * u R ≤ uα rstar := by
    by_contra hlt; push Not at hlt
    have hc1 := (hd'_cont.continuousAt (Ici_mem_nhds hrstar_gt)).eventually
      (Ioi_mem_nhds hd'rstar_pos)
    have hc2 := (((kwong_radialShot_continuousOn hq α).mono
      (fun s hs ↦ le_trans hR.le hs)).continuousAt (Ici_mem_nhds hrstar_gt)).eventually
      (Iio_mem_nhds hlt)
    have hc := hc1.and hc2
    rw [Metric.eventually_nhds_iff] at hc
    obtain ⟨η, hηpos, hη⟩ := hc
    obtain ⟨s, hsS, hslt⟩ := Real.lt_sInf_add_pos hS_ne hηpos
    have hsge : rstar ≤ s := csInf_le hS_bdd hsS
    have hok := hη (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsge)]; linarith)
    rcases hsS.2 with h1 | h2 <;> linarith [hok.1, hok.2]
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope uα uα' hrstar_gt
    ((kwong_radialShot_continuousOn hq α).mono (fun s hs ↦ le_trans hR.le hs.1))
    (fun s hs ↦ kwong_radialShot_hasDerivAt hq α (lt_trans hR hs.1))
  have huα'ξ_pos : 0 < uα' ξ := by
    rw [hsl]; exact div_pos (by linarith) (sub_pos.mpr hrstar_gt)
  refine ⟨hα1, ξ, lt_trans hR hξ.1, huα'ξ_pos, fun s hs ↦ ?_⟩
  by_cases hsR : s ≤ R
  · exact huα_pos_Icc s ⟨hs.1, hsR⟩
  · push Not at hsR
    have hds : d R ≤ d s :=
      hd_mono.monotoneOn ⟨le_rfl, hrstar_gt.le⟩ ⟨hsR.le, le_trans hs.2 hξ.2.le⟩ hsR.le
    have hus : 0 < u s := hG.2.1 s hs.1
    dsimp only [d] at hds; linarith

/-- Kwong's shooting uniqueness: in the energy-subcritical regime
$\frac{n + 1}{q + 1} > \frac{n - 1}{2}$, the ground-state shooting set `kwongGset n q` contains
at most one initial value $\alpha > 1$. -/
theorem kwong_Gset_subsingleton {n : ℕ} {q : ℝ} (hq : 1 < q)
    (hc₀ : 0 < ((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2) :
    (kwongGset n q).Subsingleton := by
  have hno_lt : ∀ α₁ α₂ : ℝ,
      α₁ ∈ kwongGset n q → α₂ ∈ kwongGset n q → α₁ < α₂ → False := by
    intro α₁ α₂ hα₁ hα₂ hlt
    obtain ⟨δ, hδpos, hNsub⟩ := Gset_right_nbhd_Nset hq hc₀ hα₁
    let T : Set ℝ := {t : ℝ | t ∈ Ioc α₁ α₂ ∧ Ioo α₁ t ⊆ kwongNset n q}
    let t₀ : ℝ := min (α₁ + δ) α₂
    have ht₀_gt : α₁ < t₀ := lt_min (by linarith) hlt
    have ht₀_mem : t₀ ∈ T := ⟨⟨ht₀_gt, min_le_right _ _⟩,
      fun x hx ↦ hNsub ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩⟩
    have hT_ne : T.Nonempty := ⟨t₀, ht₀_mem⟩
    have hT_bdd : BddAbove T := ⟨α₂, fun _ ht ↦ ht.1.2⟩
    let β : ℝ := sSup T
    have hβ_gt : α₁ < β := lt_of_lt_of_le ht₀_gt (le_csSup hT_bdd ht₀_mem)
    have hβ_le : β ≤ α₂ := csSup_le hT_ne fun _ ht ↦ ht.1.2
    have hIoo_N : Ioo α₁ β ⊆ kwongNset n q := fun x hx ↦ by
      obtain ⟨t, htT, hxt⟩ := exists_lt_of_lt_csSup hT_ne hx.2
      exact htT.2 ⟨hx.1, hxt⟩
    have hβ_notN : β ∉ kwongNset n q := by
      intro hβN
      rcases eq_or_lt_of_le hβ_le with hβeq | hβlt
      · rw [hβeq] at hβN
        obtain ⟨_, r, hr, hneg⟩ := hβN
        linarith [hα₂.2.1 r hr.le]
      · obtain ⟨ε, hεpos, hball⟩ := (Metric.isOpen_iff.mp (kwong_Nset_isOpen hq)) β hβN
        let β' : ℝ := min (β + ε / 2) α₂
        have hβ'_gt : β < β' := lt_min (by linarith) hβlt
        have hβ'_mem : β' ∈ T := by
          refine ⟨⟨lt_trans hβ_gt hβ'_gt, min_le_right _ _⟩, fun x hx ↦ ?_⟩
          by_cases hxb : x < β
          · exact hIoo_N ⟨hx.1, hxb⟩
          · push Not at hxb
            refine hball ?_
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxb)]
            have : x < β + ε / 2 := lt_of_lt_of_le hx.2 (min_le_left _ _)
            linarith
        exact not_lt_of_ge (le_csSup hT_bdd hβ'_mem) hβ'_gt
    have hβ_notP : β ∉ kwongPset n q := by
      intro hβP
      obtain ⟨ε, hεpos, hball⟩ := (Metric.isOpen_iff.mp (kwong_Pset_isOpen hq)) β hβP
      let x : ℝ := max ((α₁ + β) / 2) (β - ε / 2)
      have hx_N : x ∈ kwongNset n q := hIoo_N ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
      have hx_P : x ∈ kwongPset n q := hball (by
        rw [Metric.mem_ball, Real.dist_eq,
          abs_of_neg (sub_neg.mpr (max_lt (by linarith) (by linarith)))]
        have : β - ε / 2 ≤ x := le_max_right _ _
        linarith)
      exact kwong_Nset_disjoint_Pset hq hx_N hx_P
    have hβ_G : β ∈ kwongGset n q :=
      kwong_mem_Gset_of_not_mem hq (lt_trans hα₁.1 hβ_gt) hβ_notN hβ_notP
    obtain ⟨γ, hγpos, hPsub⟩ := Gset_left_nbhd_Pset hq hc₀ hβ_G
    let x : ℝ := max ((α₁ + β) / 2) (β - γ / 2)
    have hx_N : x ∈ kwongNset n q := hIoo_N ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith)⟩
    have hx_P : x ∈ kwongPset n q := hPsub ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
      max_lt (by linarith) (by linarith)⟩
    exact kwong_Nset_disjoint_Pset hq hx_N hx_P
  intro α₁ hα₁ α₂ hα₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hno_lt α₁ α₂ hα₁ hα₂ hlt
  · exact hno_lt α₂ α₁ hα₂ hα₁ hgt

private lemma radial_sol_mem_Gset {n : ℕ} {q : ℝ} (hq : 1 < q) {u : ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < u r)
    (hu_anti : StrictAntiOn u (Ici 0)) (hu_d0 : deriv u 0 = 0)
    (hu_ode : ∀ r : ℝ, 0 < r →
      deriv (deriv u) r + (n : ℝ) * deriv u r / r - u r + (u r) ^ q = 0) :
    u 0 ∈ kwongGset n q ∧ ∀ r : ℝ, 0 ≤ r → u r = kwongRadialShot n q (u 0) r := by
  have hode' : ∀ r : ℝ, 0 < r →
      deriv (deriv u) r + (n : ℝ) * deriv u r / r + kwongRadialNonlin q (u r) = 0 :=
    fun r hr ↦ by rw [kwong_radialNonlin_pos (hu_pos r hr.le)]; linarith [hu_ode r hr]
  have heq := kwong_radialShot_eq_of_contDiff (n := n) hq hu_cd hu_d0 hode'
  have hu0_gt1 : 1 < u 0 := by
    by_contra hle1; push Not at hle1
    have hrn_mono : StrictMonoOn (fun s ↦ s ^ n * kwongRadialShotDeriv n q (u 0) s) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (((continuous_pow n).continuousOn).mul (kwong_radialShotDeriv_continuousOn hq (u 0)))
        fun r hr ↦ ?_
      rw [interior_Ici, mem_Ioi] at hr
      rw [(kwong_radialShot_mul_pow_hasDerivAt (n := n) hq (u 0) hr).deriv]
      rw [← (heq r hr.le).1, kwong_radialNonlin_pos (hu_pos r hr.le)]
      have hlt1 : u r < 1 := lt_of_lt_of_le (hu_anti le_rfl hr.le hr) hle1
      have hpow_lt : (u r) ^ q < u r := by
        simpa only [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_gt (hu_pos r hr.le) hlt1 hq
      have hrn : 0 < r ^ n := pow_pos hr n
      nlinarith
    have hu_inc : StrictMonoOn (kwongRadialShot n q (u 0)) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (kwong_radialShot_continuousOn hq (u 0))
        fun r hr ↦ ?_
      rw [interior_Ici, mem_Ioi] at hr
      rw [(kwong_radialShot_hasDerivAt hq (u 0) hr).deriv]
      have hlt := hrn_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
      dsimp only at hlt
      rw [kwong_radialShotDeriv_zero hq (u 0), mul_zero] at hlt
      exact (mul_pos_iff.mp hlt).resolve_right
        (fun h ↦ not_lt_of_ge (pow_pos hr n).le h.1) |>.2
    have h1 := hu_inc (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
    rw [← (heq 0 le_rfl).1, ← (heq 1 zero_le_one).1] at h1
    linarith [hu_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one]
  have hnotN : u 0 ∉ kwongNset n q := by
    rintro ⟨_, r, hr, hneg⟩
    rw [← (heq r hr.le).1] at hneg
    linarith [hu_pos r hr.le]
  have hnotP : u 0 ∉ kwongPset n q := by
    rintro ⟨_, r, hr, hpos, _⟩
    obtain ⟨δ, hδpos, hR, _⟩ :=
      hasDerivAt_gt_of_pos (kwong_radialShot_hasDerivAt (n := n) hq (u 0) hr) hpos
    have hlt := hR (r + δ / 2) ⟨by linarith, by linarith⟩
    rw [← (heq r hr.le).1, ← (heq (r + δ / 2) (by linarith)).1] at hlt
    have hgt := hu_anti (mem_Ici.mpr hr.le) (mem_Ici.mpr (by linarith))
      (by linarith : r < r + δ / 2)
    linarith
  exact ⟨kwong_mem_Gset_of_not_mem hq hu0_gt1 hnotN hnotP, fun r hr ↦ (heq r hr).1⟩

/-- **Kwong's radial ODE uniqueness theorem** (Kwong 1989): in the energy-subcritical regime
$\frac{n + 1}{q + 1} > \frac{n - 1}{2}$, any two positive strictly decreasing $C^2$ solutions of
$u'' + \frac{n}{r} u' - u + u^q = 0$ on $(0, \infty)$ with $u'(0) = 0$ coincide on $[0, \infty)$. -/
theorem kwong_radialODE_unique {n : ℕ} {q : ℝ} (hq : 1 < q)
    (hc₀ : 0 < ((n : ℝ) + 1) / (q + 1) - ((n : ℝ) - 1) / 2)
    {u₁ u₂ : ℝ → ℝ}
    (hu₁_cd : ContDiff ℝ 2 u₁) (hu₁_pos : ∀ r : ℝ, 0 ≤ r → 0 < u₁ r)
    (hu₁_anti : StrictAntiOn u₁ (Ici 0)) (hu₁_d0 : deriv u₁ 0 = 0)
    (hu₁_ode : ∀ r : ℝ, 0 < r →
      deriv (deriv u₁) r + (n : ℝ) * deriv u₁ r / r - u₁ r + (u₁ r) ^ q = 0)
    (hu₂_cd : ContDiff ℝ 2 u₂) (hu₂_pos : ∀ r : ℝ, 0 ≤ r → 0 < u₂ r)
    (hu₂_anti : StrictAntiOn u₂ (Ici 0)) (hu₂_d0 : deriv u₂ 0 = 0)
    (hu₂_ode : ∀ r : ℝ, 0 < r →
      deriv (deriv u₂) r + (n : ℝ) * deriv u₂ r / r - u₂ r + (u₂ r) ^ q = 0) :
    ∀ r : ℝ, 0 ≤ r → u₁ r = u₂ r := by
  obtain ⟨hG₁, heq₁⟩ :=
    radial_sol_mem_Gset hq hu₁_cd hu₁_pos hu₁_anti hu₁_d0 hu₁_ode
  obtain ⟨hG₂, heq₂⟩ :=
    radial_sol_mem_Gset hq hu₂_cd hu₂_pos hu₂_anti hu₂_d0 hu₂_ode
  have h0 : u₁ 0 = u₂ 0 := kwong_Gset_subsingleton hq hc₀ hG₁ hG₂
  intro r hr
  rw [heq₁ r hr, heq₂ r hr, h0]

end KwongShooting
end TauCeti
end
end
