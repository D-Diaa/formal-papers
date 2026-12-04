module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Melas Bellman Polynomial and Inverse Function for the Dyadic Maximal Operator

This module defines the Melas Bellman polynomial $H_p(z) = p z^{p-1} - (p - 1) z^p$ for $p > 1$
and its inverse function $\omega_p : (-\infty, 1] \to [1, \infty)$ satisfying
$H_p(\omega_p(s)) = s$, together with their monotonicity, continuity, derivative, and asymptotic
properties.

## Main declarations

- `HarmonicAnalysis.melasBellmanPoly`: the function $H_p(z) = p z^{p-1} - (p - 1) z^p$.
- `HarmonicAnalysis.melasBellmanInv`: the inverse function $\omega_p : (-\infty, 1] \to [1, \infty)$
  of $H_p$ on $[1, \infty)$.
- `HarmonicAnalysis.hasDerivAt_melasBellmanPoly`, `HarmonicAnalysis.strictAntiOn_melasBellmanPoly`,
  `HarmonicAnalysis.tendsto_melasBellmanPoly_atTop`, `HarmonicAnalysis.bijOn_melasBellmanPoly`:
  calculus, bijection, and asymptotic API for $H_p$.
- `HarmonicAnalysis.melasBellmanPoly_melasBellmanInv`,
  `HarmonicAnalysis.melasBellmanInv_melasBellmanPoly`,
  `HarmonicAnalysis.strictAntiOn_melasBellmanInv`,
  `HarmonicAnalysis.continuousOn_melasBellmanInv`,
  `HarmonicAnalysis.hasDerivAt_melasBellmanInv`,
  `HarmonicAnalysis.tendsto_melasBellmanInv_atBot`: inversion, monotonicity, continuity,
  differentiability, and asymptotic API for $\omega_p$.
-/

public section

namespace HarmonicAnalysis

open Filter Set Topology

/-- The Melas Bellman polynomial $H_p(z) = p z^{p-1} - (p - 1) z^p$ associated with the sharp
$L^p$ Bellman function of the dyadic maximal operator. -/
@[expose] noncomputable def melasBellmanPoly (p z : ℝ) : ℝ :=
  p * z ^ (p - 1) - (p - 1) * z ^ p

lemma melasBellmanPoly_def (p z : ℝ) :
    melasBellmanPoly p z = p * z ^ (p - 1) - (p - 1) * z ^ p := rfl

@[simp]
lemma melasBellmanPoly_one (p : ℝ) : melasBellmanPoly p 1 = 1 := by
  simp [melasBellmanPoly_def]

lemma melasBellmanPoly_div {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    melasBellmanPoly p (p / (p - 1)) = 0 := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hdiv : p / (p - 1) ≠ 0 := div_ne_zero hp0 hsub
  have hpow : (p / (p - 1)) ^ p = (p / (p - 1)) ^ (p - 1) * (p / (p - 1)) := by
    rw [← Real.rpow_add_one hdiv, sub_add_cancel]
  rw [melasBellmanPoly_def, hpow]
  field_simp [hsub]
  ring

/-- Derivative of $H_p(z) = p z^{p-1} - (p - 1) z^p$ for $z > 0$:
$H_p'(z) = p (p - 1) z^{p - 2} (1 - z)$. -/
theorem hasDerivAt_melasBellmanPoly {p z : ℝ} (hz : 0 < z) :
    HasDerivAt (melasBellmanPoly p) (p * (p - 1) * z ^ (p - 2) * (1 - z)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1) * z ^ (p - 1 - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * z ^ (p - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hcomb : HasDerivAt (fun x : ℝ ↦ p * x ^ (p - 1) - (p - 1) * x ^ p)
      (p * ((p - 1) * z ^ (p - 1 - 1)) - (p - 1) * (p * z ^ (p - 1))) z :=
    (h1.const_mul p).sub (h2.const_mul (p - 1))
  have hEq : (fun x : ℝ ↦ p * x ^ (p - 1) - (p - 1) * x ^ p) = melasBellmanPoly p := by
    ext x
    exact (melasBellmanPoly_def p x).symm
  rw [hEq] at hcomb
  convert hcomb using 1
  have hz1 : z ^ (p - 1) = z ^ (p - 2) * z := by
    have : p - 1 = (p - 2) + 1 := by ring
    rw [this, Real.rpow_add hz, Real.rpow_one]
  have hp2 : p - 1 - 1 = p - 2 := by ring
  rw [hp2, hz1]
  ring

lemma continuousOn_melasBellmanPoly (p : ℝ) :
    ContinuousOn (melasBellmanPoly p) (Ioi 0) := fun _ hz ↦
  (hasDerivAt_melasBellmanPoly hz).continuousAt.continuousWithinAt

/-- For $p > 1$, $H_p$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_melasBellmanPoly {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (melasBellmanPoly p) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    ((continuousOn_melasBellmanPoly p).mono fun _ hz ↦ zero_lt_one.trans_le hz) fun z hz ↦ ?_
  rw [interior_Ici] at hz
  have hz0 : 0 < z := zero_lt_one.trans hz
  rw [(hasDerivAt_melasBellmanPoly hz0).deriv]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hzp : 0 < z ^ (p - 2) := Real.rpow_pos_of_pos hz0 _
  have h1z : 1 - z < 0 := sub_neg.mpr hz
  nlinarith [mul_pos (mul_pos hp0 hp1) hzp]

lemma melasBellmanPoly_lt_one {p z : ℝ} (hp : 1 < p) (hz : 1 < z) :
    melasBellmanPoly p z < 1 := by
  have h1 : (1 : ℝ) ∈ Ici (1 : ℝ) := le_rfl
  simpa using strictAntiOn_melasBellmanPoly hp h1 hz.le hz

/-- For $p > 1$, $\lim_{z \to +\infty} H_p(z) = -\infty$. -/
theorem tendsto_melasBellmanPoly_atTop {p : ℝ} (hp : 1 < p) :
    Tendsto (melasBellmanPoly p) atTop atBot := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hzneg : Tendsto (fun z : ℝ ↦ z ^ (-1 : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop zero_lt_one
  have hfac : Tendsto (fun z : ℝ ↦ p * z ^ (-1 : ℝ) - (p - 1)) atTop (nhds (-(p - 1))) := by
    simpa using (hzneg.const_mul p).sub_const (p - 1)
  have hzp : Tendsto (fun z : ℝ ↦ z ^ p) atTop atTop := tendsto_rpow_atTop hp0
  rw [tendsto_atBot]
  intro B
  let c := (p - 1) / 2
  have hc : 0 < c := half_pos hp1
  let M := max 1 (-B / c)
  have h1 : ∀ᶠ z in atTop, p * z ^ (-1 : ℝ) - (p - 1) < -c :=
    hfac.eventually (gt_mem_nhds (by dsimp [c]; linarith))
  have h2 : ∀ᶠ z in atTop, M < z ^ p := hzp.eventually (eventually_gt_atTop M)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h2] with z hz hfac' hzp'
  have hId : melasBellmanPoly p z = z ^ p * (p * z ^ (-1 : ℝ) - (p - 1)) := by
    rw [melasBellmanPoly_def]
    have hpow : z ^ (p - 1) = z ^ p * z ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hz]
      ring_nf
    rw [hpow]
    ring
  rw [hId]
  have hzp0 : 0 < z ^ p := Real.rpow_pos_of_pos hz p
  have hstep1 : z ^ p * (p * z ^ (-1 : ℝ) - (p - 1)) ≤ z ^ p * (-c) :=
    mul_le_mul_of_nonneg_left hfac'.le hzp0.le
  have hM : -B / c ≤ z ^ p := (le_max_right 1 (-B / c)).trans hzp'.le
  have hstep2 : z ^ p * (-c) ≤ (-B / c) * (-c) := by
    nlinarith
  have hstep3 : (-B / c) * (-c) = B := by
    field_simp [hc.ne']
  linarith

/-- Surjectivity of $H_p$ from $[1, \infty)$ onto $(-\infty, 1]$ for $p > 1$. -/
theorem exists_melasBellmanPoly_eq {p s : ℝ} (hp : 1 < p) (hs : s ≤ 1) :
    ∃ z ≥ 1, melasBellmanPoly p z = s := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_melasBellmanPoly_atTop hp).eventually (Filter.eventually_le_atBot s))
  let b := max 1 M
  have hb1 : 1 ≤ b := le_max_left 1 M
  have hbs : melasBellmanPoly p b ≤ s := hM b (le_max_right 1 M)
  have hcont : ContinuousOn (melasBellmanPoly p) (Icc 1 b) :=
    (continuousOn_melasBellmanPoly p).mono fun _ hz ↦ zero_lt_one.trans_le hz.1
  have hmem : s ∈ Icc (melasBellmanPoly p b) (melasBellmanPoly p 1) := by
    rw [melasBellmanPoly_one]
    exact ⟨hbs, hs⟩
  obtain ⟨z, hzIcc, hzeq⟩ := intermediate_value_Icc' hb1 hcont hmem
  exact ⟨z, hzIcc.1, hzeq⟩

/-- For $p > 1$, $H_p$ maps $[1, \infty)$ bijectively onto $(-\infty, 1]$. -/
theorem bijOn_melasBellmanPoly {p : ℝ} (hp : 1 < p) :
    BijOn (melasBellmanPoly p) (Ici 1) (Iic 1) := by
  refine ⟨fun z hz ↦ ?_, (strictAntiOn_melasBellmanPoly hp).injOn, fun s hs ↦ ?_⟩
  · have hz' : 1 ≤ z := hz
    rw [mem_Iic]
    rcases eq_or_lt_of_le hz' with rfl | hlt
    · simp
    · exact (melasBellmanPoly_lt_one hp hlt).le
  · obtain ⟨z, hz, hzeq⟩ := exists_melasBellmanPoly_eq hp hs
    exact ⟨z, hz, hzeq⟩

/-- The inverse function $\omega_p : (-\infty, 1] \to [1, \infty)$ of the Melas Bellman
polynomial $H_p(z) = p z^{p-1} - (p - 1) z^p$ on $[1, \infty)$, returning $1$ outside
$1 < p \wedge s \le 1$. -/
noncomputable def melasBellmanInv (p s : ℝ) : ℝ := by
  classical
  exact if h : 1 < p ∧ s ≤ 1 then
    Classical.choose (exists_melasBellmanPoly_eq h.1 h.2)
  else 1

lemma one_le_melasBellmanInv {p s : ℝ} (hp : 1 < p) (hs : s ≤ 1) :
    1 ≤ melasBellmanInv p s := by
  classical
  simp only [melasBellmanInv]
  split_ifs with h
  · exact (Classical.choose_spec (exists_melasBellmanPoly_eq h.1 h.2)).1
  · exact False.elim (h ⟨hp, hs⟩)

@[simp]
lemma melasBellmanPoly_melasBellmanInv {p s : ℝ} (hp : 1 < p) (hs : s ≤ 1) :
    melasBellmanPoly p (melasBellmanInv p s) = s := by
  classical
  simp only [melasBellmanInv]
  split_ifs with h
  · exact (Classical.choose_spec (exists_melasBellmanPoly_eq h.1 h.2)).2
  · exact False.elim (h ⟨hp, hs⟩)

lemma melasBellmanInv_melasBellmanPoly {p z : ℝ} (hp : 1 < p) (hz : 1 ≤ z) :
    melasBellmanInv p (melasBellmanPoly p z) = z := by
  have hs : melasBellmanPoly p z ≤ 1 := by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp
    · exact (melasBellmanPoly_lt_one hp hlt).le
  exact (strictAntiOn_melasBellmanPoly hp).injOn
    (one_le_melasBellmanInv hp hs) hz (melasBellmanPoly_melasBellmanInv hp hs)

@[simp]
lemma melasBellmanInv_one {p : ℝ} (hp : 1 < p) : melasBellmanInv p 1 = 1 := by
  simpa using melasBellmanInv_melasBellmanPoly hp le_rfl

@[simp]
lemma melasBellmanInv_zero {p : ℝ} (hp : 1 < p) : melasBellmanInv p 0 = p / (p - 1) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hge : 1 ≤ p / (p - 1) := (one_le_div hp1).mpr (by linarith)
  simpa [melasBellmanPoly_div hp0 hp.ne'] using melasBellmanInv_melasBellmanPoly hp hge

lemma one_lt_melasBellmanInv {p s : ℝ} (hp : 1 < p) (hs : s < 1) :
    1 < melasBellmanInv p s := by
  refine lt_of_le_of_ne (one_le_melasBellmanInv hp hs.le) fun h ↦ ?_
  have hpoly := melasBellmanPoly_melasBellmanInv hp hs.le
  rw [← h, melasBellmanPoly_one] at hpoly
  linarith

lemma melasBellmanInv_lt_div {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    melasBellmanInv p s < p / (p - 1) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hge : 1 ≤ p / (p - 1) := (one_le_div hp1).mpr (by linarith)
  refine ((strictAntiOn_melasBellmanPoly hp).lt_iff_gt
    hge (one_le_melasBellmanInv hp hs1)).mp ?_
  rw [melasBellmanPoly_melasBellmanInv hp hs1, melasBellmanPoly_div hp0 hp.ne']
  exact hs0

lemma div_lt_melasBellmanInv {p s : ℝ} (hp : 1 < p) (hs0 : s < 0) :
    p / (p - 1) < melasBellmanInv p s := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hge : 1 ≤ p / (p - 1) := (one_le_div hp1).mpr (by linarith)
  have hs1 : s ≤ 1 := hs0.le.trans zero_le_one
  refine ((strictAntiOn_melasBellmanPoly hp).lt_iff_gt
    (one_le_melasBellmanInv hp hs1) hge).mp ?_
  rw [melasBellmanPoly_melasBellmanInv hp hs1, melasBellmanPoly_div hp0 hp.ne']
  exact hs0

/-- For $p > 1$, $\omega_p$ is strictly decreasing on $(-\infty, 1]$. -/
theorem strictAntiOn_melasBellmanInv {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (melasBellmanInv p) (Iic 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  refine ((strictAntiOn_melasBellmanPoly hp).lt_iff_gt
    (one_le_melasBellmanInv hp hs₁) (one_le_melasBellmanInv hp hs₂)).mp ?_
  rw [melasBellmanPoly_melasBellmanInv hp hs₁, melasBellmanPoly_melasBellmanInv hp hs₂]
  exact hlt

/-- Continuity of $\omega_p$ on $(-\infty, 1]$. -/
theorem continuousOn_melasBellmanInv {p : ℝ} (hp : 1 < p) :
    ContinuousOn (melasBellmanInv p) (Iic 1) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hs with rfl | hlt
  · let b := 1 + ε
    have hb1 : 1 < b := lt_add_of_pos_right 1 hε
    have hHb : melasBellmanPoly p b < 1 := melasBellmanPoly_lt_one hp hb1
    refine ⟨1 - melasBellmanPoly p b, sub_pos.mpr hHb, fun y hy1 hyDist ↦ ?_⟩
    rw [Real.dist_eq] at hyDist ⊢
    have hlow : melasBellmanPoly p b < y := by
      linarith [(abs_lt.mp hyDist).1]
    have hy1' : y ≤ 1 := hy1
    have hwge : 1 ≤ melasBellmanInv p y := one_le_melasBellmanInv hp hy1'
    have hwlt : melasBellmanInv p y < b :=
      ((strictAntiOn_melasBellmanPoly hp).lt_iff_gt hb1.le hwge).mp
        (by rw [melasBellmanPoly_melasBellmanInv hp hy1']; exact hlow)
    rw [melasBellmanInv_one hp, abs_of_nonneg (sub_nonneg.mpr hwge)]
    dsimp [b] at hwlt
    linarith
  · let z₀ := melasBellmanInv p s
    have hz₀ : 1 < z₀ := one_lt_melasBellmanInv hp hlt
    let a := max 1 (z₀ - ε / 2)
    let b := z₀ + ε / 2
    have ha1 : 1 ≤ a := le_max_left 1 _
    have haz₀ : a < z₀ := max_lt hz₀ (sub_lt_self z₀ (half_pos hε))
    have hz₀b : z₀ < b := lt_add_of_pos_right z₀ (half_pos hε)
    have hHb : melasBellmanPoly p b < s := by
      have h := strictAntiOn_melasBellmanPoly hp hz₀.le (hz₀.le.trans hz₀b.le) hz₀b
      rwa [melasBellmanPoly_melasBellmanInv hp hlt.le] at h
    have hsHa : s < melasBellmanPoly p a := by
      have h := strictAntiOn_melasBellmanPoly hp ha1 hz₀.le haz₀
      rwa [melasBellmanPoly_melasBellmanInv hp hlt.le] at h
    let δ := min (s - melasBellmanPoly p b) (melasBellmanPoly p a - s)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hHb) (sub_pos.mpr hsHa)
    refine ⟨δ, hδ, fun y hy1 hyDist ↦ ?_⟩
    rw [Real.dist_eq] at hyDist ⊢
    have hy1' : y ≤ 1 := hy1
    have hlow : melasBellmanPoly p b < y := by
      have h1 : -δ < y - s := (abs_lt.mp hyDist).1
      have h2 : δ ≤ s - melasBellmanPoly p b := min_le_left _ _
      linarith
    have hhigh : y < melasBellmanPoly p a := by
      have h1 : y - s < δ := (abs_lt.mp hyDist).2
      have h2 : δ ≤ melasBellmanPoly p a - s := min_le_right _ _
      linarith
    have hwy1 : 1 ≤ melasBellmanInv p y := one_le_melasBellmanInv hp hy1'
    have hwyb : melasBellmanInv p y < b :=
      ((strictAntiOn_melasBellmanPoly hp).lt_iff_gt (hz₀.le.trans hz₀b.le) hwy1).mp
        (by rw [melasBellmanPoly_melasBellmanInv hp hy1']; exact hlow)
    have hawy : a < melasBellmanInv p y :=
      ((strictAntiOn_melasBellmanPoly hp).lt_iff_gt hwy1 ha1).mp
        (by rw [melasBellmanPoly_melasBellmanInv hp hy1']; exact hhigh)
    rw [abs_lt]
    have ha_ge : melasBellmanInv p s - ε / 2 ≤ a := le_max_right 1 _
    have hb_eq : b = melasBellmanInv p s + ε / 2 := rfl
    constructor
    · linarith
    · linarith

/-- Derivative of $\omega_p(s)$ for $s < 1$:
$\omega_p'(s) = \frac{1}{p (p - 1) \omega_p(s)^{p - 2} (1 - \omega_p(s))}$. -/
theorem hasDerivAt_melasBellmanInv {p s : ℝ} (hp : 1 < p) (hs : s < 1) :
    HasDerivAt (melasBellmanInv p)
      (1 / (p * (p - 1) * melasBellmanInv p s ^ (p - 2) * (1 - melasBellmanInv p s))) s := by
  have hw1 : 1 < melasBellmanInv p s := one_lt_melasBellmanInv hp hs
  have hw0 : 0 < melasBellmanInv p s := zero_lt_one.trans hw1
  have hcont : ContinuousAt (melasBellmanInv p) s :=
    (continuousOn_melasBellmanInv hp s hs.le).continuousAt (Iic_mem_nhds hs)
  have hpoly : HasDerivAt (melasBellmanPoly p)
      (p * (p - 1) * melasBellmanInv p s ^ (p - 2) * (1 - melasBellmanInv p s))
      (melasBellmanInv p s) :=
    hasDerivAt_melasBellmanPoly hw0
  have hne : p * (p - 1) * melasBellmanInv p s ^ (p - 2) * (1 - melasBellmanInv p s) ≠ 0 := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hwp : 0 < melasBellmanInv p s ^ (p - 2) := Real.rpow_pos_of_pos hw0 _
    have h1w : 1 - melasBellmanInv p s < 0 := sub_neg.mpr hw1
    nlinarith [mul_pos (mul_pos hp0 hp1) hwp]
  have hinv : ∀ᶠ y in 𝓝 s, melasBellmanPoly p (melasBellmanInv p y) = y := by
    filter_upwards [Iic_mem_nhds hs] with y hy
    exact melasBellmanPoly_melasBellmanInv hp hy
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse hcont hpoly hne hinv

/-- For $p > 1$, $\lim_{s \to -\infty} \omega_p(s) = +\infty$. -/
theorem tendsto_melasBellmanInv_atBot {p : ℝ} (hp : 1 < p) :
    Tendsto (melasBellmanInv p) atBot atTop := by
  rw [tendsto_atTop]
  intro B
  let M := max 1 B
  have hM1 : 1 ≤ M := le_max_left 1 B
  filter_upwards [eventually_lt_atBot (min 0 (melasBellmanPoly p M))] with s hs
  have hs0 : s < 0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsM : s < melasBellmanPoly p M := lt_of_lt_of_le hs (min_le_right _ _)
  have hs1 : s ≤ 1 := hs0.le.trans zero_le_one
  have hlt : M < melasBellmanInv p s :=
    ((strictAntiOn_melasBellmanPoly hp).lt_iff_gt (one_le_melasBellmanInv hp hs1) hM1).mp
      (by rw [melasBellmanPoly_melasBellmanInv hp hs1]; exact hsM)
  exact (le_max_right 1 B).trans hlt.le

lemma tendsto_melasBellmanInv_nhdsLT_one {p : ℝ} (hp : 1 < p) :
    Tendsto (melasBellmanInv p) (𝓝[<] 1) (𝓝 1) := by
  have hcont := ((continuousOn_melasBellmanInv hp 1 le_rfl).mono Iio_subset_Iic_self).tendsto
  simpa [melasBellmanInv_one hp] using hcont

lemma tendsto_melasBellmanInv_nhds_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (melasBellmanInv p) (𝓝 0) (𝓝 (p / (p - 1))) := by
  have hcont := ((continuousOn_melasBellmanInv hp 0 zero_le_one).continuousAt
    (Iic_mem_nhds zero_lt_one)).tendsto
  simpa [melasBellmanInv_zero hp] using hcont

end HarmonicAnalysis
