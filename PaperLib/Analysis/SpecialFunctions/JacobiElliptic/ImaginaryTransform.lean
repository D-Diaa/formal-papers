module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ComplexDeriv
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Landen

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Quarter-Period Shifts and Jacobi's Imaginary Transformation

For a real elliptic modulus `k : ℝ`, this module establishes:

1. `JacobiElliptic.complexJacobiDn_ne_zero_of_abs_im_lt`: nonvanishing of `complexJacobiDn k z` on
   the horizontal strip `{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`.
2. `JacobiElliptic.complexJacobiSn_sub_legendreK`, `JacobiElliptic.complexJacobiCn_sub_legendreK`,
   `JacobiElliptic.complexJacobiDn_sub_legendreK`: the real quarter-period shift formulas at
   `z - legendreK k` on the horizontal strip for `0 < k < 1`.
3. `JacobiElliptic.complexJacobiSn_I_mul`, `JacobiElliptic.complexJacobiCn_I_mul`,
   `JacobiElliptic.complexJacobiDn_I_mul`: Jacobi's imaginary transformation on the open
   rectangle `{z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k}`.
4. `JacobiElliptic.complexJacobiSn_I_mul_add_legendreK_compl`,
   `JacobiElliptic.complexJacobiCn_I_mul_add_legendreK_compl`,
   `JacobiElliptic.complexJacobiDn_I_mul_add_legendreK_compl`: the shifted imaginary transformation
   at `Complex.I * z + legendreK (complementaryModulus k)`.

## Source correspondence

- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§22.34, 22.41 (quarter-period shifts and Jacobi's imaginary transformation).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace JacobiElliptic

open TauCeti TauCeti.Real

/-! ### Private analytic-continuation and Gronwall helpers -/

private lemma frequently_nhdsNE_zero_of_eqOn_real {f g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → f (x : ℂ) = g (x : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
  let seq : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have htend0 : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [seq, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp h1
  have hne : ∀ n : ℕ, seq n ≠ 0 := fun n ↦ by
    dsimp [seq]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have htendNE : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨htend0, Eventually.of_forall hne⟩
  have hev : ∀ᶠ n in atTop, f (seq n) = g (seq n) := by
    filter_upwards [htend0.eventually (hU.mem_nhds h0)] with n hn
    exact hreal _ hn
  exact htendNE.frequently hev.frequently

private lemma hasDerivAt_re_of_complex {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (f s).re) v.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_im_of_complex {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (f s).im) v.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma gronwall_jacobi_diff {R c m : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hm : 0 < m)
    {s₁ c₁ d₁ s₂ c₂ d₂ : ℝ → ℝ}
    (hs0 : s₁ 0 = s₂ 0) (hc0 : c₁ 0 = c₂ 0) (hd0 : d₁ 0 = d₂ 0)
    (hds₁ : ∀ t ∈ Icc (-R) R, HasDerivAt s₁ (c * c₁ t * d₁ t) t)
    (hdc₁ : ∀ t ∈ Icc (-R) R, HasDerivAt c₁ (c * s₁ t * d₁ t) t)
    (hdd₁ : ∀ t ∈ Icc (-R) R, HasDerivAt d₁ (c * m * s₁ t * c₁ t) t)
    (hds₂ : ∀ t ∈ Icc (-R) R, HasDerivAt s₂ (c * c₂ t * d₂ t) t)
    (hdc₂ : ∀ t ∈ Icc (-R) R, HasDerivAt c₂ (c * s₂ t * d₂ t) t)
    (hdd₂ : ∀ t ∈ Icc (-R) R, HasDerivAt d₂ (c * m * s₂ t * c₂ t) t) :
    ∀ t ∈ Icc (-R) R, s₁ t = s₂ t ∧ c₁ t = c₂ t ∧ d₁ t = d₂ t := by
  let u : ℝ → ℝ := fun t ↦ s₁ t - s₂ t
  let v : ℝ → ℝ := fun t ↦ c₁ t - c₂ t
  let w : ℝ → ℝ := fun t ↦ d₁ t - d₂ t
  let E : ℝ → ℝ := fun t ↦ u t ^ 2 + v t ^ 2 + w t ^ 2
  have hE0 : E 0 = 0 := by simp [E, u, v, w, hs0, hc0, hd0]
  have hdE : ∀ t ∈ Icc (-R) R, HasDerivAt E
      (2 * (c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
        c * (1 + m) * s₂ t * (v t * w t))) t := by
    intro t ht
    have h1 := (((hds₁ t ht).sub (hds₂ t ht)).pow 2).add
      (((hdc₁ t ht).sub (hdc₂ t ht)).pow 2) |>.add
      (((hdd₁ t ht).sub (hdd₂ t ht)).pow 2)
    refine h1.congr_deriv ?_
    simp only [Pi.sub_apply, Nat.cast_ofNat]
    dsimp only [E, u, v, w]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ |c₁ t| + |d₁ t| + |d₂ t| + |s₂ t|) (Icc (-R) R) :=
    ((((ContinuousOn.abs fun t ht ↦ (hdc₁ t ht).continuousAt.continuousWithinAt).add
      (ContinuousOn.abs fun t ht ↦ (hdd₁ t ht).continuousAt.continuousWithinAt)).add
      (ContinuousOn.abs fun t ht ↦ (hdd₂ t ht).continuousAt.continuousWithinAt)).add
      (ContinuousOn.abs fun t ht ↦ (hds₂ t ht).continuousAt.continuousWithinAt))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hcont
  let M : ℝ := 12 * (c * (1 + m) * (|B| + 1)) + 1
  have hM : 0 < M := by positivity
  have hE_nonneg : ∀ t : ℝ, 0 ≤ E t := fun t ↦ by dsimp [E]; positivity
  have hbound : ∀ t ∈ Icc (-R) R,
      2 * |c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
        c * (1 + m) * s₂ t * (v t * w t)| ≤ M * E t := by
    intro t ht
    have hBt : |c₁ t| + |d₁ t| + |d₂ t| + |s₂ t| ≤ |B| + 1 := by
      have h1 := hB t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self B]
    have hc₁_b : |c₁ t| ≤ |B| + 1 := by
      linarith [abs_nonneg (d₁ t), abs_nonneg (d₂ t), abs_nonneg (s₂ t)]
    have hd₁_b : |d₁ t| ≤ |B| + 1 := by
      linarith [abs_nonneg (c₁ t), abs_nonneg (d₂ t), abs_nonneg (s₂ t)]
    have hd₂_b : |d₂ t| ≤ |B| + 1 := by
      linarith [abs_nonneg (c₁ t), abs_nonneg (d₁ t), abs_nonneg (s₂ t)]
    have hs₂_b : |s₂ t| ≤ |B| + 1 := by
      linarith [abs_nonneg (c₁ t), abs_nonneg (d₁ t), abs_nonneg (d₂ t)]
    have huv : |u t * v t| ≤ E t := by
      rw [abs_mul]; dsimp [E]
      nlinarith [sq_abs (u t), sq_abs (v t), sq_nonneg (|u t| - |v t|), sq_nonneg (w t)]
    have huw : |u t * w t| ≤ E t := by
      rw [abs_mul]; dsimp [E]
      nlinarith [sq_abs (u t), sq_abs (w t), sq_nonneg (|u t| - |w t|), sq_nonneg (v t)]
    have hvw : |v t * w t| ≤ E t := by
      rw [abs_mul]; dsimp [E]
      nlinarith [sq_abs (v t), sq_abs (w t), sq_nonneg (|v t| - |w t|), sq_nonneg (u t)]
    have hd12 : |d₁ t + d₂ t| ≤ 2 * (1 + m) * (|B| + 1) := by
      calc |d₁ t + d₂ t| ≤ |d₁ t| + |d₂ t| := abs_add_le _ _
        _ ≤ 2 * (|B| + 1) := by linarith
        _ ≤ 2 * (1 + m) * (|B| + 1) := by nlinarith [abs_nonneg B]
    have hstep : |c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
        c * (1 + m) * s₂ t * (v t * w t)| ≤ 4 * (c * (1 + m) * (|B| + 1)) * E t := by
      have h1m : 0 ≤ 1 + m := by linarith
      calc |c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
              c * (1 + m) * s₂ t * (v t * w t)|
          ≤ |c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t)| +
              |c * (1 + m) * s₂ t * (v t * w t)| := abs_add_le _ _
        _ ≤ |c * (d₁ t + d₂ t) * (u t * v t)| + |c * (1 + m) * c₁ t * (u t * w t)| +
              |c * (1 + m) * s₂ t * (v t * w t)| := by
              linarith [abs_add_le (c * (d₁ t + d₂ t) * (u t * v t))
                (c * (1 + m) * c₁ t * (u t * w t))]
        _ = c * |d₁ t + d₂ t| * |u t * v t| + c * (1 + m) * |c₁ t| * |u t * w t| +
              c * (1 + m) * |s₂ t| * |v t * w t| := by
              simp only [abs_mul, abs_of_pos hc, abs_of_nonneg h1m]
        _ ≤ c * (2 * (1 + m) * (|B| + 1)) * E t + c * (1 + m) * (|B| + 1) * E t +
              c * (1 + m) * (|B| + 1) * E t := by gcongr
        _ = 4 * (c * (1 + m) * (|B| + 1)) * E t := by ring
    dsimp [M]; nlinarith [hE_nonneg t]
  have hright : ∀ x ∈ Icc (-R) R, 0 ≤ x → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (-M * t)
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt F
        ((2 * (c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
          c * (1 + m) * s₂ t * (v t * w t)) - M * E t) * Real.exp (-M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul (-M) |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_anti : AntitoneOn F (Icc (0 : ℝ) x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := le_abs_self
        (c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
          c * (1 + m) * s₂ t * (v t * w t))
      linarith
    have hFx := hF_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  have hleft : ∀ x ∈ Icc (-R) R, x ≤ 0 → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (M * t)
    have hF_deriv : ∀ t ∈ Icc x (0 : ℝ), HasDerivAt F
        ((2 * (c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
          c * (1 + m) * s₂ t * (v t * w t)) + M * E t) * Real.exp (M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul M |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_mono : MonotoneOn F (Icc x (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := neg_abs_le
        (c * (d₁ t + d₂ t) * (u t * v t) + c * (1 + m) * c₁ t * (u t * w t) +
          c * (1 + m) * s₂ t * (v t * w t))
      linarith
    have hFx := hF_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  intro t ht
  have hEt : E t = 0 := by
    rcases le_total 0 t with ht0 | ht0
    · exact hright t ht ht0
    · exact hleft t ht ht0
  have hu2 : u t ^ 2 = 0 := by
    have h0 : u t ^ 2 + v t ^ 2 + w t ^ 2 = 0 := hEt
    linarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  have hv2 : v t ^ 2 = 0 := by
    have h0 : u t ^ 2 + v t ^ 2 + w t ^ 2 = 0 := hEt
    linarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  have hw2 : w t ^ 2 = 0 := by
    have h0 : u t ^ 2 + v t ^ 2 + w t ^ 2 = 0 := hEt
    linarith [sq_nonneg (u t), sq_nonneg (v t), sq_nonneg (w t)]
  exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 hu2), sub_eq_zero.1 (sq_eq_zero_iff.1 hv2),
    sub_eq_zero.1 (sq_eq_zero_iff.1 hw2)⟩

private lemma gronwall_jacobi_imag_zero {R m : ℝ} (hR : 0 ≤ R) (hm : 0 < m)
    {u₁ c₁ d₁ s₁ v₁ w₁ : ℝ → ℝ}
    (hs0 : s₁ 0 = 0) (hv0 : v₁ 0 = 0) (hw0 : w₁ 0 = 0)
    (hu_cont : ContinuousOn u₁ (Icc (-R) R))
    (hc_cont : ContinuousOn c₁ (Icc (-R) R))
    (hd_cont : ContinuousOn d₁ (Icc (-R) R))
    (hds : ∀ t ∈ Icc (-R) R, HasDerivAt s₁ (-(v₁ t * d₁ t + c₁ t * w₁ t)) t)
    (hdv : ∀ t ∈ Icc (-R) R, HasDerivAt v₁ (-s₁ t * d₁ t + u₁ t * w₁ t) t)
    (hdw : ∀ t ∈ Icc (-R) R, HasDerivAt w₁ (-m * s₁ t * c₁ t + m * u₁ t * v₁ t) t) :
    ∀ t ∈ Icc (-R) R, s₁ t = 0 ∧ v₁ t = 0 ∧ w₁ t = 0 := by
  let E : ℝ → ℝ := fun t ↦ s₁ t ^ 2 + v₁ t ^ 2 + w₁ t ^ 2
  have hE0 : E 0 = 0 := by simp [E, hs0, hv0, hw0]
  have hdE : ∀ t ∈ Icc (-R) R, HasDerivAt E
      (2 * (-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
        (1 + m) * u₁ t * (v₁ t * w₁ t))) t := by
    intro t ht
    have h1 := (((hds t ht).pow 2).add ((hdv t ht).pow 2)).add ((hdw t ht).pow 2)
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ |u₁ t| + |c₁ t| + |d₁ t|) (Icc (-R) R) :=
    ((ContinuousOn.abs hu_cont).add (ContinuousOn.abs hc_cont)).add (ContinuousOn.abs hd_cont)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hcont
  let M : ℝ := 8 * ((1 + m) * (|B| + 1)) + 1
  have hM : 0 < M := by positivity
  have hE_nonneg : ∀ t : ℝ, 0 ≤ E t := fun t ↦ by dsimp [E]; positivity
  have hbound : ∀ t ∈ Icc (-R) R,
      2 * |-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
        (1 + m) * u₁ t * (v₁ t * w₁ t)| ≤ M * E t := by
    intro t ht
    have hBt : |u₁ t| + |c₁ t| + |d₁ t| ≤ |B| + 1 := by
      have h1 := hB t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self B]
    have hu_b : |u₁ t| ≤ |B| + 1 := by linarith [abs_nonneg (c₁ t), abs_nonneg (d₁ t)]
    have hc_b : |c₁ t| ≤ |B| + 1 := by linarith [abs_nonneg (u₁ t), abs_nonneg (d₁ t)]
    have hd_b : |d₁ t| ≤ |B| + 1 := by linarith [abs_nonneg (u₁ t), abs_nonneg (c₁ t)]
    have hsv : |s₁ t * v₁ t| ≤ E t := by
      rw [abs_mul]; dsimp [E]
      nlinarith [sq_abs (s₁ t), sq_abs (v₁ t), sq_nonneg (|s₁ t| - |v₁ t|), sq_nonneg (w₁ t)]
    have hsw : |s₁ t * w₁ t| ≤ E t := by
      rw [abs_mul]; dsimp [E]
      nlinarith [sq_abs (s₁ t), sq_abs (w₁ t), sq_nonneg (|s₁ t| - |w₁ t|), sq_nonneg (v₁ t)]
    have hvw : |v₁ t * w₁ t| ≤ E t := by
      rw [abs_mul]; dsimp [E]
      nlinarith [sq_abs (v₁ t), sq_abs (w₁ t), sq_nonneg (|v₁ t| - |w₁ t|), sq_nonneg (s₁ t)]
    have h1m_pos : 0 ≤ 1 + m := by linarith
    have h2_le : (2 : ℝ) ≤ 2 * (1 + m) := by linarith
    have htri1 : |-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t)| ≤
        |-2 * d₁ t * (s₁ t * v₁ t)| + |(1 + m) * c₁ t * (s₁ t * w₁ t)| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hstep : |-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
        (1 + m) * u₁ t * (v₁ t * w₁ t)| ≤ 4 * ((1 + m) * (|B| + 1)) * E t := by
      calc |-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
              (1 + m) * u₁ t * (v₁ t * w₁ t)|
          ≤ |-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t)| +
              |(1 + m) * u₁ t * (v₁ t * w₁ t)| := abs_add_le _ _
        _ ≤ |-2 * d₁ t * (s₁ t * v₁ t)| + |(1 + m) * c₁ t * (s₁ t * w₁ t)| +
              |(1 + m) * u₁ t * (v₁ t * w₁ t)| := by gcongr
        _ = 2 * |d₁ t| * |s₁ t * v₁ t| + (1 + m) * |c₁ t| * |s₁ t * w₁ t| +
              (1 + m) * |u₁ t| * |v₁ t * w₁ t| := by
            simp only [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2),
              abs_of_nonneg h1m_pos]
        _ ≤ 2 * (1 + m) * (|B| + 1) * E t + (1 + m) * (|B| + 1) * E t +
              (1 + m) * (|B| + 1) * E t := by gcongr
        _ = 4 * ((1 + m) * (|B| + 1)) * E t := by ring
    dsimp [M]; nlinarith [hE_nonneg t]
  have hright : ∀ x ∈ Icc (-R) R, 0 ≤ x → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (-M * t)
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt F
        ((2 * (-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
          (1 + m) * u₁ t * (v₁ t * w₁ t)) - M * E t) * Real.exp (-M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul (-M) |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_anti : AntitoneOn F (Icc (0 : ℝ) x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out ⟨by linarith, hR⟩ hx (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := le_abs_self
        (-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
          (1 + m) * u₁ t * (v₁ t * w₁ t))
      linarith
    have hFx := hF_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  have hleft : ∀ x ∈ Icc (-R) R, x ≤ 0 → E x = 0 := by
    intro x hx hx0
    let F : ℝ → ℝ := fun t ↦ E t * Real.exp (M * t)
    have hF_deriv : ∀ t ∈ Icc x (0 : ℝ), HasDerivAt F
        ((2 * (-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
          (1 + m) * u₁ t * (v₁ t * w₁ t)) + M * E t) * Real.exp (M * t)) t := by
      intro t ht
      have htI : t ∈ Icc (-R) R := (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ ht
      refine ((hdE t htI).mul ((hasDerivAt_id t).const_mul M |>.exp)).congr_deriv ?_
      simp only [id_eq]; ring
    have hF_mono : MonotoneOn F (Icc x (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have htI : t ∈ Icc (-R) R :=
        (convex_Icc (-R) R).ordConnected.out hx ⟨by linarith, hR⟩ (interior_subset ht)
      rw [(hF_deriv t (interior_subset ht)).deriv]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      have hb := hbound t htI
      have h1 := neg_abs_le
        (-2 * d₁ t * (s₁ t * v₁ t) - (1 + m) * c₁ t * (s₁ t * w₁ t) +
          (1 + m) * u₁ t * (v₁ t * w₁ t))
      linarith
    have hFx := hF_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [F, hE0, zero_mul] at hFx
    exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hE_nonneg x)
  intro t ht
  have hEt : E t = 0 := by
    rcases le_total 0 t with ht0 | ht0
    · exact hright t ht ht0
    · exact hleft t ht ht0
  have hs2 : s₁ t ^ 2 = 0 := by
    have h0 : s₁ t ^ 2 + v₁ t ^ 2 + w₁ t ^ 2 = 0 := hEt
    linarith [sq_nonneg (s₁ t), sq_nonneg (v₁ t), sq_nonneg (w₁ t)]
  have hv2 : v₁ t ^ 2 = 0 := by
    have h0 : s₁ t ^ 2 + v₁ t ^ 2 + w₁ t ^ 2 = 0 := hEt
    linarith [sq_nonneg (s₁ t), sq_nonneg (v₁ t), sq_nonneg (w₁ t)]
  have hw2 : w₁ t ^ 2 = 0 := by
    have h0 : s₁ t ^ 2 + v₁ t ^ 2 + w₁ t ^ 2 = 0 := hEt
    linarith [sq_nonneg (s₁ t), sq_nonneg (v₁ t), sq_nonneg (w₁ t)]
  exact ⟨sq_eq_zero_iff.1 hs2, sq_eq_zero_iff.1 hv2, sq_eq_zero_iff.1 hw2⟩

/-! ### Nonvanishing of `complexJacobiDn` on the horizontal strip -/

private lemma qTheta_nome_mul_ne_zero {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus m)) (ε : ℂ) (hε : ‖ε‖ = 1) :
    let q : ℝ := ellipticNome m
    let s : ℂ := (q : ℂ) ^ 2
    let w : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (legendreK m : ℂ))
    qTheta s (ε * (q : ℂ) * w) ≠ 0 := by
  intro q s w
  have hq0 : 0 < q := ellipticNome_pos m
  have hq1 : q < 1 := ellipticNome_lt_one hm0 hm1
  have hs_norm : ‖s‖ < 1 := by
    dsimp [s]; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact pow_lt_one₀ hq0.le hq1 two_ne_zero
  have hK_pos : 0 < legendreK m := legendreK_pos (by nlinarith)
  have hre_arg : (Complex.I * (Real.pi : ℂ) * z / (legendreK m : ℂ)).re =
      -Real.pi * z.im / legendreK m := by
    have h1 : Complex.I * (Real.pi : ℂ) * z / (legendreK m : ℂ) =
        ((Real.pi / legendreK m : ℝ) : ℂ) * (Complex.I * z) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]; simp; ring
  have hw_norm : ‖w‖ = Real.exp (-Real.pi * z.im / legendreK m) := by
    dsimp [w]; rw [Complex.norm_exp, hre_arg]
  have harg_bounds : -Real.pi * legendreK (complementaryModulus m) / legendreK m <
      -Real.pi * z.im / legendreK m ∧
      -Real.pi * z.im / legendreK m <
      Real.pi * legendreK (complementaryModulus m) / legendreK m := by
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    constructor
    · exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hK_pos
    · exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hK_pos
  have hw_gt : q < ‖w‖ := by
    rw [hw_norm]; dsimp [q]; rw [ellipticNome_def]
    exact Real.exp_lt_exp.2 harg_bounds.1
  have hw_lt : ‖w‖ < q⁻¹ := by
    rw [hw_norm]; dsimp [q]; rw [ellipticNome_def, ← Real.exp_neg]
    refine Real.exp_lt_exp.2 ?_
    have h1 : -(-Real.pi * legendreK (complementaryModulus m) / legendreK m) =
        Real.pi * legendreK (complementaryModulus m) / legendreK m := by ring
    linarith [harg_bounds.1, h1]
  have hprod_norm : ‖ε * (q : ℂ) * w‖ = q * ‖w‖ := by
    rw [norm_mul, norm_mul, hε, one_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hprod_gt : q ^ 2 < ‖ε * (q : ℂ) * w‖ := by rw [hprod_norm]; nlinarith
  have hprod_lt : ‖ε * (q : ℂ) * w‖ < 1 := by
    rw [hprod_norm]; calc q * ‖w‖ < q * q⁻¹ := mul_lt_mul_of_pos_left hw_lt hq0
      _ = 1 := mul_inv_cancel₀ hq0.ne'
  refine qTheta_ne_zero hs_norm fun n hn ↦ ?_
  have hsn : ‖s ^ n‖ = q ^ ((2 : ℤ) * n) := by
    dsimp [s]; rw [norm_zpow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
      ← zpow_natCast, ← zpow_mul]
    push_cast; rfl
  have hnorm_eq := congr_arg norm hn
  rw [hsn] at hnorm_eq
  rcases le_or_gt n 0 with hn0 | hn1
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn0
    have hge1 : (1 : ℝ) ≤ q ^ ((2 : ℤ) * -(m : ℤ)) := by
      rw [mul_neg, zpow_neg]
      norm_cast
      rw [one_le_inv₀ (pow_pos hq0 _)]
      exact pow_le_one₀ hq0.le hq1.le
    linarith
  · have h2n : (2 : ℤ) ≤ (2 : ℤ) * n := by omega
    have hle2 : q ^ ((2 : ℤ) * n) ≤ q ^ (2 : ℤ) := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le h2n
    norm_cast at hle2
    linarith

/-- For `k ^ 2 < 1`, `complexJacobiDn k z` is nonzero throughout the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}`. -/
theorem complexJacobiDn_ne_zero_of_abs_im_lt {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiDn k z ≠ 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have hq0 : 0 < ellipticNome |k| := ellipticNome_pos |k|
    have hq1 : ellipticNome |k| < 1 := ellipticNome_lt_one ha0 ha1
    have hs_norm : ‖(ellipticNome |k| : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact pow_lt_one₀ hq0.le hq1 two_ne_zero
    have hq_ne : ∀ (ε : ℂ), ‖ε‖ = 1 → qTheta ((ellipticNome |k| : ℂ) ^ 2)
        (ε * (ellipticNome |k| : ℂ)) ≠ 0 := by
      intro ε hε
      refine qTheta_ne_zero hs_norm fun n hn ↦ ?_
      have hnorm_eq := congr_arg norm hn
      rw [norm_mul, hε, one_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_zpow,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, ← zpow_natCast,
        ← zpow_mul] at hnorm_eq
      have h1 : (ellipticNome |k|) ^ (1 : ℤ) = (ellipticNome |k|) ^ ((2 : ℤ) * n) := by
        simpa using hnorm_eq
      have hinj := zpow_right_injective₀ hq0 hq1.ne h1
      omega
    have hz' : |z.im| < legendreK (complementaryModulus |k|) := by rwa [complementaryModulus_abs]
    rw [complexJacobiDn_def hk hk0 z]
    dsimp only
    have h1 : qTheta ((ellipticNome |k| : ℂ) ^ 2) (ellipticNome |k| : ℂ) ≠ 0 := by
      simpa using hq_ne 1 (by simp)
    have h2 : qTheta ((ellipticNome |k| : ℂ) ^ 2) (-(ellipticNome |k| : ℂ)) ≠ 0 := by
      simpa using hq_ne (-1) (by simp)
    have h3 : qTheta ((ellipticNome |k| : ℂ) ^ 2)
        (-(ellipticNome |k| : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * z / (legendreK |k| : ℂ))) ≠ 0 := by
      simpa using qTheta_nome_mul_ne_zero ha0 ha1 hz' (-1) (by simp)
    have h4 : qTheta ((ellipticNome |k| : ℂ) ^ 2)
        ((ellipticNome |k| : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * z / (legendreK |k| : ℂ))) ≠ 0 := by
      simpa using qTheta_nome_mul_ne_zero ha0 ha1 hz' 1 (by simp)
    exact mul_ne_zero (div_ne_zero h1 h2) (div_ne_zero h3 h4)

/-! ### Quarter-period shifts on the horizontal strip -/

private lemma shift_real_im_eq (k : ℝ) (z : ℂ) :
    (z - (legendreK k : ℂ)).im = z.im := by simp

private lemma convex_comb_abs_lt {x y B a b : ℝ} (hx : |x| < B) (hy : |y| < B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |a * x + b * y| < B := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * B + b * B := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simpa using hy
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · simp only [add_zero] at hab; subst hab; simpa using hx
            · linarith [mul_lt_mul_of_pos_left hx ha', mul_lt_mul_of_pos_left hy hb']
    _ = B := by linear_combination hab * B

private lemma isOpen_im_strip (B : ℝ) : IsOpen {w : ℂ | |w.im| < B} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma isPreconnected_im_strip (B : ℝ) :
    IsPreconnected {w : ℂ | |w.im| < B} := by
  refine Convex.isPreconnected fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hw₁ hw₂ ⊢
  exact convex_comb_abs_lt hw₁ hw₂ ha hb hab

private lemma analytic_strip_eq_of_real {k : ℝ} (hk0 : 0 < k) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < legendreK (complementaryModulus k)})
    (hg : DifferentiableOn ℂ g {w : ℂ | |w.im| < legendreK (complementaryModulus k)})
    (hreal : ∀ x : ℝ, f (x : ℂ) = g (x : ℂ)) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) : f z = g z := by
  let S : Set ℂ := {w : ℂ | |w.im| < legendreK (complementaryModulus k)}
  have hS_open : IsOpen S := isOpen_im_strip _
  have h0_mem : (0 : ℂ) ∈ S := by
    simp [S, legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')]
  exact (hf.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hS_open) (isPreconnected_im_strip _) h0_mem
    (frequently_nhdsNE_zero_of_eqOn_real hS_open h0_mem fun x _ ↦ hreal x) hz

/-- Quarter-period shift `sn(z - K, k) = -cn(z, k) / dn(z, k)` on the horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `0 < k < 1`. -/
theorem complexJacobiSn_sub_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiSn k (z - (legendreK k : ℂ)) =
      -complexJacobiCn k z / complexJacobiDn k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  let S : Set ℂ := {w : ℂ | |w.im| < legendreK (complementaryModulus k)}
  have hS_open : IsOpen S := isOpen_im_strip _
  have hf : DifferentiableOn ℂ (fun w ↦ complexJacobiSn k (w - (legendreK k : ℂ))) S := by
    intro w hw
    have hw' : w - (legendreK k : ℂ) ∈ S := by simpa [S] using hw
    have hshift_diff : DifferentiableAt ℂ (fun u : ℂ ↦ u - (legendreK k : ℂ)) w :=
      (differentiable_id.sub (differentiable_const _)).differentiableAt
    exact ((differentiableOn_complexJacobiSn_strip hk).differentiableAt
      (hS_open.mem_nhds hw')).comp w hshift_diff |>.differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w ↦ -complexJacobiCn k w / complexJacobiDn k w) S := by
    intro w hw
    have hcn := (differentiableOn_complexJacobiCn_strip hk).differentiableAt (hS_open.mem_nhds hw)
    have hdn := (differentiableOn_complexJacobiDn_strip hk).differentiableAt (hS_open.mem_nhds hw)
    exact (hcn.neg.div hdn (complexJacobiDn_ne_zero_of_abs_im_lt hk hw)).differentiableWithinAt
  refine analytic_strip_eq_of_real hk0 hf hg (fun x ↦ ?_) hz
  rw [← Complex.ofReal_sub, complexJacobiSn_ofReal hk, complexJacobiCn_ofReal hk,
    complexJacobiDn_ofReal hk, jacobiSn_sub_legendreK hk]
  push_cast; ring

/-- Quarter-period shift `cn(z - K, k) = k' sn(z, k) / dn(z, k)` on the horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `0 < k < 1`. -/
theorem complexJacobiCn_sub_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiCn k (z - (legendreK k : ℂ)) =
      (complementaryModulus k : ℂ) * complexJacobiSn k z / complexJacobiDn k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  let S : Set ℂ := {w : ℂ | |w.im| < legendreK (complementaryModulus k)}
  have hS_open : IsOpen S := isOpen_im_strip _
  have hf : DifferentiableOn ℂ (fun w ↦ complexJacobiCn k (w - (legendreK k : ℂ))) S := by
    intro w hw
    have hw' : w - (legendreK k : ℂ) ∈ S := by simpa [S] using hw
    have hshift_diff : DifferentiableAt ℂ (fun u : ℂ ↦ u - (legendreK k : ℂ)) w :=
      (differentiable_id.sub (differentiable_const _)).differentiableAt
    exact ((differentiableOn_complexJacobiCn_strip hk).differentiableAt
      (hS_open.mem_nhds hw')).comp w hshift_diff |>.differentiableWithinAt
  have hg : DifferentiableOn ℂ
      (fun w ↦ (complementaryModulus k : ℂ) * complexJacobiSn k w / complexJacobiDn k w) S := by
    intro w hw
    have hsn := (differentiableOn_complexJacobiSn_strip hk).differentiableAt (hS_open.mem_nhds hw)
    have hdn := (differentiableOn_complexJacobiDn_strip hk).differentiableAt (hS_open.mem_nhds hw)
    exact ((hsn.const_mul _).div hdn
      (complexJacobiDn_ne_zero_of_abs_im_lt hk hw)).differentiableWithinAt
  refine analytic_strip_eq_of_real hk0 hf hg (fun x ↦ ?_) hz
  rw [← Complex.ofReal_sub, complexJacobiCn_ofReal hk, complexJacobiSn_ofReal hk,
    complexJacobiDn_ofReal hk, jacobiCn_sub_legendreK hk]
  push_cast; ring

/-- Quarter-period shift `dn(z - K, k) = k' / dn(z, k)` on the horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `0 < k < 1`. -/
theorem complexJacobiDn_sub_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiDn k (z - (legendreK k : ℂ)) =
      (complementaryModulus k : ℂ) / complexJacobiDn k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  let S : Set ℂ := {w : ℂ | |w.im| < legendreK (complementaryModulus k)}
  have hS_open : IsOpen S := isOpen_im_strip _
  have hf : DifferentiableOn ℂ (fun w ↦ complexJacobiDn k (w - (legendreK k : ℂ))) S := by
    intro w hw
    have hw' : w - (legendreK k : ℂ) ∈ S := by simpa [S] using hw
    have hshift_diff : DifferentiableAt ℂ (fun u : ℂ ↦ u - (legendreK k : ℂ)) w :=
      (differentiable_id.sub (differentiable_const _)).differentiableAt
    exact ((differentiableOn_complexJacobiDn_strip hk).differentiableAt
      (hS_open.mem_nhds hw')).comp w hshift_diff |>.differentiableWithinAt
  have hg : DifferentiableOn ℂ
      (fun w ↦ (complementaryModulus k : ℂ) / complexJacobiDn k w) S := by
    intro w hw
    have hdn := (differentiableOn_complexJacobiDn_strip hk).differentiableAt (hS_open.mem_nhds hw)
    exact ((differentiableAt_const _).div hdn
      (complexJacobiDn_ne_zero_of_abs_im_lt hk hw)).differentiableWithinAt
  refine analytic_strip_eq_of_real hk0 hf hg (fun x ↦ ?_) hz
  rw [← Complex.ofReal_sub, complexJacobiDn_ofReal hk, jacobiDn_sub_legendreK hk,
    Complex.ofReal_div, complexJacobiDn_ofReal hk]

/-! ### Jacobi's imaginary transformation -/

private lemma complementaryModulus_Ioo_props {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < complementaryModulus k ∧ complementaryModulus k < 1 ∧
      complementaryModulus k ^ 2 < 1 ∧ complementaryModulus (complementaryModulus k) = k :=
  have hk : k ^ 2 < 1 := by nlinarith
  ⟨complementaryModulus_pos hk, complementaryModulus_lt_one hk0.ne',
    complementaryModulus_sq_lt_one hk0.ne',
    complementaryModulus_complementaryModulus hk0.le hk1.le⟩

private lemma imaginary_transform_real_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {x : ℝ}
    (hx : x ∈ Ioo (-legendreK k) (legendreK k)) :
    complexJacobiSn (complementaryModulus k) (Complex.I * (x : ℂ)) =
      Complex.I * complexJacobiSn k (x : ℂ) / complexJacobiCn k (x : ℂ) ∧
    complexJacobiCn (complementaryModulus k) (Complex.I * (x : ℂ)) =
      1 / complexJacobiCn k (x : ℂ) ∧
    complexJacobiDn (complementaryModulus k) (Complex.I * (x : ℂ)) =
      complexJacobiDn k (x : ℂ) / complexJacobiCn k (x : ℂ) := by
  have hk : k ^ 2 < 1 := by nlinarith
  let k' : ℝ := complementaryModulus k
  obtain ⟨hk'0, hk'1, hk'_sq, hk''⟩ := complementaryModulus_Ioo_props hk0 hk1
  let R : ℝ := |x|
  have hR : 0 ≤ R := abs_nonneg x
  have hR_lt : R < legendreK k := abs_lt.2 hx
  let I_sub : Set ℝ := Icc (-R) R
  have hsub_K : ∀ t ∈ I_sub, |t| < legendreK k := fun t ⟨ht1, ht2⟩ ↦
    lt_of_le_of_lt (abs_le.2 ⟨ht1, ht2⟩) hR_lt
  have hsub_strip : ∀ t ∈ I_sub,
      |(Complex.I * (t : ℂ)).im| < legendreK (complementaryModulus k') := by
    intro t ht; rw [hk'']; simpa using hsub_K t ht
  have hcn_real_pos : ∀ t ∈ I_sub, 0 < jacobiCn k t := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := abs_lt.1 (hsub_K t ht)
    have hlt1 : jacobiAm k t < Real.pi / 2 := by
      rw [← jacobiAm_legendreK hk]; exact strictMono_jacobiAm k ht2
    have hlt2 : -(Real.pi / 2) < jacobiAm k t := by
      have hneg := strictMono_jacobiAm k ht1
      rwa [jacobiAm_neg, jacobiAm_legendreK hk] at hneg
    rw [jacobiCn_def]
    exact Real.cos_pos_of_mem_Ioo ⟨hlt2, hlt1⟩
  let s₁ : ℝ → ℝ := fun t ↦ (complexJacobiSn k' (Complex.I * (t : ℂ))).re
  let c₁ : ℝ → ℝ := fun t ↦ (complexJacobiCn k' (Complex.I * (t : ℂ))).re
  let d₁ : ℝ → ℝ := fun t ↦ (complexJacobiDn k' (Complex.I * (t : ℂ))).re
  let u₁ : ℝ → ℝ := fun t ↦ (complexJacobiSn k' (Complex.I * (t : ℂ))).im
  let v₁ : ℝ → ℝ := fun t ↦ (complexJacobiCn k' (Complex.I * (t : ℂ))).im
  let w₁ : ℝ → ℝ := fun t ↦ (complexJacobiDn k' (Complex.I * (t : ℂ))).im
  let s₂ : ℝ → ℝ := fun _ ↦ 0
  let c₂ : ℝ → ℝ := fun t ↦ 1 / jacobiCn k t
  let d₂ : ℝ → ℝ := fun t ↦ jacobiDn k t / jacobiCn k t
  let u₂ : ℝ → ℝ := fun t ↦ jacobiSn k t / jacobiCn k t
  let v₂ : ℝ → ℝ := fun _ ↦ 0
  let w₂ : ℝ → ℝ := fun _ ↦ 0
  have hd_sn : ∀ t ∈ I_sub, HasDerivAt (fun s : ℝ ↦ complexJacobiSn k' (Complex.I * (s : ℂ)))
      (Complex.I * complexJacobiCn k' (Complex.I * (t : ℂ)) *
        complexJacobiDn k' (Complex.I * (t : ℂ))) t := by
    intro t ht
    have h1 := (hasDerivAt_complexJacobiSn hk'_sq (hsub_strip t ht)).comp t
      ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I)
    refine h1.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
  have hd_cn : ∀ t ∈ I_sub, HasDerivAt (fun s : ℝ ↦ complexJacobiCn k' (Complex.I * (s : ℂ)))
      (-Complex.I * complexJacobiSn k' (Complex.I * (t : ℂ)) *
        complexJacobiDn k' (Complex.I * (t : ℂ))) t := by
    intro t ht
    have h1 := (hasDerivAt_complexJacobiCn hk'_sq (hsub_strip t ht)).comp t
      ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I)
    refine h1.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
  have hd_dn : ∀ t ∈ I_sub, HasDerivAt (fun s : ℝ ↦ complexJacobiDn k' (Complex.I * (s : ℂ)))
      (-Complex.I * (k' ^ 2 : ℝ) * complexJacobiSn k' (Complex.I * (t : ℂ)) *
        complexJacobiCn k' (Complex.I * (t : ℂ))) t := by
    intro t ht
    have h1 := (hasDerivAt_complexJacobiDn hk'_sq (hsub_strip t ht)).comp t
      ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I)
    refine h1.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; push_cast; ring
  have hdu₂ : ∀ t ∈ I_sub, HasDerivAt u₂ (1 * c₂ t * d₂ t) t := by
    intro t ht
    have hcn_ne : jacobiCn k t ≠ 0 := (hcn_real_pos t ht).ne'
    have h1 := (hasDerivAt_jacobiSn hk t).div (hasDerivAt_jacobiCn hk t) hcn_ne
    refine h1.congr_deriv ?_
    dsimp only [u₂, c₂, d₂]
    have hpy := jacobiSn_sq_add_jacobiCn_sq k t
    field_simp [hcn_ne]
    linear_combination jacobiDn k t * hpy
  have hdc₂ : ∀ t ∈ I_sub, HasDerivAt c₂ (1 * u₂ t * d₂ t) t := by
    intro t ht
    have hcn_ne : jacobiCn k t ≠ 0 := (hcn_real_pos t ht).ne'
    have h1 := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_jacobiCn hk t) hcn_ne
    refine h1.congr_deriv ?_
    dsimp only [c₂, u₂, d₂]; field_simp [hcn_ne]; ring
  have hdd₂ : ∀ t ∈ I_sub, HasDerivAt d₂ (1 * (k' ^ 2) * u₂ t * c₂ t) t := by
    intro t ht
    have hcn_ne : jacobiCn k t ≠ 0 := (hcn_real_pos t ht).ne'
    have h1 := (hasDerivAt_jacobiDn hk t).div (hasDerivAt_jacobiCn hk t) hcn_ne
    refine h1.congr_deriv ?_
    dsimp only [d₂, u₂, c₂]
    have hpy := jacobiSn_sq_add_jacobiCn_sq k t
    have hdn2 := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le t
    have hk'2 : k' ^ 2 = 1 - k ^ 2 := complementaryModulus_sq hk.le
    field_simp [hcn_ne]
    linear_combination jacobiSn k t * (hdn2 - k ^ 2 * hpy - hk'2)
  have hzero_parts := gronwall_jacobi_imag_zero hR (sq_pos_of_pos hk'0)
    (u₁ := u₁) (c₁ := c₁) (d₁ := d₁) (s₁ := s₁) (v₁ := v₁) (w₁ := w₁)
    (by simp [s₁, complexJacobiSn_zero])
    (by simp [v₁, complexJacobiCn_zero])
    (by simp [w₁, complexJacobiDn_zero])
    (fun t ht ↦ (hasDerivAt_im_of_complex (hd_sn t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_re_of_complex (hd_cn t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_re_of_complex (hd_dn t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_re_of_complex (hd_sn t ht)).congr_deriv (by
      dsimp only [v₁, w₁, c₁, d₁]; simp [mul_assoc, mul_re, mul_im]; ring))
    (fun t ht ↦ (hasDerivAt_im_of_complex (hd_cn t ht)).congr_deriv (by
      dsimp only [s₁, u₁, w₁, d₁]; simp [mul_assoc, mul_re, mul_im]; ring))
    (fun t ht ↦ (hasDerivAt_im_of_complex (hd_dn t ht)).congr_deriv (by
      dsimp only [s₁, u₁, v₁, c₁]; simp [-Complex.ofReal_pow, mul_assoc, mul_re, mul_im]; ring))
  have hs0_all : ∀ t ∈ I_sub, s₁ t = 0 := fun t ht ↦ (hzero_parts t ht).1
  have hv0_all : ∀ t ∈ I_sub, v₁ t = 0 := fun t ht ↦ (hzero_parts t ht).2.1
  have hw0_all : ∀ t ∈ I_sub, w₁ t = 0 := fun t ht ↦ (hzero_parts t ht).2.2
  have h1_eq := gronwall_jacobi_diff hR one_pos (sq_pos_of_pos hk'0)
    (s₁ := u₁) (c₁ := c₁) (d₁ := d₁) (s₂ := u₂) (c₂ := c₂) (d₂ := d₂)
    (by simp [u₁, u₂, complexJacobiSn_zero, jacobiSn_zero])
    (by simp [c₁, c₂, complexJacobiCn_zero, jacobiCn_zero])
    (by simp [d₁, d₂, complexJacobiDn_zero, jacobiDn_zero])
    (fun t ht ↦ (hasDerivAt_im_of_complex (hd_sn t ht)).congr_deriv (by
      have hv := hv0_all t ht; dsimp only [v₁, c₁, d₁] at hv ⊢
      simp only [mul_assoc, mul_re, mul_im, Complex.I_re, Complex.I_im, hv]
      ring))
    (fun t ht ↦ (hasDerivAt_re_of_complex (hd_cn t ht)).congr_deriv (by
      have hs := hs0_all t ht; dsimp only [s₁, u₁, d₁] at hs ⊢
      simp only [mul_assoc, mul_re, mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, hs]
      ring))
    (fun t ht ↦ (hasDerivAt_re_of_complex (hd_dn t ht)).congr_deriv (by
      have hs := hs0_all t ht; dsimp only [s₁, u₁, c₁] at hs ⊢
      simp only [mul_assoc, mul_re, mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hs]
      ring))
    hdu₂ hdc₂ hdd₂
  have hx_mem : x ∈ I_sub := ⟨neg_abs_le x, le_abs_self x⟩
  obtain ⟨hu_eq, hc_eq, hd_eq⟩ := h1_eq x hx_mem
  have hcn_x_ne : jacobiCn k x ≠ 0 := (hcn_real_pos x hx_mem).ne'
  rw [complexJacobiSn_ofReal hk x, complexJacobiCn_ofReal hk x, complexJacobiDn_ofReal hk x]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · change s₁ x = _; rw [hs0_all x hx_mem]; simp [div_re]
  · change u₁ x = _; rw [hu_eq]; dsimp [u₂]; simp [div_im]; field_simp [hcn_x_ne]
  · change c₁ x = _; rw [hc_eq]; dsimp [c₂]; simp
  · change v₁ x = _; rw [hv0_all x hx_mem]; simp
  · change d₁ x = _; rw [hd_eq]; dsimp [d₂]; simp
  · change w₁ x = _; rw [hw0_all x hx_mem]; simp

private lemma isOpen_rect_strip (k : ℝ) :
    IsOpen {z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k} :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)

private lemma isPreconnected_rect_strip (k : ℝ) :
    IsPreconnected
      {z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k} := by
  refine Convex.isPreconnected fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq, add_im, smul_im, add_re, smul_re, smul_eq_mul] at hw₁ hw₂ ⊢
  exact ⟨convex_comb_abs_lt hw₁.1 hw₂.1 ha hb hab, convex_comb_abs_lt hw₁.2 hw₂.2 ha hb hab⟩

private lemma analytic_rect_eq_of_real_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f
      {w : ℂ | |w.im| < legendreK (complementaryModulus k) ∧ |w.re| < legendreK k})
    (hg : DifferentiableOn ℂ g
      {w : ℂ | |w.im| < legendreK (complementaryModulus k) ∧ |w.re| < legendreK k})
    (hreal : ∀ x : ℝ, x ∈ Ioo (-legendreK k) (legendreK k) → f (x : ℂ) = g (x : ℂ))
    {z : ℂ} (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) : f z = g z := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hk'_sq : complementaryModulus k ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  let U := {w : ℂ | |w.im| < legendreK (complementaryModulus k) ∧ |w.re| < legendreK k}
  have hU_open : IsOpen U := isOpen_rect_strip k
  have h0_mem : (0 : ℂ) ∈ U := by
    simp [U, legendreK_pos hk, legendreK_pos hk'_sq]
  refine (hf.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU_open) (isPreconnected_rect_strip k) h0_mem ?_ ⟨hz_im, hz_re⟩
  refine frequently_nhdsNE_zero_of_eqOn_real hU_open h0_mem fun x hx ↦ ?_
  exact hreal x (abs_lt.1 (by simpa using hx.2))

private lemma differentiableOn_comp_I_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F
      {u : ℂ | |u.im| < legendreK (complementaryModulus (complementaryModulus k))}) :
    DifferentiableOn ℂ (fun w ↦ F (Complex.I * w))
      {w : ℂ | |w.im| < legendreK (complementaryModulus k) ∧ |w.re| < legendreK k} := by
  have hk'' : complementaryModulus (complementaryModulus k) = k :=
    complementaryModulus_complementaryModulus hk0.le hk1.le
  intro w hw
  have hw' : |(Complex.I * w).im| < legendreK (complementaryModulus (complementaryModulus k)) := by
    rw [hk'']; simpa using hw.2
  exact (hF.differentiableAt ((isOpen_im_strip _).mem_nhds hw')).comp
    w ((differentiable_id.const_mul Complex.I).differentiableAt) |>.differentiableWithinAt

/-- Jacobi's imaginary transformation `sn(i z, k') = i sn(z, k) / cn(z, k)` on the open
rectangle `{z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k}` for
`0 < k < 1`. -/
theorem complexJacobiSn_I_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiSn (complementaryModulus k) (Complex.I * z) =
      Complex.I * complexJacobiSn k z / complexJacobiCn k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hk'_sq : complementaryModulus k ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  refine analytic_rect_eq_of_real_Ioo hk0 hk1
    (differentiableOn_comp_I_mul hk0 hk1 (differentiableOn_complexJacobiSn_strip hk'_sq))
    (g := fun w ↦ Complex.I * complexJacobiSn k w / complexJacobiCn k w)
    (fun w hw ↦ ?_) (fun _ hx ↦ (imaginary_transform_real_Ioo hk0 hk1 hx).1) hz_im hz_re
  have hsn := (differentiableOn_complexJacobiSn_strip hk).differentiableAt
    ((isOpen_im_strip _).mem_nhds hw.1)
  have hcn := (differentiableOn_complexJacobiCn_strip hk).differentiableAt
    ((isOpen_im_strip _).mem_nhds hw.1)
  exact ((hsn.const_mul Complex.I).div hcn
    (complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt hk0 hk1 hw.2 hw.1)).differentiableWithinAt

/-- Jacobi's imaginary transformation `cn(i z, k') = 1 / cn(z, k)` on the open rectangle
`{z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k}` for `0 < k < 1`. -/
theorem complexJacobiCn_I_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiCn (complementaryModulus k) (Complex.I * z) =
      1 / complexJacobiCn k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hk'_sq : complementaryModulus k ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  refine analytic_rect_eq_of_real_Ioo hk0 hk1
    (differentiableOn_comp_I_mul hk0 hk1 (differentiableOn_complexJacobiCn_strip hk'_sq))
    (g := fun w ↦ 1 / complexJacobiCn k w)
    (fun w hw ↦ ?_) (fun _ hx ↦ (imaginary_transform_real_Ioo hk0 hk1 hx).2.1) hz_im hz_re
  have hcn := (differentiableOn_complexJacobiCn_strip hk).differentiableAt
    ((isOpen_im_strip _).mem_nhds hw.1)
  exact ((differentiableAt_const (1 : ℂ)).div hcn
    (complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt hk0 hk1 hw.2 hw.1)).differentiableWithinAt

/-- Jacobi's imaginary transformation `dn(i z, k') = dn(z, k) / cn(z, k)` on the open rectangle
`{z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k}` for `0 < k < 1`. -/
theorem complexJacobiDn_I_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiDn (complementaryModulus k) (Complex.I * z) =
      complexJacobiDn k z / complexJacobiCn k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hk'_sq : complementaryModulus k ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  refine analytic_rect_eq_of_real_Ioo hk0 hk1
    (differentiableOn_comp_I_mul hk0 hk1 (differentiableOn_complexJacobiDn_strip hk'_sq))
    (g := fun w ↦ complexJacobiDn k w / complexJacobiCn k w)
    (fun w hw ↦ ?_) (fun _ hx ↦ (imaginary_transform_real_Ioo hk0 hk1 hx).2.2) hz_im hz_re
  have hdn := (differentiableOn_complexJacobiDn_strip hk).differentiableAt
    ((isOpen_im_strip _).mem_nhds hw.1)
  have hcn := (differentiableOn_complexJacobiCn_strip hk).differentiableAt
    ((isOpen_im_strip _).mem_nhds hw.1)
  exact (hdn.div hcn
    (complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt hk0 hk1 hw.2 hw.1)).differentiableWithinAt

/-! ### Shifted imaginary transformation at `Complex.I * z + legendreK k'` -/

private lemma shifted_imag_setup {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    let k' := complementaryModulus k
    let w := Complex.I * z + (legendreK k' : ℂ)
    k ^ 2 < 1 ∧ 0 < k' ∧ k' < 1 ∧ k' ^ 2 < 1 ∧ complementaryModulus k' = k ∧
      |w.im| < legendreK (complementaryModulus k') ∧ w - (legendreK k' : ℂ) = Complex.I * z ∧
      complexJacobiDn k z ≠ 0 ∧ complexJacobiCn k z ≠ 0 := by
  have hk : k ^ 2 < 1 := by nlinarith
  obtain ⟨hk'0, hk'1, hk'_sq, hk''⟩ := complementaryModulus_Ioo_props hk0 hk1
  refine ⟨hk, hk'0, hk'1, hk'_sq, hk'', ?_, by simp,
    complexJacobiDn_ne_zero_of_abs_im_lt hk hz_im,
    complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt hk0 hk1 hz_re hz_im⟩
  rw [hk'']; simpa using hz_re

/-- Shifted imaginary transformation `dn(i z + K', k') = k cn(z, k) / dn(z, k)` on
`{z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k}` for `0 < k < 1`. -/
theorem complexJacobiDn_I_mul_add_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiDn (complementaryModulus k)
        (Complex.I * z + (legendreK (complementaryModulus k) : ℂ)) =
      (k : ℂ) * complexJacobiCn k z / complexJacobiDn k z := by
  set k' : ℝ := complementaryModulus k
  let w : ℂ := Complex.I * z + (legendreK k' : ℂ)
  obtain ⟨hk, hk'0, hk'1, hk'_sq, hk'', hw_im, hw_sub, hdn_k_ne, hcn_k_ne⟩ :=
    shifted_imag_setup hk0 hk1 hz_im hz_re
  have hshift := complexJacobiDn_sub_legendreK hk'0 hk'1 hw_im
  rw [hw_sub, hk'', complexJacobiDn_I_mul hk0 hk1 hz_im hz_re] at hshift
  have hdn_k'_ne : complexJacobiDn k' w ≠ 0 := complexJacobiDn_ne_zero_of_abs_im_lt hk'_sq hw_im
  rw [div_eq_div_iff hcn_k_ne hdn_k'_ne] at hshift
  rw [eq_div_iff hdn_k_ne]
  dsimp only [w] at hshift
  calc complexJacobiDn k' (Complex.I * z + (legendreK k' : ℂ)) * complexJacobiDn k z
      = complexJacobiDn k z *
          complexJacobiDn k' (Complex.I * z + (legendreK k' : ℂ)) := mul_comm _ _
    _ = (k : ℂ) * complexJacobiCn k z := hshift

/-- Shifted imaginary transformation `sn(i z + K', k') = 1 / dn(z, k)` on
`{z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k}` for `0 < k < 1`. -/
theorem complexJacobiSn_I_mul_add_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiSn (complementaryModulus k)
        (Complex.I * z + (legendreK (complementaryModulus k) : ℂ)) =
      1 / complexJacobiDn k z := by
  set k' : ℝ := complementaryModulus k
  let w : ℂ := Complex.I * z + (legendreK k' : ℂ)
  obtain ⟨hk, hk'0, hk'1, hk'_sq, hk'', hw_im, hw_sub, hdn_k_ne, hcn_k_ne⟩ :=
    shifted_imag_setup hk0 hk1 hz_im hz_re
  have hshift := complexJacobiCn_sub_legendreK hk'0 hk'1 hw_im
  rw [hw_sub, hk'', complexJacobiCn_I_mul hk0 hk1 hz_im hz_re,
    complexJacobiDn_I_mul_add_legendreK_compl hk0 hk1 hz_im hz_re] at hshift
  have hdiv_ne : (k : ℂ) * complexJacobiCn k z / complexJacobiDn k z ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hk0.ne') hcn_k_ne) hdn_k_ne
  rw [div_eq_div_iff hcn_k_ne hdiv_ne] at hshift
  have hmul := congr_arg (· * complexJacobiDn k z) hshift
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
  field_simp [hdn_k_ne, hk_ne] at hmul
  exact eq_div_of_mul_eq hdn_k_ne (mul_comm (complexJacobiDn k z) _ ▸ hmul.symm)

/-- Shifted imaginary transformation `cn(i z + K', k') = -i k sn(z, k) / dn(z, k)` on
`{z : ℂ | |z.im| < legendreK (complementaryModulus k) ∧ |z.re| < legendreK k}` for `0 < k < 1`. -/
theorem complexJacobiCn_I_mul_add_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiCn (complementaryModulus k)
        (Complex.I * z + (legendreK (complementaryModulus k) : ℂ)) =
      -Complex.I * (k : ℂ) * complexJacobiSn k z / complexJacobiDn k z := by
  set k' : ℝ := complementaryModulus k
  let w : ℂ := Complex.I * z + (legendreK k' : ℂ)
  obtain ⟨hk, hk'0, hk'1, hk'_sq, hk'', hw_im, hw_sub, hdn_k_ne, hcn_k_ne⟩ :=
    shifted_imag_setup hk0 hk1 hz_im hz_re
  have hshift := complexJacobiSn_sub_legendreK hk'0 hk'1 hw_im
  rw [hw_sub, complexJacobiSn_I_mul hk0 hk1 hz_im hz_re,
    complexJacobiDn_I_mul_add_legendreK_compl hk0 hk1 hz_im hz_re] at hshift
  have hdiv_ne : (k : ℂ) * complexJacobiCn k z / complexJacobiDn k z ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hk0.ne') hcn_k_ne) hdn_k_ne
  rw [div_eq_div_iff hcn_k_ne hdiv_ne] at hshift
  have hmul := congr_arg (· * complexJacobiDn k z) hshift
  field_simp [hdn_k_ne] at hmul
  refine eq_div_of_mul_eq hdn_k_ne ?_
  calc complexJacobiCn k' w * complexJacobiDn k z
      = complexJacobiDn k z * complexJacobiCn k' w := mul_comm _ _
    _ = -Complex.I * (k : ℂ) * complexJacobiSn k z := by linear_combination hmul

end JacobiElliptic

end
