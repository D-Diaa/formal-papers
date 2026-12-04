module

public import PaperLib.Analysis.RotationalWaterWaves.StripPositivity
public import PaperLib.Analysis.RotationalWaterWaves.StripCaccioppoli

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Dubreil–Jacotin Conservation Fluxes and Pointwise Quadratic Bounds

Establishes the exact divergence-form conservation law for $w = h - H(\\cdot; s)$ on the closed
unit strip $\\overline{S} = \\mathbb{R} \\times [0, 1]$:

1. Exact nonlinear fluxes `(djFlux1, djFlux2)`, conservation pair `(djDivA, djDivB)` with
   $\\partial_q A + \\partial_p B = 0$ and $B(q, 1) = w(q, 1)$, and exact $w_{pp}$ identity
   `djSecondP_eq`.
2. Derivatives, continuity on $\\overline{S}$, and global pointwise quadratic bounds
   `exists_djFlux_quad_bounds` and `box_wpp_sq_le`.
3. Tail Lipschitz helper `lipschitz_on_tail_of_contDiffOn_one`.

## Main declarations

- `WaterWave.djFlux1`, `WaterWave.djFlux2`, `WaterWave.djFlux1Q`, `WaterWave.djFlux2Q`,
  `WaterWave.djDivA`, `WaterWave.djDivB`, `WaterWave.djDivAQ`, `WaterWave.djDivBP`,
  `WaterWave.djQuadRem`.
- `WaterWave.stripJet_sub_laminar`, `WaterWave.djDivA_eq`, `WaterWave.djDivB_eq`,
  `WaterWave.djDivB_top_eq`, `WaterWave.djDivAQ_add_djDivBP_eq_zero`, `WaterWave.djSecondP_eq`,
  `WaterWave.djFlux2_nonneg`, `WaterWave.exists_djFlux_quad_bounds`, `WaterWave.box_wpp_sq_le`,
  `WaterWave.lipschitz_on_tail_of_contDiffOn_one`.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Exact Dubreil–Jacotin conservation fluxes and pointwise quadratic bounds -/

section DubreilJacotinFlux

/-- Horizontal nonlinear flux $F_1 = (h_p - H_p) h_q / (h_p H_p)$. -/
noncomputable def djFlux1 (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (stripDerivP h q p - laminarDerivProfile Ω s p) * stripDerivQ h q p /
    (stripDerivP h q p * laminarDerivProfile Ω s p)

/-- Vertical nonlinear flux
$F_2 = (h_p - H_p)^2 (2 h_p + H_p) / (2 h_p^2 H_p^3) + h_q^2 / (2 h_p^2) \ge 0$. -/
noncomputable def djFlux2 (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 *
      (2 * stripDerivP h q p + laminarDerivProfile Ω s p) /
    (2 * stripDerivP h q p ^ 2 * laminarDerivProfile Ω s p ^ 3) +
  stripDerivQ h q p ^ 2 / (2 * stripDerivP h q p ^ 2)

/-- Horizontal derivative $\partial_q F_1$ of the horizontal nonlinear flux. -/
noncomputable def djFlux1Q (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (stripDerivP h q p - laminarDerivProfile Ω s p) * stripDerivQQ h q p /
      (stripDerivP h q p * laminarDerivProfile Ω s p) +
    stripDerivQ h q p * stripDerivQP h q p / stripDerivP h q p ^ 2

/-- Horizontal derivative $\partial_q F_2$ of the vertical nonlinear flux. -/
noncomputable def djFlux2Q (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (stripDerivP h q p - laminarDerivProfile Ω s p) *
      (stripDerivP h q p ^ 2 + stripDerivP h q p * laminarDerivProfile Ω s p +
        laminarDerivProfile Ω s p ^ 2) * stripDerivQP h q p /
      (stripDerivP h q p ^ 3 * laminarDerivProfile Ω s p ^ 3) +
    stripDerivQ h q p * stripDerivQQ h q p / stripDerivP h q p ^ 2 -
    stripDerivQ h q p ^ 2 * stripDerivQP h q p / stripDerivP h q p ^ 3

/-- Conservation-law horizontal flux $A = h_q / h_p = w_q / H_p - F_1$. -/
noncomputable def djDivA (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  stripDerivQ h q p / stripDerivP h q p

@[simp] theorem djDivA_apply (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    djDivA h q p = stripDerivQ h q p / stripDerivP h q p := rfl

/-- Conservation-law vertical flux
$B = 1 / (2 H_p^2) - (1 + h_q^2) / (2 h_p^2) = w_p / H_p^3 - F_2$. -/
noncomputable def djDivB (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  1 / (2 * laminarDerivProfile Ω s p ^ 2) -
    (1 + stripDerivQ h q p ^ 2) / (2 * stripDerivP h q p ^ 2)

@[simp] theorem djDivB_apply (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    djDivB Ω s h q p = 1 / (2 * laminarDerivProfile Ω s p ^ 2) -
      (1 + stripDerivQ h q p ^ 2) / (2 * stripDerivP h q p ^ 2) := rfl

/-- Horizontal derivative $\partial_q A = (h_{qq} h_p - h_q h_{qp}) / h_p^2$. -/
noncomputable def djDivAQ (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (stripDerivQQ h q p * stripDerivP h q p - stripDerivQ h q p * stripDerivQP h q p) /
    stripDerivP h q p ^ 2

/-- Vertical derivative $\partial_p B = -\omega - h_q h_{qp} / h_p^2 + (1 + h_q^2) h_{pp} / h_p^3$.
-/
noncomputable def djDivBP (ω : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  -ω p - stripDerivQ h q p * stripDerivQP h q p / stripDerivP h q p ^ 2 +
    (1 + stripDerivQ h q p ^ 2) * stripDerivPP h q p / stripDerivP h q p ^ 3

/-- Quadratic remainder $Q$ in the exact vertical second-derivative identity
$w_{pp} + H_p^2 w_{qq} - 3 \omega H_p^2 w_p = Q$. -/
noncomputable def djQuadRem (ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  let Hp := laminarDerivProfile (vorticityPrimitive ω) s p
  let wp := stripDerivP h q p - Hp
  ((Hp ^ 2 * stripDerivQ h q p ^ 2 - wp * (stripDerivP h q p + Hp)) * stripDerivQQ h q p +
      2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p +
      ω p * (wp ^ 2 * (stripDerivP h q p + 2 * Hp) -
        stripDerivQ h q p ^ 2 * Hp ^ 2 * (3 * stripDerivP h q p - 2 * Hp))) /
    (1 + stripDerivQ h q p ^ 2)

/-- Exact $2$-jet derivatives of $w = h - H(\cdot; s)$ on $\overline{S}$. -/
theorem stripJet_sub_laminar {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    let Ω := vorticityPrimitive ω
    let w : ℝ → ℝ → ℝ := fun q' p' ↦ h q' p' - laminarStripHeight Ω s q' p'
    stripDerivQ w q p = stripDerivQ h q p ∧
    stripDerivP w q p = stripDerivP h q p - laminarDerivProfile Ω s p ∧
    stripDerivQQ w q p = stripDerivQQ h q p ∧
    stripDerivQP w q p = stripDerivQP h q p ∧
    stripDerivPP w q p = stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3 := by
  intro Ω w
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  have hH_cd := (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hh1 := hh.of_le one_le_two
  have hH1 := hH_cd.of_le one_le_two
  have hQ : ∀ q' : ℝ, stripDerivQ w q' p = stripDerivQ h q' p := fun q' ↦ by
    have hd1 := hasDerivAt_q_of_contDiffOn_one hh1 hp (q := q')
    have hd2 := hasDerivAt_q_of_contDiffOn_one hH1 hp (q := q')
    rw [stripDerivQ_laminarStripHeight] at hd2
    have hsub := hd1.fun_sub hd2
    rw [sub_zero] at hsub
    exact hsub.deriv
  have hP : ∀ q' : ℝ, ∀ p' ∈ Icc (0 : ℝ) 1,
      stripDerivP w q' p' = stripDerivP h q' p' - laminarDerivProfile Ω s p' := fun q' p' hp' ↦ by
    have hd1 := hasDerivWithinAt_p_of_contDiffOn_one hh1 hp' (q := q')
    have hd2 := hasDerivWithinAt_p_of_contDiffOn_one hH1 hp' (q := q')
    rw [stripDerivP_laminarStripHeight hΩ hs q' hp'] at hd2
    exact (hd1.fun_sub hd2).derivWithin (uniqueDiffOn_Icc zero_lt_one p' hp')
  refine ⟨hQ q, hP q p hp, ?_, ?_, ?_⟩
  · rw [stripDerivQQ_apply]
    have heq : (fun q' ↦ stripDerivQ w q' p) = fun q' ↦ stripDerivQ h q' p := funext hQ
    rw [heq]; rfl
  · rw [stripDerivQP_apply]
    have heq : (fun q' ↦ stripDerivP w q' p) =
        fun q' ↦ stripDerivP h q' p - laminarDerivProfile Ω s p := funext fun q' ↦ hP q' p hp
    rw [heq]
    have hd := (hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hh)
      hp (q := q)).sub_const (laminarDerivProfile Ω s p)
    exact hd.deriv
  · rw [stripDerivPP_apply]
    have heq : EqOn (fun p' ↦ stripDerivP w q p')
        (fun p' ↦ stripDerivP h q p' - laminarDerivProfile Ω s p') (Icc (0 : ℝ) 1) :=
      fun p' hp' ↦ hP q p' hp'
    rw [derivWithin_congr heq (heq hp)]
    have hd1 := hasDerivWithinAt_p_of_contDiffOn_one
      (contDiffOn_stripDerivP_of_contDiffOn_two hh) hp (q := q)
    have hd2 := hasDerivWithinAt_laminarDerivProfile_Icc hω_cont hs hp
    exact (hd1.fun_sub hd2).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)

/-- Nonnegativity of the vertical nonlinear flux $F_2 \ge 0$ wherever $h_p > 0$ and $H_p > 0$. -/
theorem djFlux2_nonneg {Ω : ℝ → ℝ} {s : ℝ} {h : ℝ → ℝ → ℝ} {q p : ℝ}
    (hhp : 0 < stripDerivP h q p) (hHp : 0 < laminarDerivProfile Ω s p) :
    0 ≤ djFlux2 Ω s h q p := by
  dsimp only [djFlux2]; positivity

/-- Exact algebraic relation $w_q / H_p - F_1 = A$. -/
theorem djDivA_eq {Ω : ℝ → ℝ} {s : ℝ} {h : ℝ → ℝ → ℝ} {q p : ℝ}
    (hhp : stripDerivP h q p ≠ 0) (hHp : laminarDerivProfile Ω s p ≠ 0) :
    stripDerivQ h q p / laminarDerivProfile Ω s p - djFlux1 Ω s h q p = djDivA h q p := by
  dsimp only [djFlux1, djDivA]; field_simp [hhp, hHp]; ring

/-- Exact algebraic relation $w_p / H_p^3 - F_2 = B$. -/
theorem djDivB_eq {Ω : ℝ → ℝ} {s : ℝ} {h : ℝ → ℝ → ℝ} {q p : ℝ}
    (hhp : stripDerivP h q p ≠ 0) (hHp : laminarDerivProfile Ω s p ≠ 0) :
    (stripDerivP h q p - laminarDerivProfile Ω s p) / laminarDerivProfile Ω s p ^ 3 -
        djFlux2 Ω s h q p = djDivB Ω s h q p := by
  dsimp only [djFlux2, djDivB]; field_simp [hhp, hHp]; ring

/-- Exact top boundary identity $B(q, 1) = h(q, 1) - H(1; s)$. -/
theorem djDivB_top_eq {γ : ℝ} {ω : ℝ → ℝ} {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) :
    djDivB (vorticityPrimitive ω) s h q 1 =
      h q 1 - laminarHeightProfile (vorticityPrimitive ω) s 1 := by
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hkin : 1 / (2 * laminarDerivProfile (vorticityPrimitive ω) s 1 ^ 2) =
      s ^ 2 / 2 - vorticityPrimitive ω 1 := by
    linarith [interior_bernoulli_laminarDerivProfile (hs.radicand_pos hp1)]
  have htop := hh.top_bernoulli q
  rw [← hbern, laminarBernoulli_apply, laminarDepth_apply] at htop
  dsimp only [djDivB]
  linarith

/-- Exact divergence-form PDE $\partial_q A + \partial_p B = 0$ across $\overline{S}$. -/
theorem djDivAQ_add_djDivBP_eq_zero {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r : ℝ} {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    djDivAQ h q p + djDivBP ω h q p = 0 := by
  have hpde := hh.pde_closed hω.continuousOn (q := q) hp
  rw [dubreilJacotinOp_apply] at hpde
  have hne : stripDerivP h q p ≠ 0 := hh.stripDerivP_ne_zero hp
  dsimp only [djDivAQ, djDivBP]
  have hid : (stripDerivQQ h q p * stripDerivP h q p - stripDerivQ h q p * stripDerivQP h q p) /
        stripDerivP h q p ^ 2 +
      (-ω p - stripDerivQ h q p * stripDerivQP h q p / stripDerivP h q p ^ 2 +
        (1 + stripDerivQ h q p ^ 2) * stripDerivPP h q p / stripDerivP h q p ^ 3) =
      ((1 + stripDerivQ h q p ^ 2) / stripDerivP h q p ^ 2 * stripDerivPP h q p -
        2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
        stripDerivQQ h q p - ω p * stripDerivP h q p) / stripDerivP h q p := by
    field_simp [hne]; ring
  rw [hid, hpde, zero_div]

/-- Exact vertical second-derivative identity
$w_{pp} + H_p^2 w_{qq} - 3 \omega H_p^2 w_p = Q$ across $\overline{S}$. -/
theorem djSecondP_eq {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    (stripDerivPP h q p - ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) +
      laminarDerivProfile (vorticityPrimitive ω) s p ^ 2 * stripDerivQQ h q p -
      3 * ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 2 *
        (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) =
      djQuadRem ω s h q p := by
  have hpde := hh.pde_closed hω.continuousOn (q := q) hp
  rw [dubreilJacotinOp_apply] at hpde
  have hne : stripDerivP h q p ≠ 0 := hh.stripDerivP_ne_zero hp
  have hden : 1 + stripDerivQ h q p ^ 2 ≠ 0 := by positivity
  have hmul : (1 + stripDerivQ h q p ^ 2) * stripDerivPP h q p =
      2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p -
        stripDerivP h q p ^ 2 * stripDerivQQ h q p + ω p * stripDerivP h q p ^ 3 := by
    have h1 := congrArg (fun x ↦ x * stripDerivP h q p ^ 2) hpde
    rw [zero_mul] at h1
    have h2 : ((1 + stripDerivQ h q p ^ 2) / stripDerivP h q p ^ 2 * stripDerivPP h q p -
        2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
        stripDerivQQ h q p - ω p * stripDerivP h q p) * stripDerivP h q p ^ 2 =
        (1 + stripDerivQ h q p ^ 2) * stripDerivPP h q p -
        2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p +
        stripDerivP h q p ^ 2 * stripDerivQQ h q p - ω p * stripDerivP h q p ^ 3 := by
      field_simp [hne]
    linarith
  dsimp only [djQuadRem]
  rw [eq_div_iff hden]
  set H := laminarDerivProfile (vorticityPrimitive ω) s p
  set hpv := stripDerivP h q p
  set hqv := stripDerivQ h q p
  set hqq := stripDerivQQ h q p
  set hqp := stripDerivQP h q p
  set hpp := stripDerivPP h q p
  have halg : ((hpp - ω p * H ^ 3) + H ^ 2 * hqq - 3 * ω p * H ^ 2 * (hpv - H)) * (1 + hqv ^ 2) -
      ((1 + hqv ^ 2) * hpp - (2 * hpv * hqv * hqp - hpv ^ 2 * hqq + ω p * hpv ^ 3)) =
      (H ^ 2 * hqv ^ 2 - (hpv - H) * (hpv + H)) * hqq + 2 * hpv * hqv * hqp +
      ω p * ((hpv - H) ^ 2 * (hpv + 2 * H) - hqv ^ 2 * H ^ 2 * (3 * hpv - 2 * H)) := by ring
  linarith

/-- Horizontal derivative of `djDivA` on $\overline{S}$. -/
theorem hasDerivAt_djDivA_q {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ djDivA h q' p) (djDivAQ h q p) q := by
  have hcd := hh.memStripC2Holder.contDiffOn
  have hdq := hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd)
    hp (q := q)
  have hdp := hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd)
    hp (q := q)
  exact (hdq.fun_div hdp (hh.stripDerivP_ne_zero hp)).congr_deriv rfl

/-- Vertical within-$[0, 1]$ derivative of `djDivB` on $\overline{S}$. -/
theorem hasDerivWithinAt_djDivB_p {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ djDivB (vorticityPrimitive ω) s h q p') (djDivBP ω h q p)
      (Icc (0 : ℝ) 1) p := by
  set Ω := vorticityPrimitive ω
  have hcd := hh.memStripC2Holder.contDiffOn
  have hHp_ne : laminarDerivProfile Ω s p ≠ 0 :=
    (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hhp_ne : stripDerivP h q p ≠ 0 := hh.stripDerivP_ne_zero hp
  have hd_Hp := hasDerivWithinAt_laminarDerivProfile_Icc hω.continuousOn hs hp
  have hd_term1 : HasDerivWithinAt (fun p' ↦ 1 / (2 * laminarDerivProfile Ω s p' ^ 2))
      (-ω p) (Icc (0 : ℝ) 1) p := by
    have hden := (hd_Hp.fun_pow 2).const_mul (2 : ℝ)
    have hdiv := (hasDerivWithinAt_const p (Icc (0 : ℝ) 1) (1 : ℝ)).fun_div hden
      (by positivity : 2 * laminarDerivProfile Ω s p ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    have hHp_ne' : laminarDerivProfile (vorticityPrimitive ω) s p ≠ 0 := hHp_ne
    field_simp [hHp_ne']; ring
  have hd_hq : HasDerivWithinAt (fun p' ↦ stripDerivQ h q p') (stripDerivQP h q p)
      (Icc (0 : ℝ) 1) p := by
    have h1 := hasDerivWithinAt_p_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd)
      hp (q := q)
    rw [stripDerivP_apply, derivWithin_stripDerivQ_eq_stripDerivQP hcd hp] at h1
    exact h1
  have hd_hp : HasDerivWithinAt (fun p' ↦ stripDerivP h q p') (stripDerivPP h q p)
      (Icc (0 : ℝ) 1) p :=
    hasDerivWithinAt_p_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd) hp (q := q)
  have hd_num := (hd_hq.fun_pow 2).const_add (1 : ℝ)
  have hd_den := (hd_hp.fun_pow 2).const_mul (2 : ℝ)
  have hd_term2 := hd_num.fun_div hd_den (by positivity : 2 * stripDerivP h q p ^ 2 ≠ 0)
  refine (hd_term1.fun_sub hd_term2).congr_deriv ?_
  dsimp only [djDivBP]
  field_simp [hhp_ne]; ring

/-- Horizontal derivative of `djFlux1` on $\overline{S}$. -/
theorem hasDerivAt_djFlux1_q {γ : ℝ} {ω : ℝ → ℝ} {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ djFlux1 (vorticityPrimitive ω) s h q' p)
      (djFlux1Q (vorticityPrimitive ω) s h q p) q := by
  have hHp_ne : laminarDerivProfile (vorticityPrimitive ω) s p ≠ 0 :=
    (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hd_hq : HasDerivAt (fun q' ↦ stripDerivQ h q' p) (stripDerivQQ h q p) q :=
    hasDerivAt_q_of_contDiffOn_one
      (contDiffOn_stripDerivQ_of_contDiffOn_two hh.memStripC2Holder.contDiffOn) hp (q := q)
  have hd_sub := (hd_hq.div_const (laminarDerivProfile (vorticityPrimitive ω) s p)).fun_sub
    (hasDerivAt_djDivA_q hh hp (q := q))
  have hfun : (fun q' ↦ djFlux1 (vorticityPrimitive ω) s h q' p) =
      fun q' ↦ stripDerivQ h q' p / laminarDerivProfile (vorticityPrimitive ω) s p -
        djDivA h q' p := by
    ext q'
    have h1 := djDivA_eq (Ω := vorticityPrimitive ω) (s := s) (h := h) (q := q') (p := p)
      (hh.stripDerivP_ne_zero hp) hHp_ne
    linarith
  rw [hfun]
  refine hd_sub.congr_deriv ?_
  dsimp only [djFlux1Q, djDivAQ]
  field_simp [hh.stripDerivP_ne_zero hp, hHp_ne]; ring

/-- Horizontal derivative of `djFlux2` on $\overline{S}$. -/
theorem hasDerivAt_djFlux2_q {γ : ℝ} {ω : ℝ → ℝ} {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ djFlux2 (vorticityPrimitive ω) s h q' p)
      (djFlux2Q (vorticityPrimitive ω) s h q p) q := by
  have hhp_ne : stripDerivP h q p ≠ 0 := hh.stripDerivP_ne_zero hp
  have hHp_ne : laminarDerivProfile (vorticityPrimitive ω) s p ≠ 0 :=
    (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hd_hq : HasDerivAt (fun q' ↦ stripDerivQ h q' p) (stripDerivQQ h q p) q :=
    hasDerivAt_q_of_contDiffOn_one
      (contDiffOn_stripDerivQ_of_contDiffOn_two hh.memStripC2Holder.contDiffOn) hp (q := q)
  have hd_hp : HasDerivAt (fun q' ↦ stripDerivP h q' p) (stripDerivQP h q p) q :=
    hasDerivAt_q_of_contDiffOn_one
      (contDiffOn_stripDerivP_of_contDiffOn_two hh.memStripC2Holder.contDiffOn) hp (q := q)
  have hd_t1 := (hd_hp.sub_const (laminarDerivProfile (vorticityPrimitive ω) s p)).div_const
    (laminarDerivProfile (vorticityPrimitive ω) s p ^ 3)
  have hd_num := (hd_hq.fun_pow 2).const_add (1 : ℝ)
  have hd_den := (hd_hp.fun_pow 2).const_mul (2 : ℝ)
  have hd_t2 := (hasDerivAt_const q
    (1 / (2 * laminarDerivProfile (vorticityPrimitive ω) s p ^ 2))).fun_sub
    (hd_num.fun_div hd_den (by positivity : 2 * stripDerivP h q p ^ 2 ≠ 0))
  have hfun : (fun q' ↦ djFlux2 (vorticityPrimitive ω) s h q' p) =
      fun q' ↦ (stripDerivP h q' p - laminarDerivProfile (vorticityPrimitive ω) s p) /
          laminarDerivProfile (vorticityPrimitive ω) s p ^ 3 -
        djDivB (vorticityPrimitive ω) s h q' p := by
    ext q'
    have h1 := djDivB_eq (Ω := vorticityPrimitive ω) (s := s) (h := h) (q := q') (p := p)
      (hh.stripDerivP_ne_zero hp) hHp_ne
    linarith
  rw [hfun]
  refine (hd_t1.fun_sub hd_t2).congr_deriv ?_
  dsimp only [djFlux2Q]
  field_simp [hhp_ne, hHp_ne]; ring

/-- Continuity on $\overline{S}$ of all conservation fluxes and their derivatives. -/
theorem continuousOn_djFluxes {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    let Ω := vorticityPrimitive ω
    ContinuousOn (Function.uncurry (djFlux1 Ω s h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (djFlux2 Ω s h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (djFlux1Q Ω s h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (djFlux2Q Ω s h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (djDivA h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (djDivB Ω s h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (djDivAQ h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (djDivBP ω h)) closedUnitStrip := by
  intro Ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hcd := hh.memStripC2Holder.contDiffOn
  have hcd1 := hcd.of_le one_le_two
  have hhq := continuousOn_stripDerivQ_of_contDiffOn_one hcd1
  have hhp := continuousOn_stripDerivP_of_contDiffOn_one hcd1
  have hhqq :=
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd)
  have hhqp :=
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd)
  have hhpp :=
    continuousOn_stripDerivP_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd)
  have hHp : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    (continuousOn_laminarDerivProfile hΩ hs).comp continuousOn_snd fun _ hz ↦ hz.2
  have hωs : ContinuousOn (fun z : ℝ × ℝ ↦ ω z.2) closedUnitStrip :=
    hω.continuousOn.comp continuousOn_snd fun _ hz ↦ hz.2
  have hhp_ne : ∀ z ∈ closedUnitStrip, stripDerivP h z.1 z.2 ≠ 0 :=
    fun _ hz ↦ hh.stripDerivP_ne_zero hz.2
  have hHp_ne : ∀ z ∈ closedUnitStrip, laminarDerivProfile Ω s z.2 ≠ 0 :=
    fun _ hz ↦ (laminarDerivProfile_pos (hs.radicand_pos hz.2)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hhp.sub hHp).mul hhq).div (hhp.mul hHp)
      fun z hz ↦ mul_ne_zero (hhp_ne z hz) (hHp_ne z hz)
  · exact ((((hhp.sub hHp).pow 2).mul ((continuousOn_const.mul hhp).add hHp)).div
        ((continuousOn_const.mul (hhp.pow 2)).mul (hHp.pow 3))
        fun z hz ↦ mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp_ne z hz)))
          (pow_ne_zero 3 (hHp_ne z hz))).add
      ((hhq.pow 2).div (continuousOn_const.mul (hhp.pow 2))
        fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp_ne z hz)))
  · exact (((hhp.sub hHp).mul hhqq).div (hhp.mul hHp)
        fun z hz ↦ mul_ne_zero (hhp_ne z hz) (hHp_ne z hz)).add
      ((hhq.mul hhqp).div (hhp.pow 2) fun z hz ↦ pow_ne_zero 2 (hhp_ne z hz))
  · exact (((((hhp.sub hHp).mul (((hhp.pow 2).add (hhp.mul hHp)).add (hHp.pow 2))).mul hhqp).div
        ((hhp.pow 3).mul (hHp.pow 3))
        fun z hz ↦ mul_ne_zero (pow_ne_zero 3 (hhp_ne z hz)) (pow_ne_zero 3 (hHp_ne z hz))).add
      ((hhq.mul hhqq).div (hhp.pow 2) fun z hz ↦ pow_ne_zero 2 (hhp_ne z hz))).sub
      (((hhq.pow 2).mul hhqp).div (hhp.pow 3) fun z hz ↦ pow_ne_zero 3 (hhp_ne z hz))
  · exact hhq.div hhp hhp_ne
  · exact (continuousOn_const.div (continuousOn_const.mul (hHp.pow 2))
        fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hHp_ne z hz))).sub
      ((continuousOn_const.add (hhq.pow 2)).div (continuousOn_const.mul (hhp.pow 2))
        fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp_ne z hz)))
  · exact ((hhqq.mul hhp).sub (hhq.mul hhqp)).div (hhp.pow 2)
      fun z hz ↦ pow_ne_zero 2 (hhp_ne z hz)
  · exact (hωs.neg.sub ((hhq.mul hhqp).div (hhp.pow 2)
        fun z hz ↦ pow_ne_zero 2 (hhp_ne z hz))).add
      (((continuousOn_const.add (hhq.pow 2)).mul hhpp).div (hhp.pow 3)
        fun z hz ↦ pow_ne_zero 3 (hhp_ne z hz))

private lemma abs_djFlux2Q_alg {B δ mH MH hpv Hp wq wqq wqp : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hmH : 0 < mH)
    (hhp_ge : δ ≤ hpv) (hhp_le : hpv ≤ B) (hhq_le : |wq| ≤ B)
    (hHp_ge : mH ≤ Hp) (hHp_le : Hp ≤ MH) :
    let wp := hpv - Hp
    let c3 := (B ^ 2 + B * MH + MH ^ 2) / (δ ^ 3 * mH ^ 3) + 1 / δ ^ 2 + B / δ ^ 3
    |wp * (hpv ^ 2 + hpv * Hp + Hp ^ 2) * wqp / (hpv ^ 3 * Hp ^ 3) +
        wq * wqq / hpv ^ 2 - wq ^ 2 * wqp / hpv ^ 3| ≤
      c3 * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
  intro wp c3
  have hhp_pos : 0 < hpv := hδ.trans_le hhp_ge
  have hHp_pos : 0 < Hp := hmH.trans_le hHp_ge
  have hMH_pos : 0 < MH := hHp_pos.trans_le hHp_le
  have hprod_nn : 0 ≤ (|wq| + |wp|) * (|wqq| + |wqp|) := by positivity
  have ht1 : |wp * (hpv ^ 2 + hpv * Hp + Hp ^ 2) * wqp / (hpv ^ 3 * Hp ^ 3)| ≤
      ((B ^ 2 + B * MH + MH ^ 2) / (δ ^ 3 * mH ^ 3)) * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
    have hfac_pos : 0 < hpv ^ 2 + hpv * Hp + Hp ^ 2 := by positivity
    have hfac_le : hpv ^ 2 + hpv * Hp + Hp ^ 2 ≤ B ^ 2 + B * MH + MH ^ 2 := by
      nlinarith [mul_le_mul hhp_le hHp_le hHp_pos.le hB]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hfac_pos,
      abs_of_pos (mul_pos (pow_pos hhp_pos 3) (pow_pos hHp_pos 3))]
    have hnum : |wp| * (hpv ^ 2 + hpv * Hp + Hp ^ 2) * |wqp| ≤
        (B ^ 2 + B * MH + MH ^ 2) * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
      have h1 : |wp| * |wqp| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
        mul_le_mul (by linarith [abs_nonneg wq]) (by linarith [abs_nonneg wqq])
          (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hfac_le h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      linarith
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hnum (mul_pos (pow_pos hδ 3) (pow_pos hmH 3))
      (mul_le_mul (pow_le_pow_left₀ hδ.le hhp_ge 3) (pow_le_pow_left₀ hmH.le hHp_ge 3)
        (pow_nonneg hmH.le 3) (pow_nonneg hhp_pos.le 3))
  have ht2 : |wq * wqq / hpv ^ 2| ≤ (1 / δ ^ 2) * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hhp_pos), one_div_mul_eq_div]
    have h1 : |wq| * |wqq| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
      mul_le_mul (by linarith [abs_nonneg wp]) (by linarith [abs_nonneg wqp])
        (abs_nonneg _) (by positivity)
    exact div_le_div₀ hprod_nn h1 (sq_pos_of_pos hδ) (by nlinarith)
  have ht3 : |wq ^ 2 * wqp / hpv ^ 3| ≤ (B / δ ^ 3) * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (pow_pos hhp_pos 3), div_mul_eq_mul_div]
    have h1 : |wq| ^ 2 * |wqp| ≤ B * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
      have h1a : |wq| ^ 2 ≤ B * |wq| := by nlinarith [abs_nonneg wq]
      have h1b : |wq| * |wqp| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
        mul_le_mul (by linarith [abs_nonneg wp]) (by linarith [abs_nonneg wqq])
          (abs_nonneg _) (by positivity)
      have h1c := mul_le_mul_of_nonneg_right h1a (abs_nonneg wqp)
      have h1d := mul_le_mul_of_nonneg_left h1b hB
      linarith
    exact div_le_div₀ (mul_nonneg hB hprod_nn) h1 (pow_pos hδ 3) (pow_le_pow_left₀ hδ.le hhp_ge 3)
  have htr1 := abs_sub
    (wp * (hpv ^ 2 + hpv * Hp + Hp ^ 2) * wqp / (hpv ^ 3 * Hp ^ 3) + wq * wqq / hpv ^ 2)
    (wq ^ 2 * wqp / hpv ^ 3)
  have htr2 := abs_add_le
    (wp * (hpv ^ 2 + hpv * Hp + Hp ^ 2) * wqp / (hpv ^ 3 * Hp ^ 3)) (wq * wqq / hpv ^ 2)
  dsimp only [c3]
  linarith

private lemma abs_djQuadRem_alg {B MH Mω hpv Hp wq wqq wqp ωv : ℝ}
    (hB : 0 ≤ B) (hMω : 0 ≤ Mω) (hhp_pos : 0 < hpv) (hhp_le : hpv ≤ B)
    (hhq_le : |wq| ≤ B) (hHp_pos : 0 < Hp) (hHp_le : Hp ≤ MH) (hω_le : |ωv| ≤ Mω) :
    let wp := hpv - Hp
    let c4 := (MH ^ 2 * B + (B + MH) + 2 * B) + Mω * ((B + 2 * MH) + MH ^ 2 * (3 * B + 2 * MH))
    |((Hp ^ 2 * wq ^ 2 - wp * (hpv + Hp)) * wqq + 2 * hpv * wq * wqp +
        ωv * (wp ^ 2 * (hpv + 2 * Hp) - wq ^ 2 * Hp ^ 2 * (3 * hpv - 2 * Hp))) /
        (1 + wq ^ 2)| ≤
      c4 * ((|wq| + |wp|) * (|wqq| + |wqp|) + (wq ^ 2 + wp ^ 2)) := by
  intro wp c4
  have hMH_pos : 0 < MH := hHp_pos.trans_le hHp_le
  have hden_ge : 1 ≤ 1 + wq ^ 2 := by nlinarith [sq_nonneg wq]
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 + wq ^ 2)]
  refine (div_le_self (abs_nonneg _) hden_ge).trans ?_
  have h1 := abs_add_le ((Hp ^ 2 * wq ^ 2 - wp * (hpv + Hp)) * wqq + 2 * hpv * wq * wqp)
    (ωv * (wp ^ 2 * (hpv + 2 * Hp) - wq ^ 2 * Hp ^ 2 * (3 * hpv - 2 * Hp)))
  have h2 := abs_add_le ((Hp ^ 2 * wq ^ 2 - wp * (hpv + Hp)) * wqq) (2 * hpv * wq * wqp)
  have h3 : |(Hp ^ 2 * wq ^ 2 - wp * (hpv + Hp)) * wqq| ≤
      |Hp ^ 2 * wq ^ 2 * wqq| + |wp * (hpv + Hp) * wqq| := by
    rw [sub_mul]; exact abs_sub _ _
  have h4 : |ωv * (wp ^ 2 * (hpv + 2 * Hp) - wq ^ 2 * Hp ^ 2 * (3 * hpv - 2 * Hp))| ≤
      |ωv| * (wp ^ 2 * (hpv + 2 * Hp) + wq ^ 2 * Hp ^ 2 * |3 * hpv - 2 * Hp|) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_mul, abs_of_nonneg (by positivity)]
  have hq_qq : |wq| * |wqq| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
    mul_le_mul (by linarith [abs_nonneg wp]) (by linarith [abs_nonneg wqp])
      (abs_nonneg _) (by positivity)
  have hp_qq : |wp| * |wqq| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
    mul_le_mul (by linarith [abs_nonneg wq]) (by linarith [abs_nonneg wqp])
      (abs_nonneg _) (by positivity)
  have hq_qp : |wq| * |wqp| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
    mul_le_mul (by linarith [abs_nonneg wp]) (by linarith [abs_nonneg wqq])
      (abs_nonneg _) (by positivity)
  have hH2 : Hp ^ 2 ≤ MH ^ 2 := by nlinarith
  have ha1 : |Hp ^ 2 * wq ^ 2 * wqq| ≤ (MH ^ 2 * B) * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hHp_pos), abs_pow]
    have hwq2 : |wq| ^ 2 ≤ B * |wq| := by nlinarith [abs_nonneg wq]
    have hm1 := mul_le_mul hH2 hwq2 (sq_nonneg _) (sq_nonneg _)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (abs_nonneg wqq)
    have hm3 := mul_le_mul_of_nonneg_left hq_qq (mul_nonneg (sq_nonneg MH) hB)
    linarith
  have ha2 : |wp * (hpv + Hp) * wqq| ≤ (B + MH) * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < hpv + Hp)]
    have hm1 := mul_le_mul_of_nonneg_left (show hpv + Hp ≤ B + MH by linarith) (abs_nonneg wp)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (abs_nonneg wqq)
    have hm3 := mul_le_mul_of_nonneg_left hp_qq (by linarith : 0 ≤ B + MH)
    linarith
  have ha3 : |2 * hpv * wq * wqp| ≤ (2 * B) * ((|wq| + |wp|) * (|wqq| + |wqp|)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * hpv)]
    have hm1 := mul_le_mul_of_nonneg_right (show 2 * hpv ≤ 2 * B by linarith)
      (mul_nonneg (abs_nonneg wq) (abs_nonneg wqp))
    have hm2 := mul_le_mul_of_nonneg_left hq_qp (by linarith : 0 ≤ 2 * B)
    linarith
  have ha4 : |ωv| * (wp ^ 2 * (hpv + 2 * Hp) + wq ^ 2 * Hp ^ 2 * |3 * hpv - 2 * Hp|) ≤
      Mω * ((B + 2 * MH) + MH ^ 2 * (3 * B + 2 * MH)) * (wq ^ 2 + wp ^ 2) := by
    have h32 : |3 * hpv - 2 * Hp| ≤ 3 * B + 2 * MH := by rw [abs_le]; constructor <;> linarith
    have hm1 : wp ^ 2 * (hpv + 2 * Hp) ≤ (B + 2 * MH) * wp ^ 2 := by nlinarith [sq_nonneg wp]
    have hm2 : wq ^ 2 * Hp ^ 2 * |3 * hpv - 2 * Hp| ≤ (MH ^ 2 * (3 * B + 2 * MH)) * wq ^ 2 := by
      have ha := mul_le_mul hH2 h32 (abs_nonneg _) (sq_nonneg MH)
      have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg wq)
      linarith
    have hsum : wp ^ 2 * (hpv + 2 * Hp) + wq ^ 2 * Hp ^ 2 * |3 * hpv - 2 * Hp| ≤
        ((B + 2 * MH) + MH ^ 2 * (3 * B + 2 * MH)) * (wq ^ 2 + wp ^ 2) := by
      nlinarith [sq_nonneg wp, sq_nonneg wq, show 0 ≤ B + 2 * MH by linarith,
        show 0 ≤ MH ^ 2 * (3 * B + 2 * MH) by positivity]
    have hmul := mul_le_mul hω_le hsum (by positivity) hMω
    linarith
  have hcomb : (MH ^ 2 * B + (B + MH) + 2 * B) * ((|wq| + |wp|) * (|wqq| + |wqp|)) +
      Mω * ((B + 2 * MH) + MH ^ 2 * (3 * B + 2 * MH)) * (wq ^ 2 + wp ^ 2) ≤
      c4 * ((|wq| + |wp|) * (|wqq| + |wqp|) + (wq ^ 2 + wp ^ 2)) := by
    dsimp only [c4]
    nlinarith [show 0 ≤ (|wq| + |wp|) * (|wqq| + |wqp|) by positivity,
      show 0 ≤ wq ^ 2 + wp ^ 2 by positivity,
      show 0 ≤ MH ^ 2 * B + (B + MH) + 2 * B by positivity,
      show 0 ≤ Mω * ((B + 2 * MH) + MH ^ 2 * (3 * B + 2 * MH)) by positivity]
  linarith

/-- Global pointwise quadratic bounds for `(djFlux1, djFlux2, djFlux1Q, djFlux2Q, djQuadRem)` on
$\overline{S}$. -/
theorem exists_djFlux_quad_bounds {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    ∃ C_F > 0, ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      let Ω := vorticityPrimitive ω
      let wq := stripDerivQ h q p
      let wp := stripDerivP h q p - laminarDerivProfile Ω s p
      let wqq := stripDerivQQ h q p
      let wqp := stripDerivQP h q p
      |djFlux1 Ω s h q p| ≤ C_F * (wq ^ 2 + wp ^ 2) ∧
      |djFlux2 Ω s h q p| ≤ C_F * (wq ^ 2 + wp ^ 2) ∧
      |djFlux1Q Ω s h q p| ≤ C_F * (|wq| + |wp|) * (|wqq| + |wqp|) ∧
      |djFlux2Q Ω s h q p| ≤ C_F * (|wq| + |wp|) * (|wqq| + |wqp|) ∧
      |djQuadRem ω s h q p| ≤ C_F * ((|wq| + |wp|) * (|wqq| + |wqp|) + (wq ^ 2 + wp ^ 2)) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  obtain ⟨B, _, hB, _, hbdd, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  obtain ⟨Mω, hMω, hbω⟩ := hω.exists_abs_le
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let mH : ℝ := laminarDerivProfile Ω s pmin
  let MH : ℝ := laminarDerivProfile Ω s pmax
  have hmH_pos : 0 < mH := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  have hMH_pos : 0 < MH := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  let c1 : ℝ := 1 / (δ * mH) + 1 / δ ^ 2
  let c2 : ℝ := (2 * B + MH) / (2 * δ ^ 2 * mH ^ 3) + 1 / (2 * δ ^ 2)
  let c3 : ℝ := (B ^ 2 + B * MH + MH ^ 2) / (δ ^ 3 * mH ^ 3) + 1 / δ ^ 2 + B / δ ^ 3
  let c4 : ℝ := (MH ^ 2 * B + (B + MH) + 2 * B) + Mω * ((B + 2 * MH) + MH ^ 2 * (3 * B + 2 * MH))
  let C_F : ℝ := max 1 (max (max c1 c2) (max c3 c4))
  have hCF_pos : 0 < C_F := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc1_le : c1 ≤ C_F := (le_max_left c1 c2).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hc2_le : c2 ≤ C_F := (le_max_right c1 c2).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hc3_le : c3 ≤ C_F := (le_max_left c3 c4).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc4_le : c4 ≤ C_F := (le_max_right c3 c4).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_F, hCF_pos, fun q p hp ↦ ?_⟩
  have hhp_ge : δ ≤ stripDerivP h q p := hδ_le (q, p) ⟨mem_univ _, hp⟩
  have hhp_pos : 0 < stripDerivP h q p := hδ.trans_le hhp_ge
  have hhp_le : stripDerivP h q p ≤ B := (le_abs_self _).trans (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.1
  have hhq_le : |stripDerivQ h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.1
  have hHp_ge : mH ≤ laminarDerivProfile Ω s p := hpmin hp
  have hHp_pos : 0 < laminarDerivProfile Ω s p := hmH_pos.trans_le hHp_ge
  have hHp_le : laminarDerivProfile Ω s p ≤ MH := hpmax hp
  have hω_le : |ω p| ≤ Mω := hbω p hp
  set wq := stripDerivQ h q p
  set wp := stripDerivP h q p - laminarDerivProfile Ω s p
  set wqq := stripDerivQQ h q p
  set wqp := stripDerivQP h q p
  have hwp_wq : |wp| * |wq| ≤ wq ^ 2 + wp ^ 2 := by
    have hsq := sq_nonneg (|wp| - |wq|); nlinarith [sq_abs wp, sq_abs wq]
  have hprod_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * |wp| * |wqq| + b * |wq| * |wqp| ≤ (a + b) * (|wq| + |wp|) * (|wqq| + |wqp|) := by
    intro a b ha hb
    have h1 : |wp| * |wqq| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
      mul_le_mul (by linarith [abs_nonneg wq]) (by linarith [abs_nonneg wqp])
        (abs_nonneg _) (by positivity)
    have h2 : |wq| * |wqp| ≤ (|wq| + |wp|) * (|wqq| + |wqp|) :=
      mul_le_mul (by linarith [abs_nonneg wp]) (by linarith [abs_nonneg wqq])
        (abs_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [djFlux1]
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hhp_pos hHp_pos)]
    have hdiv : |wp| * |wq| / (stripDerivP h q p * laminarDerivProfile Ω s p) ≤
        (1 / (δ * mH)) * (|wp| * |wq|) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hmH_pos)
        (mul_le_mul hhp_ge hHp_ge hmH_pos.le hhp_pos.le)
    have hc : 1 / (δ * mH) ≤ C_F :=
      le_trans (by dsimp only [c1]; linarith [show (0 : ℝ) ≤ 1 / δ ^ 2 by positivity]) hc1_le
    calc |wp| * |wq| / (stripDerivP h q p * laminarDerivProfile Ω s p)
        ≤ (1 / (δ * mH)) * (|wp| * |wq|) := hdiv
      _ ≤ (1 / (δ * mH)) * (wq ^ 2 + wp ^ 2) := mul_le_mul_of_nonneg_left hwp_wq (by positivity)
      _ ≤ C_F * (wq ^ 2 + wp ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [abs_of_nonneg (djFlux2_nonneg hhp_pos hHp_pos)]
    dsimp only [djFlux2]
    have ht1 : wp ^ 2 * (2 * stripDerivP h q p + laminarDerivProfile Ω s p) /
        (2 * stripDerivP h q p ^ 2 * laminarDerivProfile Ω s p ^ 3) ≤
        ((2 * B + MH) / (2 * δ ^ 2 * mH ^ 3)) * wp ^ 2 := by
      rw [div_mul_eq_mul_div, mul_comm (2 * B + MH)]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg wp))
        (by positivity) (mul_le_mul (by nlinarith) (pow_le_pow_left₀ hmH_pos.le hHp_ge 3)
          (by positivity) (by positivity))
    have ht2 : wq ^ 2 / (2 * stripDerivP h q p ^ 2) ≤ (1 / (2 * δ ^ 2)) * wq ^ 2 := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg wq) (by positivity) (by nlinarith)
    have hsum : ((2 * B + MH) / (2 * δ ^ 2 * mH ^ 3)) * wp ^ 2 + (1 / (2 * δ ^ 2)) * wq ^ 2 ≤
        c2 * (wq ^ 2 + wp ^ 2) := by
      dsimp only [c2]
      nlinarith [sq_nonneg wq, sq_nonneg wp,
        show (0 : ℝ) ≤ (2 * B + MH) / (2 * δ ^ 2 * mH ^ 3) by positivity,
        show (0 : ℝ) ≤ 1 / (2 * δ ^ 2) by positivity]
    calc _ ≤ c2 * (wq ^ 2 + wp ^ 2) := by linarith
      _ ≤ C_F * (wq ^ 2 + wp ^ 2) := mul_le_mul_of_nonneg_right hc2_le (by positivity)
  · dsimp only [djFlux1Q]
    have ht1 : |wp * wqq / (stripDerivP h q p * laminarDerivProfile Ω s p)| ≤
        (1 / (δ * mH)) * |wp| * |wqq| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hhp_pos hHp_pos), mul_assoc, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hmH_pos)
        (mul_le_mul hhp_ge hHp_ge hmH_pos.le hhp_pos.le)
    have ht2 : |wq * wqp / stripDerivP h q p ^ 2| ≤ (1 / δ ^ 2) * |wq| * |wqp| := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hhp_pos), mul_assoc, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ) (by nlinarith)
    have htri := abs_add_le (wp * wqq / (stripDerivP h q p * laminarDerivProfile Ω s p))
      (wq * wqp / stripDerivP h q p ^ 2)
    have hle := hprod_le (1 / (δ * mH)) (1 / δ ^ 2) (by positivity) (by positivity)
    have hmul : c1 * (|wq| + |wp|) * (|wqq| + |wqp|) ≤ C_F * (|wq| + |wp|) * (|wqq| + |wqp|) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hc1_le (by positivity)
    linarith
  · have h1 := abs_djFlux2Q_alg hB hδ hmH_pos hhp_ge hhp_le hhq_le hHp_ge hHp_le
      (wqq := wqq) (wqp := wqp)
    have h2 : c3 * ((|wq| + |wp|) * (|wqq| + |wqp|)) ≤ C_F * (|wq| + |wp|) * (|wqq| + |wqp|) := by
      rw [mul_assoc C_F]
      exact mul_le_mul_of_nonneg_right hc3_le (by positivity)
    exact h1.trans h2
  · have h1 := abs_djQuadRem_alg hB hMω hhp_pos hhp_le hhq_le hHp_pos hHp_le hω_le
      (wqq := wqq) (wqp := wqp)
    have h2 := mul_le_mul_of_nonneg_right hc4_le
      (show 0 ≤ (|wq| + |wp|) * (|wqq| + |wqp|) + (wq ^ 2 + wp ^ 2) by positivity)
    exact h1.trans h2

end DubreilJacotinFlux

/-! ### Strip tail Lipschitz lemma and sub-$\lambda_1$ exponential bootstrap -/

section TailLipschitzAndSecondP

/-- A $C^1(\overline{S})$ function whose partial derivatives are bounded by $M \ge 0$ on
$[Q_0, \infty) \times [0, 1]$ is $M$-Lipschitz on $[Q_0, \infty) \times [0, 1]$. -/
theorem lipschitz_on_tail_of_contDiffOn_one {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) closedUnitStrip)
    {Q₀ M : ℝ}
    (hbq : ∀ q ≥ Q₀, ∀ p ∈ Icc (0 : ℝ) 1, |stripDerivQ g q p| ≤ M)
    (hbp : ∀ q ≥ Q₀, ∀ p ∈ Icc (0 : ℝ) 1, |stripDerivP g q p| ≤ M) :
    ∀ q₁ q₂ p₁ p₂ : ℝ, Q₀ ≤ q₁ → Q₀ ≤ q₂ → p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |g q₁ p₁ - g q₂ p₂| ≤ M * (|q₁ - q₂| + |p₁ - p₂|) := by
  intro q₁ q₂ p₁ p₂ hq₁ hq₂ hp₁ hp₂
  have hhoriz : |g q₁ p₁ - g q₂ p₁| ≤ M * |q₁ - q₂| := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ g t p₁)
        (fun t ↦ stripDerivQ g t p₁) hlt
        (fun t _ ↦ (hasDerivAt_q_of_contDiffOn_one hg hp₁ (q := t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_q_of_contDiffOn_one hg hp₁ (q := t))
      have heq : g q₁ p₁ - g q₂ p₁ = -stripDerivQ g ξ p₁ * (q₂ - q₁) := by
        have hne : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [eq_div_iff hne] at hslope; linarith
      rw [heq, abs_mul, abs_neg, abs_sub_comm q₁ q₂, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbq ξ (hq₁.trans hξ.1.le) p₁ hp₁) (sub_pos.mpr hlt).le
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ g t p₁)
        (fun t ↦ stripDerivQ g t p₁) hgt
        (fun t _ ↦ (hasDerivAt_q_of_contDiffOn_one hg hp₁ (q := t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_q_of_contDiffOn_one hg hp₁ (q := t))
      have heq : g q₁ p₁ - g q₂ p₁ = stripDerivQ g ξ p₁ * (q₁ - q₂) := by
        have hne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
        rw [eq_div_iff hne] at hslope; linarith
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
      exact mul_le_mul_of_nonneg_right (hbq ξ (hq₂.trans hξ.1.le) p₁ hp₁) (sub_pos.mpr hgt).le
  have hvert : |g q₂ p₁ - g q₂ p₂| ≤ M * |p₁ - p₂| := by
    have hslice := contDiffOn_slice_p_of_contDiffOn_one hg q₂
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · have hsub : Icc p₁ p₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp₁.1 hp₂.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ g q₂ τ)
        (fun τ ↦ stripDerivP g q₂ τ) hlt (hslice.continuousOn.mono hsub)
        (fun τ hτ ↦ (hasDerivWithinAt_p_of_contDiffOn_one hg (hsub (Ioo_subset_Icc_self hτ))
          (q := q₂)).hasDerivAt (Icc_mem_nhds (hp₁.1.trans_lt hτ.1) (hτ.2.trans_le hp₂.2)))
      have heq : g q₂ p₁ - g q₂ p₂ = -stripDerivP g q₂ ξ * (p₂ - p₁) := by
        have hne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [eq_div_iff hne] at hslope; linarith
      rw [heq, abs_mul, abs_neg, abs_sub_comm p₁ p₂, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbp q₂ hq₂ ξ (hsub (Ioo_subset_Icc_self hξ)))
        (sub_pos.mpr hlt).le
    · simp
    · have hsub : Icc p₂ p₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp₂.1 hp₁.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ g q₂ τ)
        (fun τ ↦ stripDerivP g q₂ τ) hgt (hslice.continuousOn.mono hsub)
        (fun τ hτ ↦ (hasDerivWithinAt_p_of_contDiffOn_one hg (hsub (Ioo_subset_Icc_self hτ))
          (q := q₂)).hasDerivAt (Icc_mem_nhds (hp₂.1.trans_lt hτ.1) (hτ.2.trans_le hp₁.2)))
      have heq : g q₂ p₁ - g q₂ p₂ = stripDerivP g q₂ ξ * (p₁ - p₂) := by
        have hne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
        rw [eq_div_iff hne] at hslope; linarith
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
      exact mul_le_mul_of_nonneg_right (hbp q₂ hq₂ ξ (hsub (Ioo_subset_Icc_self hξ)))
        (sub_pos.mpr hgt).le
  have htri : |g q₁ p₁ - g q₂ p₂| ≤ |g q₁ p₁ - g q₂ p₁| + |g q₂ p₁ - g q₂ p₂| := by
    simpa [sub_add_sub_cancel] using abs_add_le (g q₁ p₁ - g q₂ p₁) (g q₂ p₁ - g q₂ p₂)
  linarith

private lemma wpp_sq_alg {wpp wq wp wqq wqp Hp ωv qrem MH Mω CF M1 : ℝ}
    (hHp_pos : 0 < Hp) (hHp_le : Hp ≤ MH) (hω_le : |ωv| ≤ Mω) (hMω : 0 ≤ Mω)
    (hCF_pos : 0 < CF) (hsum_le : |wq| + |wp| ≤ M1)
    (h2p : wpp + Hp ^ 2 * wqq - 3 * ωv * Hp ^ 2 * wp = qrem)
    (hqrem : |qrem| ≤ CF * ((|wq| + |wp|) * (|wqq| + |wqp|) + (wq ^ 2 + wp ^ 2))) :
    wpp ^ 2 ≤ 4 * (MH ^ 2 + 3 * Mω * MH ^ 2 + CF * M1) ^ 2 *
      (wq ^ 2 + wp ^ 2 + wqq ^ 2 + wqp ^ 2) := by
  have hMH_nn : 0 ≤ MH := hHp_pos.le.trans hHp_le
  have hM1_nn : 0 ≤ M1 := (add_nonneg (abs_nonneg wq) (abs_nonneg wp)).trans hsum_le
  set K : ℝ := MH ^ 2 + 3 * Mω * MH ^ 2 + CF * M1
  have hK_nn : 0 ≤ K := by positivity
  have hrem_lin : |qrem| ≤ CF * M1 * (|wq| + |wp| + |wqq| + |wqp|) := by
    have h1 : (|wq| + |wp|) * (|wqq| + |wqp|) ≤ M1 * (|wqq| + |wqp|) :=
      mul_le_mul_of_nonneg_right hsum_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have h2 : wq ^ 2 + wp ^ 2 ≤ M1 * (|wq| + |wp|) := by
      have ha : wq ^ 2 ≤ M1 * |wq| := by
        rw [← sq_abs wq, sq]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg wp]) (abs_nonneg wq)
      have hb : wp ^ 2 ≤ M1 * |wp| := by
        rw [← sq_abs wp, sq]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg wq]) (abs_nonneg wp)
      linarith
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCF_pos.le
    linarith
  have hwpp_eq : wpp = -(Hp ^ 2 * wqq) + 3 * ωv * Hp ^ 2 * wp + qrem := by linarith
  have habs : |wpp| ≤ K * (|wq| + |wp| + |wqq| + |wqp|) := by
    rw [hwpp_eq]
    have htri1 := abs_add_le (-(Hp ^ 2 * wqq) + 3 * ωv * Hp ^ 2 * wp) qrem
    have htri2 := abs_add_le (-(Hp ^ 2 * wqq)) (3 * ωv * Hp ^ 2 * wp)
    have hHp2 : Hp ^ 2 ≤ MH ^ 2 := by nlinarith
    have h1 : |-(Hp ^ 2 * wqq)| ≤ MH ^ 2 * |wqq| := by
      rw [abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hHp_pos)]
      exact mul_le_mul_of_nonneg_right hHp2 (abs_nonneg _)
    have h2 : |3 * ωv * Hp ^ 2 * wp| ≤ (3 * Mω * MH ^ 2) * |wp| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (sq_pos_of_pos hHp_pos)]
      have h2a := mul_le_mul hω_le hHp2 (sq_nonneg Hp) hMω
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h1' : MH ^ 2 * |wqq| ≤ MH ^ 2 * (|wq| + |wp| + |wqq| + |wqp|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg wq, abs_nonneg wp, abs_nonneg wqp])
        (sq_nonneg MH)
    have h2' : (3 * Mω * MH ^ 2) * |wp| ≤ (3 * Mω * MH ^ 2) * (|wq| + |wp| + |wqq| + |wqp|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg wq, abs_nonneg wqq, abs_nonneg wqp])
        (by positivity)
    linarith
  have hsq4 : (|wq| + |wp| + |wqq| + |wqp|) ^ 2 ≤ 4 * (wq ^ 2 + wp ^ 2 + wqq ^ 2 + wqp ^ 2) := by
    have ha := sq_nonneg (|wq| - |wp|); have hb := sq_nonneg (|wq| - |wqq|)
    have hc := sq_nonneg (|wq| - |wqp|); have hd := sq_nonneg (|wp| - |wqq|)
    have he := sq_nonneg (|wp| - |wqp|); have hf := sq_nonneg (|wqq| - |wqp|)
    rw [← sq_abs wq, ← sq_abs wp, ← sq_abs wqq, ← sq_abs wqp]
    linarith
  have hsq : wpp ^ 2 ≤ (K * (|wq| + |wp| + |wqq| + |wqp|)) ^ 2 := by
    rw [← sq_abs wpp]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [mul_pow] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq4 (sq_nonneg K)
  linarith

/-- Helper: unit-box integral of $w_{pp}^2$ bounded by unit-box integrals of
$w_q^2, w_p^2, w_{qq}^2, w_{qp}^2$ via `djSecondP_eq`. -/
theorem box_wpp_sq_le {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    ∃ C_pp > 0, ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      (stripDerivPP h q p - ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) ^ 2 ≤
        C_pp * (stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2 +
          stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  obtain ⟨B, _, hB, _, hbdd, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨Mω, hMω, hbω⟩ := hω.exists_abs_le
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ (continuousOn_laminarDerivProfile hΩ hs)
  let MH : ℝ := laminarDerivProfile Ω s pmax
  have hMH_pos : 0 < MH := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  let M1 : ℝ := 2 * B + MH
  have hM1_nn : 0 ≤ M1 := by positivity
  refine ⟨4 * (MH ^ 2 + 3 * Mω * MH ^ 2 + C_F * M1) ^ 2, by positivity, fun q p hp ↦ ?_⟩
  have hHp_pos := laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_le : laminarDerivProfile Ω s p ≤ MH := hpmax hp
  have hsum_le : |stripDerivQ h q p| +
      |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ M1 := by
    have hhq_le : |stripDerivQ h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.1
    have hhp_le : |stripDerivP h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.1
    have hwp_le : |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ B + MH :=
      (abs_sub _ _).trans (by rw [abs_of_pos hHp_pos]; linarith [hHp_le])
    dsimp only [M1]; linarith
  exact wpp_sq_alg hHp_pos hHp_le (hbω p hp) hMω hCF_pos hsum_le
    (djSecondP_eq hω hh (s := s) (q := q) hp) (hCF q p hp).2.2.2.2

/-- Continuity of $q \mapsto \int_0^1 F(q, p)\,dp$ from any `ContinuousOn` witness on
$[a, b] \times [0, 1]$ agreeing pointwise with $F$. -/
theorem continuousOn_intervalIntegral_p_of_eq {F : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc (0 : ℝ) 1)) (heq : ∀ q p, g (q, p) = F q p) :
    ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, F q p) (Icc a b) :=
  continuousOn_intervalIntegral_p (hg.congr fun z _ ↦ by rcases z with ⟨q, p⟩; exact (heq q p).symm)

end TailLipschitzAndSecondP

end WaterWave
