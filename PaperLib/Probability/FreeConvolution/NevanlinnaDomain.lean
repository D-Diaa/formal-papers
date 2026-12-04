module

public import TauCeti.Analysis.Complex.Pick.Nevanlinna

/-!
# Inversion Domain and Boundary Profile of the Nevanlinna Difference Function

This module defines the Nevanlinna difference function
`H(z) = a + b z - ∫ TauCeti.nevanlinnaKernel z s ∂ρ = a + b z + ∫ (1 + s z) / (z - s) ∂ρ`
on `ℂ⁺` for `a ∈ ℝ`, `b > 0`, and a nonzero finite Borel measure `ρ` on `ℝ`, together with its
associated Poisson–Nevanlinna integral `ℐ_x(y)`, singular Nevanlinna integral `g(x)`, boundary
height profile `f(x)`, positivity set `V`, and inversion domain `Ω`, following
Belinschi–Bercovici (2005) and Huang–Wang (2022). It establishes the monotonicity, boundary limits,
and vanishing criterion for `ℐ_x(y)` and `g(x)`, the continuity of `f` and lower semicontinuity of
`g`, and the epigraph, boundary, homeomorphism, and connectedness structure of `Ω`.

## Main declarations

* `ProbabilityTheory.nevanlinnaDifference`, `ProbabilityTheory.poissonNevanlinnaIntegral`,
  `ProbabilityTheory.singularNevanlinnaIntegral`: the Nevanlinna difference `H(z)`, the
  Poisson–Nevanlinna integral `ℐ_x(y)`, and the singular Nevanlinna integral `g(x)`.
* `ProbabilityTheory.inversionHeight`, `ProbabilityTheory.inversionPosSet`,
  `ProbabilityTheory.inversionDomain`: the boundary height profile `f(x)`, its positivity set `V`,
  and the inversion domain `Ω`.
* `ProbabilityTheory.im_nevanlinnaDifference`,
  `ProbabilityTheory.differentiableOn_nevanlinnaDifference`: imaginary-part identity and holomorphy
  of `H` on `ℂ⁺`.
* `ProbabilityTheory.continuousOn_poissonNevanlinnaIntegral`,
  `ProbabilityTheory.strictAntiOn_poissonNevanlinnaIntegral`,
  `ProbabilityTheory.tendsto_poissonNevanlinnaIntegral_atTop`,
  `ProbabilityTheory.tendsto_poissonNevanlinnaIntegral_nhdsGT_zero`,
  `ProbabilityTheory.singularNevanlinnaIntegral_eq_iSup`,
  `ProbabilityTheory.singularNevanlinnaIntegral_pos`,
  `ProbabilityTheory.measure_Ioo_eq_zero_of_iSup_singularNevanlinnaIntegral_lt_top`: continuity,
  monotonicity, boundary limits, positivity, and vanishing criterion for `ℐ_x(y)` and `g(x)`.
* `ProbabilityTheory.poissonNevanlinnaIntegral_inversionHeight`,
  `ProbabilityTheory.inversionPosSet_eq`,
  `ProbabilityTheory.lowerSemicontinuous_singularNevanlinnaIntegral`,
  `ProbabilityTheory.continuous_inversionHeight`: regularity and level-set properties of `f` and
  `g`.
* `ProbabilityTheory.inversionDomain_eq`, `ProbabilityTheory.isOpen_inversionDomain`,
  `ProbabilityTheory.closure_inversionDomain_eq`, `ProbabilityTheory.frontier_inversionDomain_eq`,
  `ProbabilityTheory.inversionDomainHomeomorphUHP`, `ProbabilityTheory.isConnected_inversionDomain`:
  epigraph characterization, topology, homeomorphism to `ℂ⁺`, and connectedness of `Ω`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Core Definitions and Basic API -/

/-- The Nevanlinna difference function `H(z) = a + b z - ∫ TauCeti.nevanlinnaKernel z s ∂ρ`. -/
def nevanlinnaDifference (a b : ℝ) (ρ : Measure ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) + (b : ℂ) * z - ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ

/-- Definitional unfolding of `nevanlinnaDifference`. -/
theorem nevanlinnaDifference_def (a b : ℝ) (ρ : Measure ℝ) (z : ℂ) :
    nevanlinnaDifference a b ρ z =
      (a : ℂ) + (b : ℂ) * z - ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ := by
  rw [nevanlinnaDifference]

/-- Integral representation `H(z) = a + b z + ∫ (1 + s z) / (z - s) ∂ρ`. -/
theorem nevanlinnaDifference_eq_add_integral (a b : ℝ) (ρ : Measure ℝ) (z : ℂ) :
    nevanlinnaDifference a b ρ z =
      (a : ℂ) + (b : ℂ) * z + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂ρ := by
  rw [nevanlinnaDifference_def, sub_eq_add_neg, ← integral_neg]
  congr 2; ext s; rw [TauCeti.nevanlinnaKernel_def, ← div_neg, neg_sub]

/-- The Poisson–Nevanlinna integral `ℐ_x(y) = ∫ (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) ∂ρ`. -/
def poissonNevanlinnaIntegral (ρ : Measure ℝ) (x y : ℝ) : ℝ :=
  ∫ s, (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) ∂ρ

/-- Definitional unfolding of `poissonNevanlinnaIntegral`. -/
theorem poissonNevanlinnaIntegral_def (ρ : Measure ℝ) (x y : ℝ) :
    poissonNevanlinnaIntegral ρ x y = ∫ s, (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) ∂ρ := by
  rw [poissonNevanlinnaIntegral]

/-- The singular Nevanlinna integral
`g(x) = ∫⁻ s, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((x - s) ^ 2) ∂ρ`. -/
def singularNevanlinnaIntegral (ρ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((x - s) ^ 2) ∂ρ

/-- Definitional unfolding of `singularNevanlinnaIntegral`. -/
theorem singularNevanlinnaIntegral_def (ρ : Measure ℝ) (x : ℝ) :
    singularNevanlinnaIntegral ρ x =
      ∫⁻ s, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((x - s) ^ 2) ∂ρ := by
  rw [singularNevanlinnaIntegral]

/-- The inversion height function `f(x) = sInf {y : ℝ | 0 < y ∧ ℐ_x(y) < b}`. -/
def inversionHeight (b : ℝ) (ρ : Measure ℝ) (x : ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ poissonNevanlinnaIntegral ρ x y < b}

/-- Definitional unfolding of `inversionHeight`. -/
theorem inversionHeight_def (b : ℝ) (ρ : Measure ℝ) (x : ℝ) :
    inversionHeight b ρ x = sInf {y : ℝ | 0 < y ∧ poissonNevanlinnaIntegral ρ x y < b} := by
  rw [inversionHeight]

/-- The positive set `V = {x : ℝ | 0 < f(x)}` of the inversion height function. -/
def inversionPosSet (b : ℝ) (ρ : Measure ℝ) : Set ℝ := {x : ℝ | 0 < inversionHeight b ρ x}

/-- Definitional unfolding of `inversionPosSet`. -/
theorem inversionPosSet_def (b : ℝ) (ρ : Measure ℝ) :
    inversionPosSet b ρ = {x : ℝ | 0 < inversionHeight b ρ x} := by
  rw [inversionPosSet]

/-- Membership characterization for `inversionPosSet`. -/
@[simp, grind =] theorem mem_inversionPosSet_iff {b : ℝ} {ρ : Measure ℝ} {x : ℝ} :
    x ∈ inversionPosSet b ρ ↔ 0 < inversionHeight b ρ x := by
  rw [inversionPosSet]; rfl

/-- The inversion domain `Ω = {z ∈ ℂ⁺ | 0 < (nevanlinnaDifference a b ρ z).im}`. -/
def inversionDomain (a b : ℝ) (ρ : Measure ℝ) : Set ℂ :=
  {z ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < (nevanlinnaDifference a b ρ z).im}

/-- Definitional unfolding of `inversionDomain`. -/
theorem inversionDomain_def (a b : ℝ) (ρ : Measure ℝ) :
    inversionDomain a b ρ =
      {z ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < (nevanlinnaDifference a b ρ z).im} := by
  rw [inversionDomain]

/-- Membership characterization for `inversionDomain`. -/
@[simp, grind =] theorem mem_inversionDomain_iff {a b : ℝ} {ρ : Measure ℝ} {z : ℂ} :
    z ∈ inversionDomain a b ρ ↔ 0 < z.im ∧ 0 < (nevanlinnaDifference a b ρ z).im := by
  rw [inversionDomain]; rfl

private lemma norm_ofReal_sub_sq (s : ℝ) (z : ℂ) :
    ‖(s : ℂ) - z‖ ^ 2 = (z.re - s) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, zero_sub]; ring

private lemma poissonIntegrand_nonneg (x y s : ℝ) :
    0 ≤ (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) := by positivity

private lemma poissonIntegrand_le (x y s : ℝ) {ε : ℝ} (hε : 0 < ε) (hy : ε ≤ |y|) :
    (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) ≤ (1 + 2 * x ^ 2) / ε ^ 2 + 2 := by
  have h1 : 1 + s ^ 2 ≤ (1 + 2 * x ^ 2) + 2 * (x - s) ^ 2 := by nlinarith [sq_nonneg (2 * x - s)]
  have h2 : ε ^ 2 ≤ (x - s) ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (x - s), (sq_le_sq₀ hε.le (abs_nonneg y)).mpr hy, sq_abs y]
  rw [div_le_iff₀ (lt_of_lt_of_le (sq_pos_of_pos hε) h2)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + 2 * x ^ 2) / ε ^ 2)
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hε).ne'] at h3; nlinarith [sq_nonneg y]

private lemma integrable_poissonIntegrand (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Integrable (fun s : ℝ ↦ (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2)) ρ :=
  Integrable.of_bound
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    ((1 + 2 * x ^ 2) / |y| ^ 2 + 2) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonIntegrand_nonneg x y s)]
      exact poissonIntegrand_le x y s (abs_pos.mpr hy) le_rfl)

/-- Imaginary part of `nevanlinnaDifference a b ρ (x + y * I)` for `0 < y` and finite `ρ`. -/
theorem im_nevanlinnaDifference (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (nevanlinnaDifference a b ρ ((x : ℂ) + (y : ℂ) * I)).im =
      y * (b - poissonNevanlinnaIntegral ρ x y) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa [z] using hy
  have hswap : (∫ s, TauCeti.nevanlinnaKernel z s ∂ρ).im =
      ∫ s, (TauCeti.nevanlinnaKernel z s).im ∂ρ := by
    simpa using (Complex.imCLM.integral_comp_comm (TauCeti.integrable_nevanlinnaKernel hz ρ)).symm
  rw [nevanlinnaDifference_def, Complex.sub_im, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hswap]
  have hzim : z.im = y := by simp [z]
  have hre : z.re = x := by simp [z]
  have heq :
      ∫ s, (TauCeti.nevanlinnaKernel z s).im ∂ρ = y * poissonNevanlinnaIntegral ρ x y := by
    rw [poissonNevanlinnaIntegral_def, ← integral_const_mul]; congr 1; ext s
    rw [TauCeti.nevanlinnaKernel_im, hzim, Complex.normSq_apply, sub_re, sub_im, ofReal_re,
      ofReal_im, hre, hzim,
      show (s - x) * (s - x) + (0 - y) * (0 - y) = (x - s) ^ 2 + y ^ 2 by ring, mul_div_assoc']
  rw [heq, hzim]; ring

/-- Holomorphy of `nevanlinnaDifference a b ρ` on the upper half-plane `ℂ⁺` for finite `ρ`. -/
theorem differentiableOn_nevanlinnaDifference (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    DifferentiableOn ℂ (nevanlinnaDifference a b ρ) UpperHalfPlane.upperHalfPlaneSet := by
  intro z₀ hz₀; set r := z₀.im / 2; have hr : 0 < r := half_pos hz₀
  have hball_im : ∀ w ∈ ball z₀ r, r < w.im := fun w hw ↦ by
    have h1 : |w.im - z₀.im| ≤ ‖w - z₀‖ := by simpa [sub_im] using abs_im_le_norm (w - z₀)
    dsimp only [r] at *; linarith [(abs_lt.mp (lt_of_le_of_lt h1 (mem_ball_iff_norm.mp hw))).1]
  set R := |z₀.re| + r; set B := (1 + 2 * R ^ 2) / r ^ 2 + 2
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w s ↦ ((1 + s ^ 2 : ℝ) : ℂ) / ((s : ℂ) - w) ^ 2)
    (bound := fun _ ↦ B) (ball_mem_nhds z₀ hr)
    (Eventually.of_forall fun w ↦ (TauCeti.measurable_nevanlinnaKernel w).aestronglyMeasurable)
    (TauCeti.integrable_nevanlinnaKernel hz₀ ρ)
    ((Complex.measurable_ofReal.comp (by fun_prop)).div
      ((Complex.measurable_ofReal.sub measurable_const).pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun s w hw ↦ by
      have hw_im := hball_im w hw
      have hre : |w.re| ≤ R := by
        have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ := by simpa [sub_re] using abs_re_le_norm (w - z₀)
        have := abs_add_le (w.re - z₀.re) z₀.re; rw [sub_add_cancel] at this
        dsimp only [R]; linarith [mem_ball_iff_norm.mp hw]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
        norm_ofReal_sub_sq]
      refine (poissonIntegrand_le w.re w.im s hr
        (by rw [abs_of_pos (lt_trans hr hw_im)]; exact hw_im.le)).trans ?_
      have hsq : w.re ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs w.re]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      dsimp only [B]; gcongr)
    (integrable_const B) (ae_of_all _ fun s w hw ↦ by
      have hw_im := lt_trans hr (hball_im w hw)
      have hsw : (s : ℂ) - w ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp only [sub_im, ofReal_im, zero_sub, zero_im] at this
        linarith
      simp_rw [TauCeti.nevanlinnaKernel_def]
      refine (((hasDerivAt_id w).const_mul (s : ℂ) |>.const_add 1).div
        ((hasDerivAt_id w).const_sub (s : ℂ)) hsw).congr_deriv ?_
      push_cast; simp only [id_eq, mul_one]; ring)).2
  exact ((by simpa using ((hasDerivAt_id z₀).const_mul (b : ℂ)).const_add (a : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (a : ℂ) + (b : ℂ) * w) (b : ℂ) z₀).sub
    hder).differentiableAt.differentiableWithinAt

/-! ### Section 2: Monotonicity and Boundary Limits of the Poisson–Nevanlinna Integral -/

/-- Joint continuity of `(x, y) ↦ poissonNevanlinnaIntegral ρ x y` on `ℝ × (0, ∞)` for
finite `ρ`. -/
theorem continuousOn_poissonNevanlinnaIntegral_prod (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ContinuousOn (fun p : ℝ × ℝ ↦ poissonNevanlinnaIntegral ρ p.1 p.2)
      (Set.univ ×ˢ Ioi (0 : ℝ)) := by
  intro p₀ hp₀; set ε := p₀.2 / 2; have hε : 0 < ε := half_pos hp₀.2
  set R := |p₀.1| + 1; set B := (1 + 2 * R ^ 2) / ε ^ 2 + 2
  have hU : ∀ᶠ p in 𝓝[Set.univ ×ˢ Ioi (0 : ℝ)] p₀, p ∈ ball p₀.1 1 ×ˢ Ioi ε :=
    nhdsWithin_le_nhds ((isOpen_ball.prod isOpen_Ioi).mem_nhds
      ⟨mem_ball_self one_pos, half_lt_self hp₀.2⟩)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (hU.mono fun p hp ↦
      (integrable_poissonIntegrand ρ p.1 (lt_trans hε hp.2).ne').aestronglyMeasurable)
    (hU.mono fun p hp ↦ ae_of_all _ fun s ↦ ?_) (integrable_const B)
    (ae_of_all _ fun s ↦ (ContinuousOn.div continuousOn_const (by fun_prop)
      fun p hp ↦ by have : 0 < p.2 := hp.2; positivity) p₀ hp₀)
  have hp1 : |p.1| ≤ R := by
    have := abs_add_le (p.1 - p₀.1) p₀.1; rw [sub_add_cancel] at this
    have hball : |p.1 - p₀.1| < 1 := by simpa [Real.norm_eq_abs] using mem_ball_iff_norm.mp hp.1
    dsimp only [R]; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (poissonIntegrand_nonneg p.1 p.2 s)]
  refine (poissonIntegrand_le p.1 p.2 s hε
    (by rw [abs_of_pos (lt_trans hε hp.2)]; exact hp.2.le)).trans ?_
  have hsq : p.1 ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) hp1 2
  dsimp only [B]; gcongr

/-- Continuity of `y ↦ poissonNevanlinnaIntegral ρ x y` on `(0, ∞)` for finite `ρ`. -/
theorem continuousOn_poissonNevanlinnaIntegral (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    ContinuousOn (poissonNevanlinnaIntegral ρ x) (Ioi 0) :=
  (continuousOn_poissonNevanlinnaIntegral_prod ρ).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _y hy ↦ ⟨mem_univ x, hy⟩

/-- Continuity of `x ↦ poissonNevanlinnaIntegral ρ x y` on `ℝ` for `0 < y` and finite `ρ`. -/
theorem continuous_poissonNevanlinnaIntegral_left (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {y : ℝ} (hy : 0 < y) : Continuous (fun x : ℝ ↦ poissonNevanlinnaIntegral ρ x y) :=
  continuousOn_univ.mp <| (continuousOn_poissonNevanlinnaIntegral_prod ρ).comp
    (continuous_id.prodMk continuous_const).continuousOn fun x _ ↦ ⟨mem_univ x, hy⟩

/-- Strict antitonicity of `y ↦ poissonNevanlinnaIntegral ρ x y` on `(0, ∞)` for nonzero
finite `ρ`. -/
theorem strictAntiOn_poissonNevanlinnaIntegral {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) (x : ℝ) : StrictAntiOn (poissonNevanlinnaIntegral ρ x) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁_pos : 0 < y₁ := hy₁; have hy₂_pos : 0 < y₂ := hy₂
  have hi₁ := integrable_poissonIntegrand ρ x hy₁_pos.ne'
  have hi₂ := integrable_poissonIntegrand ρ x hy₂_pos.ne'
  rw [poissonNevanlinnaIntegral_def, poissonNevanlinnaIntegral_def, ← sub_pos,
    ← integral_sub hi₁ hi₂]
  have hi_sub : Integrable (fun s : ℝ ↦ (1 + s ^ 2) / ((x - s) ^ 2 + y₁ ^ 2) -
      (1 + s ^ 2) / ((x - s) ^ 2 + y₂ ^ 2)) ρ := hi₁.sub hi₂
  have hsupp : Function.support (fun s ↦ (1 + s ^ 2) / ((x - s) ^ 2 + y₁ ^ 2) -
      (1 + s ^ 2) / ((x - s) ^ 2 + y₂ ^ 2)) = univ := by
    ext s; simp only [Function.mem_support, ne_eq, sub_eq_zero, mem_univ, iff_true]
    intro heq; rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    nlinarith [show y₁ ^ 2 < y₂ ^ 2 by nlinarith, show (0 : ℝ) < 1 + s ^ 2 by positivity]
  refine (integral_pos_iff_support_of_nonneg (μ := ρ) (fun s ↦ ?_) hi_sub).mpr
    (by rwa [hsupp, Measure.measure_univ_pos])
  rw [Pi.zero_apply, sub_nonneg]
  have hsq : y₁ ^ 2 ≤ y₂ ^ 2 := pow_le_pow_left₀ hy₁_pos.le hlt.le 2; gcongr

/-- Antitonicity of `y ↦ poissonNevanlinnaIntegral ρ x y` on `(0, ∞)` for any finite `ρ`. -/
theorem antitoneOn_poissonNevanlinnaIntegral (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    AntitoneOn (poissonNevanlinnaIntegral ρ x) (Ioi 0) := fun _ hy₁ _ hy₂ hle ↦ by
  by_cases hρ : ρ = 0
  · subst hρ; simp [poissonNevanlinnaIntegral]
  · rcases hle.eq_or_lt with rfl | hlt
    · rfl
    · exact (strictAntiOn_poissonNevanlinnaIntegral hρ x hy₁ hy₂ hlt).le

/-- Limit of the Poisson–Nevanlinna integral as `y → +∞` for finite `ρ`: `ℐ_x(y) → 0`. -/
theorem tendsto_poissonNevanlinnaIntegral_atTop (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    Tendsto (poissonNevanlinnaIntegral ρ x) atTop (𝓝 0) := by
  have heq : poissonNevanlinnaIntegral ρ x =
      fun y ↦ ∫ s, (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) ∂ρ := rfl
  rw [heq]; simpa using tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (1 + 2 * x ^ 2) + 2)
    ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦
      (integrable_poissonIntegrand ρ x (by linarith)).aestronglyMeasurable)
    ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonIntegrand_nonneg x y s)]
      simpa using poissonIntegrand_le x y s one_pos (by rwa [abs_of_pos (by linarith)]))
    (integrable_const _) (ae_of_all _ fun s ↦ tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))

/-- Nonemptiness of the height set `{y : ℝ | 0 < y ∧ ℐ_x(y) < b}` for `0 < b` and finite `ρ`. -/
theorem nonempty_inversionHeightSet {b : ℝ} (hb : 0 < b) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (x : ℝ) : {y : ℝ | 0 < y ∧ poissonNevanlinnaIntegral ρ x y < b}.Nonempty :=
  let ⟨y, hyb, hy0⟩ := ((tendsto_poissonNevanlinnaIntegral_atTop ρ x).eventually
    (Iio_mem_nhds hb)).and (eventually_gt_atTop (0 : ℝ)) |>.exists
  ⟨y, hy0, hyb⟩

/-- Boundedness below of the height set `{y : ℝ | 0 < y ∧ ℐ_x(y) < b}`. -/
theorem bddBelow_inversionHeightSet (b : ℝ) (ρ : Measure ℝ) (x : ℝ) :
    BddBelow {y : ℝ | 0 < y ∧ poissonNevanlinnaIntegral ρ x y < b} := ⟨0, fun _ hy ↦ hy.1.le⟩

/-- Monotone limit of `ENNReal.ofReal (ℐ_x(y))` as `y → 0⁺` equals `singularNevanlinnaIntegral ρ x`
for finite `ρ`. -/
theorem tendsto_poissonNevanlinnaIntegral_nhdsGT_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (x : ℝ) : Tendsto (fun y ↦ ENNReal.ofReal (poissonNevanlinnaIntegral ρ x y)) (𝓝[>] 0)
      (𝓝 (singularNevanlinnaIntegral ρ x)) := by
  let ySeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hySeq_pos : ∀ n : ℕ, 0 < ySeq n := fun n ↦ by positivity
  have hseq_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (poissonNevanlinnaIntegral ρ x (ySeq n)))
      atTop (𝓝 (singularNevanlinnaIntegral ρ x)) := by
    have hmon : Tendsto
        (fun n : ℕ ↦ ∫⁻ s, ENNReal.ofReal ((1 + s ^ 2) / ((x - s) ^ 2 + (ySeq n) ^ 2)) ∂ρ)
        atTop (𝓝 (singularNevanlinnaIntegral ρ x)) := by
      rw [singularNevanlinnaIntegral_def]
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n ↦ (Measurable.ennreal_ofReal (Continuous.measurable
          (Continuous.div (by fun_prop) (by fun_prop)
            fun _ ↦ by have := hySeq_pos n; positivity))).aemeasurable)
        (ae_of_all _ fun s m n hmn ↦ ENNReal.ofReal_le_ofReal (by
          have hsq : (ySeq n) ^ 2 ≤ (ySeq m) ^ 2 :=
            pow_le_pow_left₀ (hySeq_pos n).le (by dsimp only [ySeq]; gcongr) 2
          gcongr))
        (ae_of_all _ fun s ↦ ?_)
      have hyn_sq : Tendsto (fun n : ℕ ↦ (ySeq n) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).pow 2
      by_cases hsx : s = x
      · subst hsx
        simp_rw [sub_self, zero_pow two_ne_zero, zero_add]
        rw [ENNReal.ofReal_zero,
          ENNReal.div_zero (by simp [show (0 : ℝ) < 1 + s ^ 2 by positivity])]
        have htop : Tendsto (fun n : ℕ ↦ (1 + s ^ 2) / (ySeq n) ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity)
            (tendsto_nhdsWithin_iff.mpr ⟨hyn_sq, Eventually.of_forall fun n ↦
              sq_pos_of_pos (hySeq_pos n)⟩).inv_tendsto_nhdsGT_zero
        exact ENNReal.tendsto_ofReal_atTop.comp htop
      · have hxs : 0 < (x - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hsx))
        rw [← ENNReal.ofReal_div_of_pos hxs]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add hyn_sq) hxs.ne')
    exact hmon.congr fun n ↦ by
      rw [poissonNevanlinnaIntegral_def, ofReal_integral_eq_lintegral_ofReal
        (integrable_poissonIntegrand ρ x (hySeq_pos n).ne')
        (ae_of_all _ fun s ↦ poissonIntegrand_nonneg x (ySeq n) s)]
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hseq_lim.eventually (Ioi_mem_nhds hc)).exists
    filter_upwards [Ioo_mem_nhdsGT (hySeq_pos N)] with y hy
    exact lt_of_lt_of_le hN (ENNReal.ofReal_le_ofReal
      (antitoneOn_poissonNevanlinnaIntegral ρ x hy.1 (hySeq_pos N) hy.2.le))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
    have hmono_seq : Monotone (fun m : ℕ ↦
        ENNReal.ofReal (poissonNevanlinnaIntegral ρ x (ySeq m))) := fun a b hab ↦
      ENNReal.ofReal_le_ofReal (antitoneOn_poissonNevanlinnaIntegral ρ x
        (hySeq_pos b) (hySeq_pos a) (by dsimp only [ySeq]; gcongr))
    exact ((ENNReal.ofReal_le_ofReal (antitoneOn_poissonNevanlinnaIntegral ρ x (hySeq_pos n) hy
      (by simpa [ySeq, one_div] using hn.le))).trans
      (hmono_seq.ge_of_tendsto hseq_lim n)).trans_lt hc

/-- Supremum characterization `g(x) = ⨆ y > 0, ENNReal.ofReal (ℐ_x(y))` for finite `ρ`. -/
theorem singularNevanlinnaIntegral_eq_iSup (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    singularNevanlinnaIntegral ρ x =
      ⨆ y > (0 : ℝ), ENNReal.ofReal (poissonNevanlinnaIntegral ρ x y) := by
  have hlim := tendsto_poissonNevanlinnaIntegral_nhdsGT_zero ρ x
  refine le_antisymm (le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
    le_iSup₂ (f := fun (t : ℝ) (_ : t > 0) ↦
      ENNReal.ofReal (poissonNevanlinnaIntegral ρ x t)) y hy)) (iSup₂_le fun y hy ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
  have hy0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact (ENNReal.ofReal_le_ofReal (antitoneOn_poissonNevanlinnaIntegral ρ x hy0 hy
    (by simpa [one_div] using hn.le))).trans (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (by filter_upwards [Ioo_mem_nhdsGT hy0] with t ht
          exact ENNReal.ofReal_le_ofReal
            (antitoneOn_poissonNevanlinnaIntegral ρ x ht.1 hy0 ht.2.le)))

/-- Positivity of `singularNevanlinnaIntegral ρ x` for every nonzero finite measure `ρ`. -/
theorem singularNevanlinnaIntegral_pos {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) (x : ℝ) : 0 < singularNevanlinnaIntegral ρ x := by
  have hsupp : Function.support (fun s : ℝ ↦ (1 + s ^ 2) / ((x - s) ^ 2 + 1 ^ 2)) = univ := by
    ext s; simp only [Function.mem_support, ne_eq, div_eq_zero_iff, mem_univ, iff_true, not_or]
    exact ⟨(by positivity : (0 : ℝ) < 1 + s ^ 2).ne',
      (by positivity : (0 : ℝ) < (x - s) ^ 2 + 1 ^ 2).ne'⟩
  have hpos : 0 < poissonNevanlinnaIntegral ρ x 1 := by
    rw [poissonNevanlinnaIntegral_def]
    refine (integral_pos_iff_support_of_nonneg (fun s ↦ poissonIntegrand_nonneg x 1 s)
      (integrable_poissonIntegrand ρ x one_ne_zero)).mpr ?_
    rwa [hsupp, Measure.measure_univ_pos]
  refine (ENNReal.ofReal_pos.mpr hpos).trans_le ?_
  rw [singularNevanlinnaIntegral_eq_iSup]
  exact le_iSup₂ (f := fun (t : ℝ) (_ : t > 0) ↦
    ENNReal.ofReal (poissonNevanlinnaIntegral ρ x t)) (1 : ℝ) one_pos

private lemma meas_Ico_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {a b K c d : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hK : ∀ u ∈ Ioo a b, ∀ v : ℝ, 0 < v → poissonNevanlinnaIntegral ρ u v ≤ K) :
    ρ (Ico c d) = 0 := by
  have hsmall : ∀ N : ℕ, 0 < N → ρ.real (Ico c d) ≤ K * (d - c) ^ 2 / (2 * (N : ℝ)) := by
    intro N hN; set v := (d - c) / (2 * (N : ℝ)); have hv_pos : 0 < v := by positivity
    have hcover : Ico c d ⊆
        ⋃ k ∈ Finset.range N, Icc (c + 2 * k * v) (c + 2 * (k + 1) * v) := fun x hx ↦ by
      simp only [mem_iUnion, Finset.mem_range]; set k := Nat.floor ((x - c) / (2 * v))
      have hk_nn : 0 ≤ (x - c) / (2 * v) := div_nonneg (sub_nonneg.mpr hx.1) (by positivity)
      have hlt_N : (x - c) / (2 * v) < N := by
        dsimp only [v]; rw [div_lt_iff₀ (by positivity),
          show (N : ℝ) * (2 * ((d - c) / (2 * (N : ℝ)))) = d - c by field_simp]
        exact sub_lt_sub_right hx.2 c
      exact ⟨k, by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hk_nn) hlt_N,
        by linarith [(le_div_iff₀ (by positivity)).mp (Nat.floor_le hk_nn)],
        by linarith [(div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one ((x - c) / (2 * v)))]⟩
    have hstep : ∀ k ∈ Finset.range N,
        ρ.real (Icc (c + 2 * k * v) (c + 2 * (k + 1) * v)) ≤ 2 * K * v ^ 2 := fun k hk ↦ by
      set u := c + (2 * (k : ℝ) + 1) * v
      have hklt : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      have hu_mem : u ∈ Ioo a b := by
        have h1 : (2 * (k : ℝ) + 1) * ((d - c) / (2 * (N : ℝ))) ≤ d - c := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        exact ⟨lt_of_lt_of_le hac (by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) k]),
          lt_of_le_of_lt (by dsimp only [u, v]; linarith) hdb⟩
      rw [show Icc (c + 2 * (k : ℝ) * v) (c + 2 * ((k : ℝ) + 1) * v) = Icc (u - v) (u + v) by
        congr 1 <;> dsimp only [u] <;> ring]
      have hint := integrable_poissonIntegrand ρ u hv_pos.ne'
      have hlow : (2 * v ^ 2)⁻¹ * ρ.real (Icc (u - v) (u + v)) ≤
          ∫ s in Icc (u - v) (u + v), (1 + s ^ 2) / ((u - s) ^ 2 + v ^ 2) ∂ρ :=
        setIntegral_ge_of_const_le_real measurableSet_Icc (measure_ne_top ρ _)
          (fun s hs ↦ by
            rcases hs with ⟨hs1, hs2⟩
            have hsq : (u - s) ^ 2 + v ^ 2 ≤ 2 * v ^ 2 := by
              nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v - (u - s))
                (by linarith : (0 : ℝ) ≤ v + (u - s))]
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg s]) hint.integrableOn
      have hsub : ∫ s in Icc (u - v) (u + v), (1 + s ^ 2) / ((u - s) ^ 2 + v ^ 2) ∂ρ ≤
          poissonNevanlinnaIntegral ρ u v := by
        rw [poissonNevanlinnaIntegral_def]
        exact setIntegral_le_integral hint (.of_forall fun s ↦ poissonIntegrand_nonneg u v s)
      have hmul := mul_le_mul_of_nonneg_left ((hlow.trans hsub).trans (hK u hu_mem v hv_pos))
        (by positivity : 0 ≤ 2 * v ^ 2)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul; linarith
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_))
    dsimp only [v]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp <| le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop))
      (eventually_atTop.mpr ⟨1, fun N hN ↦ hsmall N hN⟩)) measureReal_nonneg

/-- If `⨆ x ∈ Ioo c d, g(x) < ⊤` on a nonempty open interval `(c, d)` for finite `ρ`, then
`ρ (Ioo c d) = 0`. -/
theorem measure_Ioo_eq_zero_of_iSup_singularNevanlinnaIntegral_lt_top
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] {c d : ℝ} (hcd : c < d)
    (hlt : (⨆ x ∈ Ioo c d, singularNevanlinnaIntegral ρ x) < ⊤) : ρ (Ioo c d) = 0 := by
  set M := ⨆ x ∈ Ioo c d, singularNevanlinnaIntegral ρ x
  have hK : ∀ u ∈ Ioo c d, ∀ v : ℝ, 0 < v → poissonNevanlinnaIntegral ρ u v ≤ M.toReal :=
    fun u hu v hv ↦ (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
      (((singularNevanlinnaIntegral_eq_iSup ρ u).symm ▸ le_iSup₂ (f := fun (t : ℝ) (_ : t > 0) ↦
        ENNReal.ofReal (poissonNevanlinnaIntegral ρ u t)) v hv).trans
        (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Ioo c d) ↦ singularNevanlinnaIntegral ρ x) u hu))
  rw [show Ioo c d = ⋃ n : ℕ, Ico (c + (d - c) / ((n : ℝ) + 3))
      (d - (d - c) / ((n : ℝ) + 3)) by
    ext x; simp only [mem_Ioo, mem_iUnion, mem_Ico]
    refine ⟨fun ⟨hxc, hxd⟩ ↦ ?_, fun ⟨n, h1, h2⟩ ↦ ?_⟩
    · have hmin : 0 < min (x - c) (d - x) := lt_min (by linarith) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt ((d - c) / min (x - c) (d - x))
      have h2 := (div_lt_comm₀ hmin (by positivity)).mp
        (by linarith : (d - c) / min (x - c) (d - x) < (n : ℝ) + 3)
      exact ⟨n, by linarith [min_le_left (x - c) (d - x)],
        by linarith [min_le_right (x - c) (d - x)]⟩
    · have hpos : 0 < (d - c) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hcd) (by positivity)
      exact ⟨by linarith, by linarith⟩]
  refine measure_iUnion_null fun n ↦ ?_
  have hpos : 0 < (d - c) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hcd) (by positivity)
  exact meas_Ico_zero (by linarith) (by
    have : (d - c) / ((n : ℝ) + 3) ≤ (d - c) / 3 := by gcongr; linarith
    linarith) (by linarith) hK

/-! ### Section 3: Inversion Height, Positive Set, and Domain Topology -/

/-- Nonnegativity of `inversionHeight b ρ x`. -/
theorem inversionHeight_nonneg (b : ℝ) (ρ : Measure ℝ) (x : ℝ) : 0 ≤ inversionHeight b ρ x := by
  rw [inversionHeight_def]; exact Real.sInf_nonneg fun _ hy ↦ hy.1.le

/-- Upper bound `ℐ_x(f(x)) ≤ b` whenever `0 < b`, `ρ` is finite, and `0 < f(x)`. -/
theorem poissonNevanlinnaIntegral_inversionHeight_le {b : ℝ} (hb : 0 < b)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] {x : ℝ} (hx : 0 < inversionHeight b ρ x) :
    poissonNevanlinnaIntegral ρ x (inversionHeight b ρ x) ≤ b := by
  have hex : ∀ n : ℕ, ∃ y : ℝ, inversionHeight b ρ x ≤ y ∧
      y < inversionHeight b ρ x + 1 / ((n : ℝ) + 1) ∧ poissonNevanlinnaIntegral ρ x y < b :=
    fun n ↦ by
      obtain ⟨y, hm, hl⟩ := exists_lt_of_csInf_lt (nonempty_inversionHeightSet hb ρ x)
        (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨y, csInf_le (bddBelow_inversionHeightSet b ρ x) hm, hl, hm.2⟩
  choose y hy_ge hy_lt hy_b using hex
  have hy_lim : Tendsto y atTop (𝓝 (inversionHeight b ρ x)) := by
    have hupper : Tendsto (fun n : ℕ ↦ inversionHeight b ρ x + 1 / ((n : ℝ) + 1))
        atTop (𝓝 (inversionHeight b ρ x)) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      hy_ge fun n ↦ (hy_lt n).le
  exact le_of_tendsto (((continuousOn_poissonNevanlinnaIntegral ρ x).continuousAt
    (isOpen_Ioi.mem_nhds hx)).tendsto.comp hy_lim) (Eventually.of_forall fun n ↦ (hy_b n).le)

/-- Equality `ℐ_x(f(x)) = b` for every `x ∈ inversionPosSet b ρ` when `0 < b` and `ρ` is nonzero
and finite. -/
theorem poissonNevanlinnaIntegral_inversionHeight {b : ℝ} (hb : 0 < b)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ inversionPosSet b ρ) :
    poissonNevanlinnaIntegral ρ x (inversionHeight b ρ x) = b := by
  have hx_pos : 0 < inversionHeight b ρ x := hx
  refine le_antisymm (poissonNevanlinnaIntegral_inversionHeight_le hb ρ hx_pos) ?_
  by_contra hlt; push Not at hlt
  have hhalf_pos : 0 < inversionHeight b ρ x / 2 := half_pos hx_pos
  have hge_half : b ≤ poissonNevanlinnaIntegral ρ x (inversionHeight b ρ x / 2) := by
    by_contra hlt2; push Not at hlt2
    have hle := csInf_le (bddBelow_inversionHeightSet b ρ x) ⟨hhalf_pos, hlt2⟩
    rw [← inversionHeight_def] at hle; linarith
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' (half_lt_self hx_pos).le
    ((continuousOn_poissonNevanlinnaIntegral ρ x).mono fun _ ht ↦ lt_of_lt_of_le hhalf_pos ht.1)
    (show b ∈ Icc (poissonNevanlinnaIntegral ρ x (inversionHeight b ρ x))
      (poissonNevanlinnaIntegral ρ x (inversionHeight b ρ x / 2)) from ⟨hlt.le, hge_half⟩)
  have hy_pos := lt_of_lt_of_le hhalf_pos hy_mem.1
  rcases hy_mem.2.eq_or_lt with rfl | hy_lt
  · linarith
  · set y' := (y + inversionHeight b ρ x) / 2
    have hy'_lt : y < y' := by dsimp only [y']; linarith
    have hy'_pos : 0 < y' := lt_trans hy_pos hy'_lt
    have hle := csInf_le (bddBelow_inversionHeightSet b ρ x) ⟨hy'_pos, by
      rw [← hy_eq]; exact strictAntiOn_poissonNevanlinnaIntegral hρ x hy_pos hy'_pos hy'_lt⟩
    rw [← inversionHeight_def] at hle; dsimp only [y'] at hle; linarith

/-- Characterization of the positive set `V = {x : ℝ | ENNReal.ofReal b < g(x)}` for `0 < b` and
nonzero finite `ρ`. -/
theorem inversionPosSet_eq {b : ℝ} (hb : 0 < b) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) :
    inversionPosSet b ρ = {x : ℝ | ENNReal.ofReal b < singularNevanlinnaIntegral ρ x} := by
  ext x; rw [mem_inversionPosSet_iff, mem_ofPred_eq]; constructor
  · intro hx; have h0 := half_pos hx
    have hlt := strictAntiOn_poissonNevanlinnaIntegral hρ x h0 hx (half_lt_self hx)
    rw [poissonNevanlinnaIntegral_inversionHeight hb hρ hx] at hlt
    refine ((ENNReal.ofReal_lt_ofReal_iff (lt_trans hb hlt)).mpr hlt).trans_le ?_
    rw [singularNevanlinnaIntegral_eq_iSup]
    exact le_iSup₂ (f := fun (t : ℝ) (_ : t > 0) ↦
      ENNReal.ofReal (poissonNevanlinnaIntegral ρ x t)) (inversionHeight b ρ x / 2) h0
  · intro hg; by_contra hx0
    have hfx := le_antisymm (not_lt.mp hx0) (inversionHeight_nonneg b ρ x)
    refine (not_lt_of_ge ((singularNevanlinnaIntegral_eq_iSup ρ x).symm ▸
      iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)) hg
    obtain ⟨t, hm, hl⟩ := exists_lt_of_csInf_lt
      (nonempty_inversionHeightSet hb ρ x) (by rwa [hfx] : inversionHeight b ρ x < y)
    exact (antitoneOn_poissonNevanlinnaIntegral ρ x hm.1 hy hl.le).trans hm.2.le

/-- Lower semicontinuity of `singularNevanlinnaIntegral ρ : ℝ → ℝ≥0∞` for finite `ρ`. -/
theorem lowerSemicontinuous_singularNevanlinnaIntegral (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    LowerSemicontinuous (singularNevanlinnaIntegral ρ) := by
  rw [show singularNevanlinnaIntegral ρ = fun x ↦
      ⨆ n : ℕ, ENNReal.ofReal (poissonNevanlinnaIntegral ρ x (1 / ((n : ℝ) + 1))) by
    ext x; refine le_antisymm (le_of_tendsto (tendsto_poissonNevanlinnaIntegral_nhdsGT_zero ρ x)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
        exact (ENNReal.ofReal_le_ofReal (antitoneOn_poissonNevanlinnaIntegral ρ x
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hy
          (by simpa [one_div] using hn.le))).trans (le_iSup (fun m : ℕ ↦
          ENNReal.ofReal (poissonNevanlinnaIntegral ρ x (1 / ((m : ℝ) + 1)))) n)))
      (iSup_le fun n ↦ by
        rw [singularNevanlinnaIntegral_eq_iSup]
        exact le_iSup₂ (f := fun (t : ℝ) (_ : t > 0) ↦
          ENNReal.ofReal (poissonNevanlinnaIntegral ρ x t)) (1 / ((n : ℝ) + 1)) (by positivity))]
  exact lowerSemicontinuous_iSup fun n ↦ (ENNReal.continuous_ofReal.comp
    (continuous_poissonNevanlinnaIntegral_left ρ (by positivity))).lowerSemicontinuous

/-- Continuity of `inversionHeight b ρ : ℝ → ℝ` for `0 < b` and nonzero finite `ρ`. -/
theorem continuous_inversionHeight {b : ℝ} (hb : 0 < b) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) : Continuous (inversionHeight b ρ) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hupper : ∀ᶠ x in 𝓝 x₀, inversionHeight b ρ x < inversionHeight b ρ x₀ + ε := by
    set y₁ := inversionHeight b ρ x₀ + ε / 2
    have hy₁_pos : 0 < y₁ := by dsimp only [y₁]; linarith [inversionHeight_nonneg b ρ x₀]
    have hy₁_gt : inversionHeight b ρ x₀ < y₁ := by dsimp only [y₁]; linarith
    rw [inversionHeight_def] at hy₁_gt
    obtain ⟨t, hm, hl⟩ := exists_lt_of_csInf_lt (nonempty_inversionHeightSet hb ρ x₀) hy₁_gt
    refine ((continuous_poissonNevanlinnaIntegral_left ρ hy₁_pos).continuousAt.tendsto.eventually
      (Iio_mem_nhds ((antitoneOn_poissonNevanlinnaIntegral ρ x₀ hm.1 hy₁_pos
        hl.le).trans_lt hm.2))).mono fun x hx ↦ ?_
    have hle := csInf_le (bddBelow_inversionHeightSet b ρ x) ⟨hy₁_pos, hx⟩
    rw [← inversionHeight_def] at hle; dsimp only [y₁] at hle; linarith
  have hlower : ∀ᶠ x in 𝓝 x₀, inversionHeight b ρ x₀ - ε < inversionHeight b ρ x := by
    by_cases hx₀ : inversionHeight b ρ x₀ = 0
    · exact Eventually.of_forall fun x ↦ by linarith [inversionHeight_nonneg b ρ x]
    · have hx₀_pos := lt_of_le_of_ne (inversionHeight_nonneg b ρ x₀) (Ne.symm hx₀)
      set y₂ := max (inversionHeight b ρ x₀ / 2) (inversionHeight b ρ x₀ - ε / 2)
      have hy₂_pos : 0 < y₂ := lt_of_lt_of_le (half_pos hx₀_pos) (le_max_left _ _)
      have hI_gt : b < poissonNevanlinnaIntegral ρ x₀ y₂ := by
        rw [← poissonNevanlinnaIntegral_inversionHeight hb hρ
          (show x₀ ∈ inversionPosSet b ρ from hx₀_pos)]
        exact strictAntiOn_poissonNevanlinnaIntegral hρ x₀ hy₂_pos hx₀_pos
          (max_lt (half_lt_self hx₀_pos) (by linarith))
      refine ((continuous_poissonNevanlinnaIntegral_left ρ
        hy₂_pos).continuousAt.tendsto.eventually (Ioi_mem_nhds hI_gt)).mono fun x hx ↦ ?_
      have hle : y₂ ≤ inversionHeight b ρ x := by
        rw [inversionHeight_def]
        refine le_csInf (nonempty_inversionHeightSet hb ρ x) fun y hy ↦ ?_
        by_contra hy_lt; push Not at hy_lt
        have := antitoneOn_poissonNevanlinnaIntegral ρ x hy.1 hy₂_pos hy_lt.le; linarith [hy.2]
      linarith [le_max_right (inversionHeight b ρ x₀ / 2) (inversionHeight b ρ x₀ - ε / 2)]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hupper.and hlower)
  exact ⟨δ, hδ_pos, fun {x} hx ↦ by
    obtain ⟨h1, h2⟩ := hδ hx; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩

/-- Epigraph characterization `Ω = {z : ℂ | f(z.re) < z.im}` for `0 < b` and nonzero finite `ρ`. -/
theorem inversionDomain_eq (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) :
    inversionDomain a b ρ = {z : ℂ | inversionHeight b ρ z.re < z.im} := by
  ext z; rw [mem_inversionDomain_iff, mem_ofPred_eq]; constructor
  · rintro ⟨hz_im, hHim⟩
    rw [← Complex.re_add_im z, im_nevanlinnaDifference a b ρ z.re hz_im] at hHim
    have hle := csInf_le (bddBelow_inversionHeightSet b ρ z.re) ⟨hz_im, by nlinarith⟩
    rw [← inversionHeight_def] at hle
    rcases hle.eq_or_lt with heq | hlt
    · have heqb := poissonNevanlinnaIntegral_inversionHeight hb hρ
        (by rw [mem_inversionPosSet_iff, heq]; exact hz_im)
      rw [heq] at heqb; nlinarith
    · exact hlt
  · intro hlt; have hz_im := lt_of_le_of_lt (inversionHeight_nonneg b ρ z.re) hlt
    obtain ⟨t, hm, hl⟩ := exists_lt_of_csInf_lt (nonempty_inversionHeightSet hb ρ z.re) hlt
    refine ⟨hz_im, ?_⟩
    rw [← Complex.re_add_im z, im_nevanlinnaDifference a b ρ z.re hz_im]
    exact mul_pos hz_im
      (sub_pos.mpr ((antitoneOn_poissonNevanlinnaIntegral ρ z.re hm.1 hz_im hl.le).trans_lt hm.2))

/-- Openness of `inversionDomain a b ρ` for `0 < b` and nonzero finite `ρ`. -/
theorem isOpen_inversionDomain (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) : IsOpen (inversionDomain a b ρ) := by
  rw [inversionDomain_eq a b hb hρ]
  exact isOpen_lt ((continuous_inversionHeight hb hρ).comp Complex.continuous_re)
    Complex.continuous_im

/-- Closure characterization `closure Ω = {z : ℂ | f(z.re) ≤ z.im}` for `0 < b` and nonzero
finite `ρ`. -/
theorem closure_inversionDomain_eq (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) :
    closure (inversionDomain a b ρ) = {z : ℂ | inversionHeight b ρ z.re ≤ z.im} := by
  have hclosed : IsClosed {z : ℂ | inversionHeight b ρ z.re ≤ z.im} :=
    isClosed_le ((continuous_inversionHeight hb hρ).comp Complex.continuous_re)
      Complex.continuous_im
  refine Subset.antisymm (closure_minimal (fun z hz ↦ ?_) hclosed) (fun z hz ↦ ?_)
  · rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz
    exact hz.le
  · rw [mem_ofPred_eq] at hz; rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I, fun n ↦ ?_, ?_⟩
    · rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
        add_im, mul_im, mul_one]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      simpa using tendsto_const_nhds.add (h0.mul_const I)

/-- Frontier characterization `∂Ω = {x + i f(x) | x ∈ ℝ}` for `0 < b` and nonzero finite `ρ`. -/
theorem frontier_inversionDomain_eq (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) :
    frontier (inversionDomain a b ρ) =
      (fun x : ℝ ↦ (x : ℂ) + (inversionHeight b ρ x : ℂ) * I) '' univ := by
  rw [frontier_eq_closure_inter_closure,
    (isOpen_inversionDomain a b hb hρ).isClosed_compl.closure_eq,
    closure_inversionDomain_eq a b hb hρ, inversionDomain_eq a b hb hρ]
  ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_lt, mem_image, mem_univ,
    true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨z.re, by rw [le_antisymm h1 h2]; exact Complex.re_add_im z⟩,
    fun ⟨x, hx⟩ ↦ by subst hx; simp⟩

/-- Explicit homeomorphism from `inversionDomain a b ρ` onto `UpperHalfPlane.upperHalfPlaneSet`
for `0 < b` and nonzero finite `ρ`, witnessing simple connectedness of `inversionDomain a b ρ`. -/
@[expose] def inversionDomainHomeomorphUHP (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) : inversionDomain a b ρ ≃ₜ UpperHalfPlane.upperHalfPlaneSet where
  toFun z := ⟨(z.1.re : ℂ) + ((z.1.im - inversionHeight b ρ z.1.re : ℝ) : ℂ) * I, by
    have hz : inversionHeight b ρ z.1.re < z.1.im := by
      simpa [inversionDomain_eq a b hb hρ] using z.2
    simpa [UpperHalfPlane.upperHalfPlaneSet] using sub_pos.mpr hz⟩
  invFun w := ⟨(w.1.re : ℂ) + ((w.1.im + inversionHeight b ρ w.1.re : ℝ) : ℂ) * I, by
    rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simpa using (show 0 < w.1.im from w.2)⟩
  left_inv _ := Subtype.ext (Complex.ext (by simp) (by simp))
  right_inv _ := Subtype.ext (Complex.ext (by simp) (by simp))
  continuous_toFun := Continuous.subtype_mk ((Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp continuous_subtype_val)).add ((Complex.continuous_ofReal.comp
      ((Complex.continuous_im.comp continuous_subtype_val).sub
        ((continuous_inversionHeight hb hρ).comp
          (Complex.continuous_re.comp continuous_subtype_val)))).mul continuous_const)) _
  continuous_invFun := Continuous.subtype_mk ((Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp continuous_subtype_val)).add ((Complex.continuous_ofReal.comp
      ((Complex.continuous_im.comp continuous_subtype_val).add
        ((continuous_inversionHeight hb hρ).comp
          (Complex.continuous_re.comp continuous_subtype_val)))).mul continuous_const)) _

/-- Evaluation of `inversionDomainHomeomorphUHP` in `ℂ`. -/
@[simp, grind =]
theorem inversionDomainHomeomorphUHP_apply (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) (z : inversionDomain a b ρ) :
    (inversionDomainHomeomorphUHP a b ρ hb hρ z : ℂ) =
      (z.1.re : ℂ) + ((z.1.im - inversionHeight b ρ z.1.re : ℝ) : ℂ) * I := rfl

/-- Evaluation of `(inversionDomainHomeomorphUHP a b ρ hb hρ).symm` in `ℂ`. -/
@[simp, grind =]
theorem inversionDomainHomeomorphUHP_symm_apply (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) (w : UpperHalfPlane.upperHalfPlaneSet) :
    ((inversionDomainHomeomorphUHP a b ρ hb hρ).symm w : ℂ) =
      (w.1.re : ℂ) + ((w.1.im + inversionHeight b ρ w.1.re : ℝ) : ℂ) * I := rfl

private lemma convex_uhp : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
  intro x hx y hy u v hu _ huv; change 0 < (u • x + v • y).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_add] at huv; rw [huv]; simpa using (show 0 < y.im from hy)
  · have := lt_of_le_of_ne hu (Ne.symm hu0)
    nlinarith [show 0 < x.im from hx, show 0 < y.im from hy]

/-- Connectedness of `inversionDomain a b ρ` for `0 < b` and nonzero finite `ρ`. -/
theorem isConnected_inversionDomain (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) : IsConnected (inversionDomain a b ρ) := by
  have himage : (fun w : ℂ ↦ (w.re : ℂ) + ((w.im + inversionHeight b ρ w.re : ℝ) : ℂ) * I) ''
      UpperHalfPlane.upperHalfPlaneSet = inversionDomain a b ρ := by
    ext z; simp only [mem_image, UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq]; constructor
    · rintro ⟨w, hw, rfl⟩; rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simpa using hw
    · intro hz; rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz
      exact ⟨(z.re : ℂ) + ((z.im - inversionHeight b ρ z.re : ℝ) : ℂ) * I,
        by simpa using sub_pos.mpr hz, Complex.ext (by simp) (by simp)⟩
  rw [← himage]
  exact (convex_uhp.isConnected ⟨I, by simp [UpperHalfPlane.upperHalfPlaneSet]⟩).image _
    (((Complex.continuous_ofReal.comp Complex.continuous_re).add ((Complex.continuous_ofReal.comp
      (Complex.continuous_im.add ((continuous_inversionHeight hb hρ).comp
        Complex.continuous_re))).mul continuous_const)).continuousOn)

end ProbabilityTheory
