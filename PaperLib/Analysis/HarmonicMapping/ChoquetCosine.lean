module

public import PaperLib.Analysis.HarmonicMapping.Convolution
public import PaperLib.Analysis.HarmonicMapping.Lewy
public import PaperLib.Analysis.HarmonicMapping.PoissonCircle

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Maximum Modulus Principle and Choquet's Cosine Test on the Unit Disk

This module proves the strict maximum modulus principle and Choquet's nonvanishing Jacobian
theorem for complex planar Poisson extensions of orientation-preserving $C^\infty$ circle
diffeomorphisms on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ under standard
Lean axioms:

1. **Maximum modulus principle (`Complex.norm_complexPoissonIntegral_lt_one_of_circleDiffeo`)**:
   If $\Gamma : \mathrm{Circle} \to \mathrm{Circle}$ is an orientation-preserving $C^\infty$ circle
   diffeomorphism and $\gamma : \mathbb{C} \to \mathbb{C}$ agrees with $\Gamma$ on the unit circle,
   then $\|U(z)\| < 1$ for every $z \in \mathbb{D}$, where $U = \mathcal{P}[\gamma]$.
2. **Choquet's cosine test (`Complex.complexJacobian_complexPoissonIntegral_ne_zero`)**:
   The complex Jacobian $J_U(z) = |U_z(z)|^2 - |U_{\bar z}(z)|^2$ does not vanish at any
   $z \in \mathbb{D}$. At $z_0 = 0$, a vanishing Jacobian produces a nonzero linear combination
   $v(w) = \mathrm{Re}(\bar c (U(w) - U(0)))$ with $v(0) = 0$ and $\nabla v(0) = 0$, whose
   boundary trace $\varphi(t) = r(\cos(\theta(t) - \psi) - \mu)$ ($\mu \in (-1, 1)$) is
   orthogonal to $1, \cos t, \sin t$ on $[0, 2\pi]$, contradicting the existence of a degree-$1$
   trigonometric polynomial matching the two sign changes of $\varphi$. General $z_0 \in \mathbb{D}$
   reduce to $0$ via disk Möbius automorphisms.

## Main declarations

* `Complex.norm_complexPoissonIntegral_lt_one_of_circleDiffeo`: strict unit-disk mapping property
  $\|U(z)\| < 1$ on $\mathbb{D}$.
* `Complex.complexJacobian_complexPoissonIntegral_ne_zero`: nonvanishing complex Jacobian
  $J_U(z) \ne 0$ for all $z \in \mathbb{D}$.
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace Metric Real Set Topology
open scoped ComplexConjugate ContDiff unitInterval

/-! ### Boundary extension helpers -/

section BoundaryHelpers

private lemma continuousOn_of_circleExp_eq {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ)) :
    ContinuousOn γ (Metric.sphere (0 : ℂ) 1) := by
  let φ : Icc (0 : ℝ) (2 * Real.pi) → Metric.sphere (0 : ℂ) 1 := fun t ↦
    ⟨(Circle.exp t.1 : ℂ), Metric.mem_sphere.mpr (by rw [dist_zero_right, Circle.norm_coe])⟩
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_subtype_val)).subtype_mk _
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨ζ, hζ⟩
    let zc : Circle := ⟨ζ, Metric.mem_sphere.mpr (by simpa [Metric.mem_sphere] using hζ)⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective zc
    let s : ℝ := t - 2 * Real.pi * ⌊t / (2 * Real.pi)⌋
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hs_mem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (t / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
      rw [le_div_iff₀ h2pi_pos] at h1
      rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    refine ⟨⟨s, hs_mem⟩, Subtype.ext ?_⟩
    have hexp_s : Circle.exp s = Circle.exp t := by
      have heq : t = s + ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        dsimp only [s]
        ring
      rw [heq, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    change (Circle.exp s : ℂ) = ζ
    rw [hexp_s, ht]
  have : CompactSpace (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hquot : Topology.IsQuotientMap φ := hφ_cont.isClosedMap.isQuotientMap hφ_cont hφ_surj
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (γ ∘ (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ))
  rw [hquot.continuous_iff]
  have hcomp_eq : (γ ∘ (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ)) ∘ φ =
      fun t : Icc (0 : ℝ) (2 * Real.pi) ↦ (Γ (Circle.exp t.1) : ℂ) := by
    ext t
    exact hγ t.1
  rw [hcomp_eq]
  exact continuous_subtype_val.comp
    (hΓ.continuous.comp (Circle.exp.continuous.comp continuous_subtype_val))

private lemma norm_eq_one_of_circleExp_eq {Γ : Circle → Circle} {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ))
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ‖γ ζ‖ = 1 := by
  let zc : Circle := ⟨ζ, Metric.mem_sphere.mpr (by simpa [Metric.mem_sphere] using hζ)⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective zc
  have hζ_eq : ζ = (Circle.exp t : ℂ) := congrArg Subtype.val ht.symm
  rw [hζ_eq, hγ t, Circle.norm_coe]

private lemma eqOn_Icc_zero_of_integral_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : Continuous g) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hint : ∫ t in a..b, g t = 0) :
    EqOn g 0 (Icc a b) := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < g t₀ := lt_of_le_of_ne (hnonneg t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t₀)) (g t₀ / 2)
    (half_pos hpos)
  let c : ℝ := max a (t₀ - δ / 2)
  let d : ℝ := min b (t₀ + δ / 2)
  have hcd : c < d := by
    dsimp only [c, d]
    refine max_lt ?_ ?_
    · exact lt_min hab (by linarith [ht₀.1])
    · exact lt_min (by linarith [ht₀.2]) (by linarith)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hlow : ∀ t ∈ Icc c d, g t₀ / 2 ≤ g t := by
    intro t ht
    have ht1 : t₀ - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
    have ht2 : t ≤ t₀ + δ / 2 := ht.2.trans (min_le_right _ _)
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hclose := hδ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hi_cd : (g t₀ / 2) * (d - c) ≤ ∫ t in c..d, g t := by
    have hconst : ∫ _ in c..d, g t₀ / 2 = (g t₀ / 2) * (d - c) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
      (hcont.intervalIntegrable c d) hlow
  have hi_ac : 0 ≤ ∫ t in a..c, g t :=
    intervalIntegral.integral_nonneg hac fun t ht ↦ hnonneg t ⟨ht.1, ht.2.trans (hcd.le.trans hdb)⟩
  have hi_db : 0 ≤ ∫ t in d..b, g t :=
    intervalIntegral.integral_nonneg hdb fun t ht ↦ hnonneg t ⟨(hac.trans hcd.le).trans ht.1, ht.2⟩
  have hsplit : ∫ t in a..b, g t = (∫ t in a..c, g t) + (∫ t in c..d, g t) + ∫ t in d..b, g t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c d)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable a d) (hcont.intervalIntegrable d b)
    linarith
  have hcd_pos : 0 < (g t₀ / 2) * (d - c) := mul_pos (half_pos hpos) (sub_pos.mpr hcd)
  linarith

private lemma eq_one_of_norm_eq_one_of_re_eq_one {u : ℂ} (hnorm : ‖u‖ = 1) (hre : u.re = 1) :
    u = 1 := by
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have him : u.im = 0 := by nlinarith
  exact Complex.ext hre him

end BoundaryHelpers

/-! ### Maximum modulus principle on $\mathbb{D}$ -/

section MaxModulus

/-- **Maximum modulus principle (`\label{cc:thm-max-modulus}`)**: for any orientation-preserving
$C^\infty$ circle diffeomorphism $\Gamma$ and boundary function $\gamma$ agreeing with $\Gamma$ on
the unit circle, the complex planar Poisson extension $U = \mathcal{P}[\gamma]$ maps the open
unit disk into itself: $\|U(z)\| < 1$ for every $z \in \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$.
-/
theorem norm_complexPoissonIntegral_lt_one_of_circleDiffeo {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖complexPoissonIntegral γ z‖ < 1 := by
  have hγ_cont : ContinuousOn γ (Metric.sphere (0 : ℂ) 1) :=
    continuousOn_of_circleExp_eq hΓ hγ
  set w : ℂ := complexPoissonIntegral γ z
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let α : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
    have hα_norm : ‖α‖ = 1 := by
      simp only [α, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hw_pos]
      exact div_self hw_pos.ne'
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hα_norm
      norm_num at hα_norm
    have hαw_re : (α * w).re = ‖w‖ := by
      have hmul : α * w = (‖w‖ : ℂ) := by
        dsimp only [α]
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ w) w, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
      rw [hmul, Complex.ofReal_re]
    have hre_pi : ‖w‖ =
        TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (α * γ ζ).re) 0 1 z := by
      rw [← hαw_re]
      exact re_mul_complexPoissonIntegral α hγ_cont hz
    have hci1 : CircleIntegrable (fun ζ : ℂ ↦ (α * γ ζ).re) 0 1 := by
      have hcont : ContinuousOn (fun ζ : ℂ ↦ (α * γ ζ).re)
          (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
        rw [abs_one]
        exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hγ_cont)
      exact hcont.circleIntegrable'
    have hci2 : CircleIntegrable (fun _ : ℂ ↦ (1 : ℝ)) 0 1 := circleIntegrable_const 1 0 1
    have hz' : z ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
    have hle_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|, (α * γ ζ).re ≤ 1 := by
      intro ζ hζ
      rw [abs_one] at hζ
      calc
        (α * γ ζ).re ≤ ‖α * γ ζ‖ := Complex.re_le_norm _
        _ = ‖α‖ * ‖γ ζ‖ := norm_mul _ _
        _ = 1 := by rw [hα_norm, norm_eq_one_of_circleExp_eq hγ hζ, mul_one]
    have hw_le_one : ‖w‖ ≤ 1 := by
      rw [hre_pi]
      conv_rhs => rw [← TauCeti.planarPoissonIntegral_const hz' (1 : ℝ)]
      exact TauCeti.planarPoissonIntegral_mono hci1 hci2 hz' hle_sphere
    refine lt_of_le_of_ne hw_le_one fun hw_eq_one ↦ ?_
    let h : ℂ → ℝ := fun ζ ↦ 1 - (α * γ ζ).re
    have h_cont : ContinuousOn h (Metric.sphere (0 : ℂ) 1) :=
      continuousOn_const.sub
        (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hγ_cont))
    have h_ci : CircleIntegrable h 0 1 := by
      have h1 : ContinuousOn h (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by rwa [abs_one]
      exact h1.circleIntegrable'
    have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one]
      exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
    have hpi_zero : TauCeti.planarPoissonIntegral h 0 1 z = 0 := by
      have hdecomp : h = (fun _ ↦ (1 : ℝ)) + (-1 : ℝ) • (fun ζ ↦ (α * γ ζ).re) := by
        ext ζ
        simp [h, sub_eq_add_neg]
      have hci1_neg : CircleIntegrable ((-1 : ℝ) • fun ζ : ℂ ↦ (α * γ ζ).re) 0 1 :=
        hci1.smul (-1)
      rw [hdecomp, TauCeti.planarPoissonIntegral_add hci2 hci1_neg hz_not_sph,
        TauCeti.planarPoissonIntegral_const hz' (1 : ℝ), TauCeti.planarPoissonIntegral_smul,
        neg_one_smul, ← hre_pi, hw_eq_one, add_neg_cancel]
    simp only [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul] at hpi_zero
    have h2pi_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hint_zero :
        ∫ t in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 z (circleMap 0 1 t) * h (circleMap 0 1 t) =
          0 :=
      (mul_eq_zero.mp hpi_zero).resolve_left h2pi_ne
    have hz_norm_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have hker_pos (t : ℝ) : 0 < poissonKernel 0 z (circleMap 0 1 t) := by
      rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow]
      have hden_pos : 0 < ‖circleMap 0 1 t - z‖ ^ 2 := by
        refine sq_pos_of_ne_zero fun heq ↦ ?_
        have h1 : ‖circleMap 0 1 t‖ = ‖z‖ := by
          rw [sub_eq_zero.mp (norm_eq_zero.mp heq)]
        rw [norm_circleMap_zero, abs_one] at h1
        linarith
      exact div_pos (by nlinarith [norm_nonneg z]) hden_pos
    have hker_cont : Continuous (fun t : ℝ ↦ poissonKernel 0 z (circleMap 0 1 t)) :=
      (TauCeti.continuousOn_poissonKernel (c := 0)
        (Set.disjoint_right.mp Metric.sphere_disjoint_ball hz)).comp_continuous
        (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
    have hh_circ_cont : Continuous (fun t : ℝ ↦ h (circleMap 0 1 t)) :=
      h_cont.comp_continuous (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
    have hprod_nonneg : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        0 ≤ poissonKernel 0 z (circleMap 0 1 t) * h (circleMap 0 1 t) := by
      intro t _
      have hmem : circleMap 0 1 t ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
        rw [abs_one]
        exact circleMap_mem_sphere 0 one_pos.le t
      exact mul_nonneg (hker_pos t).le (sub_nonneg.mpr (hle_sphere _ hmem))
    have hprod_zero := eqOn_Icc_zero_of_integral_eq_zero (by positivity)
      (hker_cont.mul hh_circ_cont) hprod_nonneg hint_zero
    have hh_zero_0 : h (circleMap 0 1 0) = 0 := by
      have h0 := hprod_zero ⟨le_rfl, by positivity⟩
      exact (mul_eq_zero.mp h0).resolve_left (hker_pos 0).ne'
    have hh_zero_pi : h (circleMap 0 1 Real.pi) = 0 := by
      have hpi := hprod_zero ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      exact (mul_eq_zero.mp hpi).resolve_left (hker_pos Real.pi).ne'
    have hcm0 : circleMap 0 1 0 = (Circle.exp 0 : ℂ) := by simp [circleMap]
    have hcmpi : circleMap 0 1 Real.pi = (Circle.exp Real.pi : ℂ) := by
      simp [circleMap, Circle.coe_exp]
    have hα0 : α * γ (Circle.exp 0) = 1 := by
      refine eq_one_of_norm_eq_one_of_re_eq_one ?_ ?_
      · rw [norm_mul, hα_norm, norm_eq_one_of_circleExp_eq hγ (by simp), mul_one]
      · have : 1 - (α * γ (circleMap 0 1 0)).re = 0 := hh_zero_0
        rw [hcm0] at this
        linarith
    have hαpi : α * γ (Circle.exp Real.pi) = 1 := by
      refine eq_one_of_norm_eq_one_of_re_eq_one ?_ ?_
      · rw [norm_mul, hα_norm, norm_eq_one_of_circleExp_eq hγ (by
          rw [← hcmpi]
          exact circleMap_mem_sphere 0 one_pos.le Real.pi), mul_one]
      · have : 1 - (α * γ (circleMap 0 1 Real.pi)).re = 0 := hh_zero_pi
        rw [hcmpi] at this
        linarith
    have hγ_eq : γ (Circle.exp 0) = γ (Circle.exp Real.pi) :=
      mul_left_cancel₀ hα_ne (hα0.trans hαpi.symm)
    rw [hγ 0, hγ Real.pi] at hγ_eq
    have hcirc_eq : Circle.exp 0 = Circle.exp Real.pi :=
      hΓ.bijective.injective (Subtype.ext hγ_eq)
    have hpi_neg : Circle.exp Real.pi = -(1 : Circle) := by
      apply Subtype.ext
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [Circle.exp_zero, hpi_neg] at hcirc_eq
    exact Circle.neg_ne_self (1 : Circle) hcirc_eq.symm

end MaxModulus

/-! ### Choquet's cosine test: nonvanishing Jacobian on $\mathbb{D}$ -/

section ChoquetCosineTest

private lemma exists_ne_zero_conj_mul_add_mul_eq_zero' {a b : ℂ} (h : ‖a‖ = ‖b‖) :
    ∃ c : ℂ, c ≠ 0 ∧ conj c * a + c * b = 0 := by
  by_cases hb : b = 0
  · have ha : a = 0 := norm_eq_zero.mp (by simp [h, hb])
    exact ⟨1, one_ne_zero, by simp [ha, hb]⟩
  · let w : ℂ := -a / b
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_div, norm_neg, h]
      exact div_self (norm_ne_zero_iff.mpr hb)
    have hww : w * conj w = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hw_norm, one_pow, ofReal_one]
    have ha_eq : a = -(w * b) := by
      simp only [w]
      field_simp [hb]
    by_cases hw1 : w = -1
    · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
      rw [ha_eq, hw1, conj_I]
      ring
    · refine ⟨1 + w, ?_, ?_⟩
      · intro h0
        exact hw1 (by linear_combination h0)
      · have hwc : w * conj (1 + w) = 1 + w := by
          rw [map_add, map_one, mul_add, mul_one, hww, add_comm]
        rw [ha_eq]
        calc
          conj (1 + w) * -(w * b) + (1 + w) * b
              = (-(w * conj (1 + w)) + (1 + w)) * b := by ring
          _ = 0 := by rw [hwc]; ring

private lemma hasDerivAt_poissonKernel_real (t : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun s : ℝ ↦ poissonKernel 0 (s : ℂ) (circleMap 0 1 t))
      (((-2 * x) * (1 - 2 * x * Real.cos t + x ^ 2) -
        (1 - x ^ 2) * (-2 * Real.cos t + 2 * x)) /
        (1 - 2 * x * Real.cos t + x ^ 2) ^ 2) x := by
  have hden_pos (s : ℝ) (hs : |s| < 1) : 0 < 1 - 2 * s * Real.cos t + s ^ 2 := by
    have habs : |s * Real.cos t| ≤ |s| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_cos_le_one t)
    have hle : s * Real.cos t ≤ |s| := (le_abs_self _).trans habs
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [abs_lt.mp hs]
  have heq : (fun s : ℝ ↦ poissonKernel 0 (s : ℂ) (circleMap 0 1 t)) =
      fun s : ℝ ↦ (1 - s ^ 2) / (1 - 2 * s * Real.cos t + s ^ 2) := by
    ext s
    rw [poissonKernel_def, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, norm_circleMap_zero, abs_one, one_pow]
    have hdist_sq : ‖circleMap 0 1 t - (s : ℂ)‖ ^ 2 = 1 - 2 * s * Real.cos t + s ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (circleMap 0 1 t - (s : ℂ)).re = Real.cos t - s := by
        simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : (circleMap 0 1 t - (s : ℂ)).im = Real.sin t := by
        simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    rw [hdist_sq]
  rw [heq]
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * x) x := by
    have h1 : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - id ^ 2)
        (0 - (2 : ℕ) * id x ^ (2 - 1) * 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - (2 : ℕ) * id x ^ (2 - 1) * 1) x :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
    exact h2.congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
      ring)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.cos t + s ^ 2)
      (-2 * Real.cos t + 2 * x) x := by
    have h1 : HasDerivAt (((fun _ : ℝ ↦ (1 : ℝ)) - fun y : ℝ ↦ 2 * id y * Real.cos t) + id ^ 2)
        (0 - 2 * 1 * Real.cos t + (2 : ℕ) * id x ^ (2 - 1) * 1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub
        (((hasDerivAt_id x).const_mul 2).mul_const (Real.cos t))).add ((hasDerivAt_id x).pow 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.cos t + s ^ 2)
        (0 - 2 * 1 * Real.cos t + (2 : ℕ) * id x ^ (2 - 1) * 1) x :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
    exact h2.congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
      ring)
  exact hnum.div hden (hden_pos x hx).ne'

private lemma hasDerivAt_poissonKernel_imag (t : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (fun s : ℝ ↦ poissonKernel 0 ((s : ℂ) * Complex.I) (circleMap 0 1 t))
      (((-2 * y) * (1 - 2 * y * Real.sin t + y ^ 2) -
        (1 - y ^ 2) * (-2 * Real.sin t + 2 * y)) /
        (1 - 2 * y * Real.sin t + y ^ 2) ^ 2) y := by
  have hden_pos (s : ℝ) (hs : |s| < 1) : 0 < 1 - 2 * s * Real.sin t + s ^ 2 := by
    have habs : |s * Real.sin t| ≤ |s| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sin_le_one t)
    have hle : s * Real.sin t ≤ |s| := (le_abs_self _).trans habs
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [abs_lt.mp hs]
  have heq : (fun s : ℝ ↦ poissonKernel 0 ((s : ℂ) * Complex.I) (circleMap 0 1 t)) =
      fun s : ℝ ↦ (1 - s ^ 2) / (1 - 2 * s * Real.sin t + s ^ 2) := by
    ext s
    rw [poissonKernel_def, sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, sq_abs, norm_circleMap_zero, abs_one, one_pow]
    have hdist_sq :
        ‖circleMap 0 1 t - (s : ℂ) * Complex.I‖ ^ 2 = 1 - 2 * s * Real.sin t + s ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (circleMap 0 1 t - (s : ℂ) * Complex.I).re = Real.cos t := by
        simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : (circleMap 0 1 t - (s : ℂ) * Complex.I).im = Real.sin t - s := by
        simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    rw [hdist_sq]
  rw [heq]
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * y) y := by
    have h1 : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - id ^ 2)
        (0 - (2 : ℕ) * id y ^ (2 - 1) * 1) y :=
      (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - (2 : ℕ) * id y ^ (2 - 1) * 1) y :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
    exact h2.congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
      ring)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.sin t + s ^ 2)
      (-2 * Real.sin t + 2 * y) y := by
    have h1 : HasDerivAt (((fun _ : ℝ ↦ (1 : ℝ)) - fun z : ℝ ↦ 2 * id z * Real.sin t) + id ^ 2)
        (0 - 2 * 1 * Real.sin t + (2 : ℕ) * id y ^ (2 - 1) * 1) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub
        (((hasDerivAt_id y).const_mul 2).mul_const (Real.sin t))).add ((hasDerivAt_id y).pow 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.sin t + s ^ 2)
        (0 - 2 * 1 * Real.sin t + (2 : ℕ) * id y ^ (2 - 1) * 1) y :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
    exact h2.congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
      ring)
  exact hnum.div hden (hden_pos y hy).ne'

private lemma integral_mul_trig_eq_zero {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hv0 : ∫ t in (0 : ℝ)..(2 * Real.pi), φ t = 0)
    (hvx : deriv (fun x : ℝ ↦
      ∫ t in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 (x : ℂ) (circleMap 0 1 t) * φ t) 0 = 0)
    (hvy : deriv (fun y : ℝ ↦
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 1 t) * φ t) 0 = 0)
    (A B C : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), φ t * (A + B * Real.cos t + C * Real.sin t) = 0 := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hφ_cont.continuousOn
  set M : ℝ := 128 * max Mφ 0
  have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), φ t * Real.cos t = 0 := by
    let F : ℝ → ℝ → ℝ := fun x t ↦ poissonKernel 0 (x : ℂ) (circleMap 0 1 t) * φ t
    let F' : ℝ → ℝ → ℝ := fun x t ↦
      (((-2 * x) * (1 - 2 * x * Real.cos t + x ^ 2) -
        (1 - x ^ 2) * (-2 * Real.cos t + 2 * x)) /
        (1 - 2 * x * Real.cos t + x ^ 2) ^ 2) * φ t
    have hF_deriv : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), F x t)
        (∫ t in (0 : ℝ)..(2 * Real.pi), F' 0 t) 0 := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) (1 / 2))
        (bound := fun _ ↦ M) (Metric.ball_mem_nhds 0 (by norm_num))
        ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
      · refine Filter.Eventually.of_forall fun x ↦ Continuous.aestronglyMeasurable ?_
        have hker : Continuous (fun t : ℝ ↦ poissonKernel 0 (x : ℂ) (circleMap 0 1 t)) := by
          by_cases hx1 : |x| = 1
          · have hzero : ∀ t : ℝ, poissonKernel 0 (x : ℂ) (circleMap 0 1 t) = 0 := by
              intro t
              rw [poissonKernel_def, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, hx1,
                one_pow, norm_circleMap_zero, abs_one, one_pow, sub_self, zero_div]
            simp_rw [hzero]
            exact continuous_const
          · have hnot : (x : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by
              simpa [Metric.mem_sphere, Complex.norm_real, Real.norm_eq_abs] using hx1
            exact (TauCeti.continuousOn_poissonKernel (c := 0) hnot).comp_continuous
              (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
        exact hker.mul hφ_cont
      · refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
        have hker0 : Continuous (fun t : ℝ ↦ poissonKernel 0 (0 : ℂ) (circleMap 0 1 t)) :=
          (TauCeti.continuousOn_poissonKernel (c := 0)
            (Set.disjoint_right.mp Metric.sphere_disjoint_ball
              (Metric.mem_ball_self zero_lt_one))).comp_continuous
            (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
        exact hker0.mul hφ_cont
      · have hF'0 : F' 0 = fun t : ℝ ↦ 2 * Real.cos t * φ t := by
          ext t
          dsimp only [F']
          ring
        rw [hF'0]
        exact ((continuous_const.mul Real.continuous_cos).mul hφ_cont).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
        rw [Set.uIoc_of_le (by positivity)] at ht
        have hx_abs : |x| < 1 / 2 := by simpa [Metric.mem_ball] using hx
        have hden_ge : (1 / 4 : ℝ) ≤ 1 - 2 * x * Real.cos t + x ^ 2 := by
          have habs : |x * Real.cos t| ≤ |x| := by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one t)
          have hle : x * Real.cos t ≤ |x| := (le_abs_self _).trans habs
          have hle2 : 2 * x * Real.cos t ≤ 2 * |x| := by linarith
          nlinarith [sq_abs x, hle2, abs_lt.mp hx_abs]
        have hnum_le :
            |(-2 * x) * (1 - 2 * x * Real.cos t + x ^ 2) -
              (1 - x ^ 2) * (-2 * Real.cos t + 2 * x)| ≤ 8 := by
          have h1 : |1 - x ^ 2| ≤ 1 := by
            rw [abs_le]
            constructor <;> nlinarith [abs_lt.mp hx_abs]
          have h2 : |-2 * Real.cos t + 2 * x| ≤ 3 := by
            rw [abs_le]
            constructor <;> linarith [Real.cos_le_one t, Real.neg_one_le_cos t, abs_lt.mp hx_abs]
          have h3 : |-2 * x| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [abs_lt.mp hx_abs]
          have h4 : |1 - 2 * x * Real.cos t + x ^ 2| ≤ 3 := by
            rw [abs_le]
            have habs : |x * Real.cos t| ≤ |x| := by
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one t)
            constructor <;> nlinarith [abs_le.mp habs, abs_lt.mp hx_abs]
          calc
            |(-2 * x) * (1 - 2 * x * Real.cos t + x ^ 2) -
                (1 - x ^ 2) * (-2 * Real.cos t + 2 * x)|
                ≤ |(-2 * x) * (1 - 2 * x * Real.cos t + x ^ 2)| +
                  |(1 - x ^ 2) * (-2 * Real.cos t + 2 * x)| := abs_sub _ _
            _ = |-2 * x| * |1 - 2 * x * Real.cos t + x ^ 2| +
                  |1 - x ^ 2| * |-2 * Real.cos t + 2 * x| := by
                rw [abs_mul (-2 * x), abs_mul (1 - x ^ 2)]
            _ ≤ 1 * 3 + 1 * 3 := by gcongr
            _ ≤ 8 := by norm_num
        have ht_icc : t ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨ht.1.le, ht.2⟩
        have hφ_abs_le : |φ t| ≤ Mφ := by simpa using hMφ t ht_icc
        have hφ_le : |φ t| ≤ max Mφ 0 := hφ_abs_le.trans (le_max_left _ _)
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_pos (by linarith : 0 < 1 - 2 * x * Real.cos t + x ^ 2)]
        have hquot_le :
            |(-2 * x) * (1 - 2 * x * Real.cos t + x ^ 2) -
              (1 - x ^ 2) * (-2 * Real.cos t + 2 * x)| /
              (1 - 2 * x * Real.cos t + x ^ 2) ^ 2 ≤ 128 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        calc
          |(-2 * x) * (1 - 2 * x * Real.cos t + x ^ 2) -
              (1 - x ^ 2) * (-2 * Real.cos t + 2 * x)| /
              (1 - 2 * x * Real.cos t + x ^ 2) ^ 2 * |φ t|
              ≤ 128 * max Mφ 0 := mul_le_mul hquot_le hφ_le (abs_nonneg _) (by norm_num)
          _ = M := rfl
      · refine Filter.Eventually.of_forall fun t _ x hx ↦ ?_
        have hx_abs : |x| < 1 / 2 := by simpa [Metric.mem_ball] using hx
        exact (hasDerivAt_poissonKernel_real t (by linarith)).mul_const (φ t)
    have hval : ∫ t in (0 : ℝ)..(2 * Real.pi), F' 0 t = 0 := by
      rw [← hF_deriv.deriv]
      exact hvx
    have hsimp : (fun t : ℝ ↦ F' 0 t) = fun t : ℝ ↦ 2 * (φ t * Real.cos t) := by
      ext t
      dsimp only [F']
      ring
    rw [hsimp, intervalIntegral.integral_const_mul] at hval
    exact (mul_eq_zero.mp hval).resolve_left two_ne_zero
  have hsin_int : ∫ t in (0 : ℝ)..(2 * Real.pi), φ t * Real.sin t = 0 := by
    let F : ℝ → ℝ → ℝ := fun y t ↦
      poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 1 t) * φ t
    let F' : ℝ → ℝ → ℝ := fun y t ↦
      (((-2 * y) * (1 - 2 * y * Real.sin t + y ^ 2) -
        (1 - y ^ 2) * (-2 * Real.sin t + 2 * y)) /
        (1 - 2 * y * Real.sin t + y ^ 2) ^ 2) * φ t
    have hF_deriv : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), F y t)
        (∫ t in (0 : ℝ)..(2 * Real.pi), F' 0 t) 0 := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) (1 / 2))
        (bound := fun _ ↦ M) (Metric.ball_mem_nhds 0 (by norm_num))
        ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
      · refine Filter.Eventually.of_forall fun y ↦ Continuous.aestronglyMeasurable ?_
        have hker : Continuous (fun t : ℝ ↦
            poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 1 t)) := by
          by_cases hy1 : |y| = 1
          · have hzero : ∀ t : ℝ,
                poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 1 t) = 0 := by
              intro t
              rw [poissonKernel_def, sub_zero, sub_zero, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_I, mul_one, hy1, one_pow, norm_circleMap_zero,
                abs_one, one_pow, sub_self, zero_div]
            simp_rw [hzero]
            exact continuous_const
          · have hnot : (y : ℂ) * Complex.I ∉ Metric.sphere (0 : ℂ) 1 := by
              simpa [Metric.mem_sphere, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_I] using hy1
            exact (TauCeti.continuousOn_poissonKernel (c := 0) hnot).comp_continuous
              (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
        exact hker.mul hφ_cont
      · refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
        have hker0 : Continuous (fun t : ℝ ↦
            poissonKernel 0 ((0 : ℂ) * Complex.I) (circleMap 0 1 t)) :=
          (TauCeti.continuousOn_poissonKernel (c := 0) (by simp)).comp_continuous
            (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
        exact hker0.mul hφ_cont
      · have hF'0 : F' 0 = fun t : ℝ ↦ 2 * Real.sin t * φ t := by
          ext t
          dsimp only [F']
          ring
        rw [hF'0]
        exact ((continuous_const.mul Real.continuous_sin).mul hφ_cont).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t ht y hy ↦ ?_
        rw [Set.uIoc_of_le (by positivity)] at ht
        have hy_abs : |y| < 1 / 2 := by simpa [Metric.mem_ball] using hy
        have hden_ge : (1 / 4 : ℝ) ≤ 1 - 2 * y * Real.sin t + y ^ 2 := by
          have habs : |y * Real.sin t| ≤ |y| := by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one t)
          have hle : y * Real.sin t ≤ |y| := (le_abs_self _).trans habs
          have hle2 : 2 * y * Real.sin t ≤ 2 * |y| := by linarith
          nlinarith [sq_abs y, hle2, abs_lt.mp hy_abs]
        have hnum_le :
            |(-2 * y) * (1 - 2 * y * Real.sin t + y ^ 2) -
              (1 - y ^ 2) * (-2 * Real.sin t + 2 * y)| ≤ 8 := by
          have h1 : |1 - y ^ 2| ≤ 1 := by
            rw [abs_le]
            constructor <;> nlinarith [abs_lt.mp hy_abs]
          have h2 : |-2 * Real.sin t + 2 * y| ≤ 3 := by
            rw [abs_le]
            constructor <;> linarith [Real.sin_le_one t, Real.neg_one_le_sin t, abs_lt.mp hy_abs]
          have h3 : |-2 * y| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [abs_lt.mp hy_abs]
          have h4 : |1 - 2 * y * Real.sin t + y ^ 2| ≤ 3 := by
            rw [abs_le]
            have habs : |y * Real.sin t| ≤ |y| := by
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one t)
            constructor <;> nlinarith [abs_le.mp habs, abs_lt.mp hy_abs]
          calc
            |(-2 * y) * (1 - 2 * y * Real.sin t + y ^ 2) -
                (1 - y ^ 2) * (-2 * Real.sin t + 2 * y)|
                ≤ |(-2 * y) * (1 - 2 * y * Real.sin t + y ^ 2)| +
                  |(1 - y ^ 2) * (-2 * Real.sin t + 2 * y)| := abs_sub _ _
            _ = |-2 * y| * |1 - 2 * y * Real.sin t + y ^ 2| +
                  |1 - y ^ 2| * |-2 * Real.sin t + 2 * y| := by
                rw [abs_mul (-2 * y), abs_mul (1 - y ^ 2)]
            _ ≤ 1 * 3 + 1 * 3 := by gcongr
            _ ≤ 8 := by norm_num
        have ht_icc : t ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨ht.1.le, ht.2⟩
        have hφ_abs_le : |φ t| ≤ Mφ := by simpa using hMφ t ht_icc
        have hφ_le : |φ t| ≤ max Mφ 0 := hφ_abs_le.trans (le_max_left _ _)
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_pos (by linarith : 0 < 1 - 2 * y * Real.sin t + y ^ 2)]
        have hquot_le :
            |(-2 * y) * (1 - 2 * y * Real.sin t + y ^ 2) -
              (1 - y ^ 2) * (-2 * Real.sin t + 2 * y)| /
              (1 - 2 * y * Real.sin t + y ^ 2) ^ 2 ≤ 128 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        calc
          |(-2 * y) * (1 - 2 * y * Real.sin t + y ^ 2) -
              (1 - y ^ 2) * (-2 * Real.sin t + 2 * y)| /
              (1 - 2 * y * Real.sin t + y ^ 2) ^ 2 * |φ t|
              ≤ 128 * max Mφ 0 := mul_le_mul hquot_le hφ_le (abs_nonneg _) (by norm_num)
          _ = M := rfl
      · refine Filter.Eventually.of_forall fun t _ y hy ↦ ?_
        have hy_abs : |y| < 1 / 2 := by simpa [Metric.mem_ball] using hy
        exact (hasDerivAt_poissonKernel_imag t (by linarith)).mul_const (φ t)
    have hval : ∫ t in (0 : ℝ)..(2 * Real.pi), F' 0 t = 0 := by
      rw [← hF_deriv.deriv]
      exact hvy
    have hsimp : (fun t : ℝ ↦ F' 0 t) = fun t : ℝ ↦ 2 * (φ t * Real.sin t) := by
      ext t
      dsimp only [F']
      ring
    rw [hsimp, intervalIntegral.integral_const_mul] at hval
    exact (mul_eq_zero.mp hval).resolve_left two_ne_zero
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ A * φ t) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hφ_cont).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ B * (φ t * Real.cos t))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hφ_cont.mul Real.continuous_cos)).intervalIntegrable 0 (2 * Real.pi)
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ C * (φ t * Real.sin t))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hφ_cont.mul Real.continuous_sin)).intervalIntegrable 0 (2 * Real.pi)
  have hfun : (fun t : ℝ ↦ φ t * (A + B * Real.cos t + C * Real.sin t)) =
      fun t : ℝ ↦ A * φ t + (B * (φ t * Real.cos t) + C * (φ t * Real.sin t)) := by
    ext t
    ring
  rw [hfun, intervalIntegral.integral_add hi1 (hi2.add hi3),
    intervalIntegral.integral_add hi2 hi3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hv0, hcos_int, hsin_int]
  ring

private lemma cos_le_cos_of_abs_le_pi {β y : ℝ} (hβpi : β < Real.pi) (habs : |y| ≤ β) :
    Real.cos β ≤ Real.cos y := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at habs
    exact Real.cos_le_cos_of_nonneg_of_le_pi hy0 hβpi.le habs
  · rw [abs_of_neg hy0] at habs
    rw [← Real.cos_neg y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hβpi.le habs

private lemma cos_gt_cos_of_abs_lt_pi {β y : ℝ} (hβpi : β < Real.pi) (habs : |y| < β) :
    Real.cos β < Real.cos y := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at habs
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hy0 hβpi.le habs
  · rw [abs_of_neg hy0] at habs
    rw [← Real.cos_neg y]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hβpi.le habs

private lemma cos_lt_cos_of_mem_Ioo_two_pi {β y : ℝ} (hβ0 : 0 < β)
    (hy1 : β < y) (hy2 : y < 2 * Real.pi - β) :
    Real.cos y < Real.cos β := by
  rcases le_or_gt y Real.pi with hle | hgt
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ0.le hle hy1
  · have hper : Real.cos y = Real.cos (2 * Real.pi - y) := by
      have h1 := Real.cos_add_two_pi (-y)
      have h2 : -y + 2 * Real.pi = 2 * Real.pi - y := by ring
      rw [Real.cos_neg, h2] at h1
      exact h1.symm
    rw [hper]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ0.le (by linarith) (by linarith)

private lemma trig_sign_kernel_pos_inside {t₁ t₂ t : ℝ} (ht0 : 0 < t₁) (ht2 : t₂ ≤ 2 * Real.pi)
    (ht1 : t₁ < t) (ht2' : t < t₂) :
    0 < Real.cos (t - (t₁ + t₂) / 2) - Real.cos ((t₂ - t₁) / 2) := by
  refine sub_pos.mpr (cos_gt_cos_of_abs_lt_pi (by linarith) ?_)
  rw [abs_lt]
  constructor <;> linarith

private lemma trig_sign_kernel_neg_outside {t₁ t₂ t : ℝ} (ht0 : 0 < t₁) (ht2 : t₂ ≤ 2 * Real.pi)
    (ht12 : t₁ < t₂) (ht_ge : 0 ≤ t) (ht_le : t ≤ 2 * Real.pi)
    (hout : t < t₁ ∨ t₂ < t) :
    Real.cos (t - (t₁ + t₂) / 2) - Real.cos ((t₂ - t₁) / 2) ≤ 0 := by
  rcases hout with hlt | hgt
  · rw [← Real.cos_neg (t - (t₁ + t₂) / 2)]
    rcases eq_or_lt_of_le (by linarith : -(t - (t₁ + t₂) / 2) ≤ 2 * Real.pi - (t₂ - t₁) / 2) with
      heq | hstrict
    · have hper : Real.cos (-(t - (t₁ + t₂) / 2)) = Real.cos ((t₂ - t₁) / 2) := by
        rw [heq]
        have h1 := Real.cos_add_two_pi (-((t₂ - t₁) / 2))
        have h2 : -((t₂ - t₁) / 2) + 2 * Real.pi = 2 * Real.pi - (t₂ - t₁) / 2 := by ring
        rw [Real.cos_neg, h2] at h1
        exact h1
      rw [hper, sub_self]
    · exact (sub_neg.mpr (cos_lt_cos_of_mem_Ioo_two_pi (by linarith) (by linarith) hstrict)).le
  · exact (sub_neg.mpr (cos_lt_cos_of_mem_Ioo_two_pi (by linarith) (by linarith) (by linarith))).le

private lemma exists_trig_witness_for_cos_lift {θ : ℝ → ℝ} (hθ_cont : Continuous θ)
    (hθ_mono : StrictMono θ) (hθ_per : ∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi)
    (ψ μ : ℝ) (hμ1 : -1 < μ) (hμ2 : μ < 1) :
    ∃ A B C : ℝ,
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        0 ≤ (Real.cos (θ t - ψ) - μ) * (A + B * Real.cos t + C * Real.sin t)) ∧
      ∃ t₀ ∈ Icc (0 : ℝ) (2 * Real.pi),
        0 < (Real.cos (θ t₀ - ψ) - μ) * (A + B * Real.cos t₀ + C * Real.sin t₀) := by
  let β : ℝ := Real.arccos μ
  have hβ0 : 0 < β := Real.arccos_pos.mpr hμ2
  have hβpi : β < Real.pi := Real.arccos_lt_pi.mpr hμ1
  have hcosβ : Real.cos β = μ := Real.cos_arccos hμ1.le hμ2.le
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ 0 - (ψ - β)) / (2 * Real.pi)⌋
  let ϑ : ℝ → ℝ := fun t ↦ θ t - (k : ℝ) * (2 * Real.pi)
  have hϑ_cont : Continuous ϑ := hθ_cont.sub continuous_const
  have hϑ_mono : StrictMono ϑ := fun s t hst ↦ sub_lt_sub_right (hθ_mono hst) _
  have hϑ_2pi : ϑ (2 * Real.pi) = ϑ 0 + 2 * Real.pi := by
    dsimp only [ϑ]
    have h1 := hθ_per 0
    rw [zero_add] at h1
    linarith
  have hcos_eq (t : ℝ) : Real.cos (θ t - ψ) = Real.cos (ϑ t - ψ) := by
    have hshift : θ t - ψ = (ϑ t - ψ) + (k : ℝ) * (2 * Real.pi) := by
      dsimp only [ϑ]
      ring
    rw [hshift, Real.cos_add_int_mul_two_pi]
  have hk_low : ψ - β ≤ ϑ 0 := by
    have hfl : (k : ℝ) ≤ (θ 0 - (ψ - β)) / (2 * Real.pi) := Int.floor_le _
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ 0 - (ψ - β) := (le_div_iff₀ h2pi_pos).mp hfl
    dsimp only [ϑ]
    linarith
  have hk_high : ϑ 0 < ψ - β + 2 * Real.pi := by
    have hfl : (θ 0 - (ψ - β)) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : θ 0 - (ψ - β) < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hfl
    dsimp only [ϑ]
    linarith
  have hcos_diff_eq (t : ℝ) : Real.cos (θ t - ψ) - μ = Real.cos (ϑ t - ψ) - Real.cos β := by
    rw [hcos_eq, hcosβ]
  by_cases hcase1 : ϑ 0 < ψ + β
  · obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ : ∃ t₁ ∈ Icc (0 : ℝ) (2 * Real.pi), ϑ t₁ = ψ + β :=
      intermediate_value_Icc (by positivity) hϑ_cont.continuousOn
        ⟨hcase1.le, by linarith⟩
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ : ∃ t₂ ∈ Icc (0 : ℝ) (2 * Real.pi), ϑ t₂ = ψ - β + 2 * Real.pi :=
      intermediate_value_Icc (by positivity) hϑ_cont.continuousOn
        ⟨by linarith, by linarith⟩
    have ht₁_pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ ?_
      rw [← h0] at ht₁_eq
      linarith
    have ht₁₂ : t₁ < t₂ := hϑ_mono.lt_iff_lt.mp (by linarith)
    let δ : ℝ := (t₂ - t₁) / 2
    let m : ℝ := (t₁ + t₂) / 2
    refine ⟨Real.cos δ, -Real.cos m, -Real.sin m, ?_, m,
      ⟨by dsimp only [m]; linarith [ht₁_mem.1, ht₂_mem.1],
       by dsimp only [m]; linarith [ht₁_mem.2, ht₂_mem.2]⟩, ?_⟩
    · intro t ht
      have hT : Real.cos δ + -Real.cos m * Real.cos t + -Real.sin m * Real.sin t =
          -(Real.cos (t - m) - Real.cos δ) := by
        rw [Real.cos_sub]
        ring
      rw [hcos_diff_eq, hT]
      by_cases hmid : t₁ < t ∧ t < t₂
      · have hT_neg : -(Real.cos (t - m) - Real.cos δ) < 0 :=
          neg_lt_zero.mpr (trig_sign_kernel_pos_inside ht₁_pos ht₂_mem.2 hmid.1 hmid.2)
        have hϑ_1 : ψ + β < ϑ t := ht₁_eq ▸ hϑ_mono hmid.1
        have hϑ_2 : ϑ t < ψ - β + 2 * Real.pi := ht₂_eq ▸ hϑ_mono hmid.2
        have hcos_lt : Real.cos (ϑ t - ψ) - Real.cos β < 0 :=
          sub_neg.mpr (cos_lt_cos_of_mem_Ioo_two_pi hβ0 (by linarith) (by linarith))
        exact mul_nonneg_of_nonpos_of_nonpos hcos_lt.le hT_neg.le
      · push Not at hmid
        by_cases heq1 : t = t₁
        · rw [heq1, ht₁_eq]
          simp
        · by_cases heq2 : t = t₂
          · rw [heq2]
            have hper : Real.cos (ϑ t₂ - ψ) = Real.cos β := by
              rw [ht₂_eq]
              have : ψ - β + 2 * Real.pi - ψ = -β + 2 * Real.pi := by ring
              rw [this, Real.cos_add_two_pi, Real.cos_neg]
            rw [hper, sub_self, zero_mul]
          · have hout : t < t₁ ∨ t₂ < t := by
              by_cases hlt1 : t < t₁
              · exact Or.inl hlt1
              · push Not at hlt1
                have hgt1 : t₁ < t := lt_of_le_of_ne hlt1 (Ne.symm heq1)
                exact Or.inr (lt_of_le_of_ne (hmid hgt1) (Ne.symm heq2))
            have hT_nonneg : 0 ≤ -(Real.cos (t - m) - Real.cos δ) :=
              neg_nonneg.mpr (trig_sign_kernel_neg_outside ht₁_pos ht₂_mem.2 ht₁₂ ht.1 ht.2 hout)
            have hcos_nonneg : 0 ≤ Real.cos (ϑ t - ψ) - Real.cos β := by
              rcases hout with hlt | hgt
              · have hϑ_lo : ψ - β ≤ ϑ t := hk_low.trans (hϑ_mono.monotone ht.1)
                have hϑ_hi : ϑ t < ψ + β := ht₁_eq ▸ hϑ_mono hlt
                refine sub_nonneg.mpr (cos_le_cos_of_abs_le_pi hβpi ?_)
                rw [abs_le]
                constructor <;> linarith
              · have hϑ_lo : ψ - β + 2 * Real.pi < ϑ t := ht₂_eq ▸ hϑ_mono hgt
                have hϑ_hi : ϑ t ≤ ϑ 0 + 2 * Real.pi := hϑ_2pi ▸ hϑ_mono.monotone ht.2
                have hper : Real.cos (ϑ t - ψ) = Real.cos (ϑ t - ψ - 2 * Real.pi) := by
                  have := Real.cos_add_two_pi (ϑ t - ψ - 2 * Real.pi)
                  simp
                rw [hper]
                refine sub_nonneg.mpr (cos_le_cos_of_abs_le_pi hβpi ?_)
                rw [abs_le]
                constructor <;> linarith
            exact mul_nonneg hcos_nonneg hT_nonneg
    · have hT : Real.cos δ + -Real.cos m * Real.cos m + -Real.sin m * Real.sin m =
          -(Real.cos (m - m) - Real.cos δ) := by
        rw [Real.cos_sub]
        ring
      rw [hcos_diff_eq, hT]
      have hT_neg : -(Real.cos (m - m) - Real.cos δ) < 0 :=
        neg_lt_zero.mpr (trig_sign_kernel_pos_inside ht₁_pos ht₂_mem.2
          (by dsimp only [m]; linarith) (by dsimp only [m]; linarith))
      have hϑ_1 : ψ + β < ϑ m := ht₁_eq ▸ hϑ_mono (by dsimp only [m]; linarith)
      have hϑ_2 : ϑ m < ψ - β + 2 * Real.pi := ht₂_eq ▸ hϑ_mono (by dsimp only [m]; linarith)
      have hcos_lt : Real.cos (ϑ m - ψ) - Real.cos β < 0 :=
        sub_neg.mpr (cos_lt_cos_of_mem_Ioo_two_pi hβ0 (by linarith) (by linarith))
      exact mul_pos_of_neg_of_neg hcos_lt hT_neg
  · push Not at hcase1
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ : ∃ t₁ ∈ Icc (0 : ℝ) (2 * Real.pi), ϑ t₁ = ψ - β + 2 * Real.pi :=
      intermediate_value_Icc (by positivity) hϑ_cont.continuousOn
        ⟨by linarith, by linarith⟩
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ : ∃ t₂ ∈ Icc (0 : ℝ) (2 * Real.pi), ϑ t₂ = ψ + β + 2 * Real.pi :=
      intermediate_value_Icc (by positivity) hϑ_cont.continuousOn
        ⟨by linarith, by linarith [hβpi]⟩
    have ht₁_pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ ?_
      rw [← h0] at ht₁_eq
      linarith
    have ht₁₂ : t₁ < t₂ := hϑ_mono.lt_iff_lt.mp (by linarith)
    let δ : ℝ := (t₂ - t₁) / 2
    let m : ℝ := (t₁ + t₂) / 2
    refine ⟨-Real.cos δ, Real.cos m, Real.sin m, ?_, m,
      ⟨by dsimp only [m]; linarith [ht₁_mem.1, ht₂_mem.1],
       by dsimp only [m]; linarith [ht₁_mem.2, ht₂_mem.2]⟩, ?_⟩
    · intro t ht
      have hT : -Real.cos δ + Real.cos m * Real.cos t + Real.sin m * Real.sin t =
          Real.cos (t - m) - Real.cos δ := by
        rw [Real.cos_sub]
        ring
      rw [hcos_diff_eq, hT]
      by_cases hmid : t₁ < t ∧ t < t₂
      · have hT_pos : 0 < Real.cos (t - m) - Real.cos δ :=
          trig_sign_kernel_pos_inside ht₁_pos ht₂_mem.2 hmid.1 hmid.2
        have hϑ_1 : ψ - β + 2 * Real.pi < ϑ t := ht₁_eq ▸ hϑ_mono hmid.1
        have hϑ_2 : ϑ t < ψ + β + 2 * Real.pi := ht₂_eq ▸ hϑ_mono hmid.2
        have hcos_gt : 0 < Real.cos (ϑ t - ψ) - Real.cos β := by
          have hper : Real.cos (ϑ t - ψ) = Real.cos (ϑ t - ψ - 2 * Real.pi) := by
            have := Real.cos_add_two_pi (ϑ t - ψ - 2 * Real.pi)
            simp
          rw [hper]
          refine sub_pos.mpr (cos_gt_cos_of_abs_lt_pi hβpi ?_)
          rw [abs_lt]
          constructor <;> linarith
        exact mul_nonneg hcos_gt.le hT_pos.le
      · push Not at hmid
        by_cases heq1 : t = t₁
        · rw [heq1]
          have hper : Real.cos (ϑ t₁ - ψ) = Real.cos β := by
            rw [ht₁_eq]
            have : ψ - β + 2 * Real.pi - ψ = -β + 2 * Real.pi := by ring
            rw [this, Real.cos_add_two_pi, Real.cos_neg]
          rw [hper, sub_self, zero_mul]
        · by_cases heq2 : t = t₂
          · rw [heq2]
            have hper : Real.cos (ϑ t₂ - ψ) = Real.cos β := by
              rw [ht₂_eq]
              have : ψ + β + 2 * Real.pi - ψ = β + 2 * Real.pi := by ring
              rw [this, Real.cos_add_two_pi]
            rw [hper, sub_self, zero_mul]
          · have hout : t < t₁ ∨ t₂ < t := by
              by_cases hlt1 : t < t₁
              · exact Or.inl hlt1
              · push Not at hlt1
                have hgt1 : t₁ < t := lt_of_le_of_ne hlt1 (Ne.symm heq1)
                exact Or.inr (lt_of_le_of_ne (hmid hgt1) (Ne.symm heq2))
            have hT_nonpos : Real.cos (t - m) - Real.cos δ ≤ 0 :=
              trig_sign_kernel_neg_outside ht₁_pos ht₂_mem.2 ht₁₂ ht.1 ht.2 hout
            have hcos_nonpos : Real.cos (ϑ t - ψ) - Real.cos β ≤ 0 := by
              rcases hout with hlt | hgt
              · have hϑ_lo : ψ + β ≤ ϑ t := hcase1.trans (hϑ_mono.monotone ht.1)
                have hϑ_hi : ϑ t < ψ - β + 2 * Real.pi := ht₁_eq ▸ hϑ_mono hlt
                rcases eq_or_lt_of_le hϑ_lo with heq0 | hgt0
                · have hsub0 : ϑ t - ψ = β := by linarith
                  rw [hsub0, sub_self]
                · exact (sub_neg.mpr (cos_lt_cos_of_mem_Ioo_two_pi hβ0
                    (by linarith) (by linarith))).le
              · have hϑ_lo : ψ + β + 2 * Real.pi < ϑ t := ht₂_eq ▸ hϑ_mono hgt
                have hϑ_hi : ϑ t ≤ ϑ 0 + 2 * Real.pi := hϑ_2pi ▸ hϑ_mono.monotone ht.2
                have hper : Real.cos (ϑ t - ψ) = Real.cos (ϑ t - ψ - 2 * Real.pi) := by
                  have := Real.cos_add_two_pi (ϑ t - ψ - 2 * Real.pi)
                  simp
                rw [hper]
                exact (sub_neg.mpr (cos_lt_cos_of_mem_Ioo_two_pi hβ0
                  (by linarith) (by linarith [hk_high]))).le
            exact mul_nonneg_of_nonpos_of_nonpos hcos_nonpos hT_nonpos
    · have hT : -Real.cos δ + Real.cos m * Real.cos m + Real.sin m * Real.sin m =
          Real.cos (m - m) - Real.cos δ := by
        rw [Real.cos_sub]
        ring
      rw [hcos_diff_eq, hT]
      have hT_pos : 0 < Real.cos (m - m) - Real.cos δ :=
        trig_sign_kernel_pos_inside ht₁_pos ht₂_mem.2
          (by dsimp only [m]; linarith) (by dsimp only [m]; linarith)
      have hϑ_1 : ψ - β + 2 * Real.pi < ϑ m := ht₁_eq ▸ hϑ_mono (by dsimp only [m]; linarith)
      have hϑ_2 : ϑ m < ψ + β + 2 * Real.pi := ht₂_eq ▸ hϑ_mono (by dsimp only [m]; linarith)
      have hcos_gt : 0 < Real.cos (ϑ m - ψ) - Real.cos β := by
        have hper : Real.cos (ϑ m - ψ) = Real.cos (ϑ m - ψ - 2 * Real.pi) := by
          have := Real.cos_add_two_pi (ϑ m - ψ - 2 * Real.pi)
          simp
        rw [hper]
        refine sub_pos.mpr (cos_gt_cos_of_abs_lt_pi hβpi ?_)
        rw [abs_lt]
        constructor <;> linarith
      exact mul_pos hcos_gt hT_pos

private lemma complexJacobian_complexPoissonIntegral_zero_ne_zero {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ)) :
    complexJacobian (complexPoissonIntegral γ) 0 ≠ 0 := by
  intro hJ0
  have hγ_cont : ContinuousOn γ (Metric.sphere (0 : ℂ) 1) :=
    continuousOn_of_circleExp_eq hΓ hγ
  set U : ℂ → ℂ := complexPoissonIntegral γ
  have hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1) :=
    harmonicOnNhd_complexPoissonIntegral hγ_cont
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hU_diff0 : DifferentiableAt ℝ U 0 := (hU_harm 0 h0_mem).1.differentiableAt (by decide)
  rw [complexJacobian_apply, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← norm_conj (planarWirtingerDerivBar U 0)] at hJ0
  obtain ⟨c, hc_ne, hc_eq⟩ := exists_ne_zero_conj_mul_add_mul_eq_zero' hJ0
  let v : ℂ → ℝ := fun w ↦ (starRingEnd ℂ c * (U w - U 0)).re
  let φ : ℝ → ℝ := fun t ↦ (starRingEnd ℂ c * (γ (Circle.exp t) - U 0)).re
  have hv_eq_pi {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      v w = (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 w (circleMap 0 1 t) * φ t := by
    have hrot := re_mul_complexPoissonIntegral (starRingEnd ℂ c) hγ_cont hw
    have hw' : w ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
    have hconst_re : (starRingEnd ℂ c * U 0).re =
        TauCeti.planarPoissonIntegral (fun _ : ℂ ↦ (starRingEnd ℂ c * U 0).re) 0 1 w :=
      (TauCeti.planarPoissonIntegral_const hw' ((starRingEnd ℂ c * U 0).re)).symm
    have hci1 : CircleIntegrable (fun ζ : ℂ ↦ (starRingEnd ℂ c * γ ζ).re) 0 1 := by
      have h1 : ContinuousOn (fun ζ : ℂ ↦ (starRingEnd ℂ c * γ ζ).re)
          (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
        rw [abs_one]
        exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hγ_cont)
      exact h1.circleIntegrable'
    have hw_not_sph : w ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one]
      exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hw
    have hsub_fn : (fun ζ : ℂ ↦ (starRingEnd ℂ c * (γ ζ - U 0)).re) =
        (fun ζ : ℂ ↦ (starRingEnd ℂ c * γ ζ).re) +
          (fun _ : ℂ ↦ (-1 : ℝ) * (starRingEnd ℂ c * U 0).re) := by
      ext ζ
      simp only [Pi.add_apply, mul_sub, Complex.sub_re]
      ring
    have hv_pi : v w =
        TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (starRingEnd ℂ c * (γ ζ - U 0)).re) 0 1 w := by
      dsimp only [v, U]
      rw [mul_sub, Complex.sub_re, hrot, hsub_fn,
        TauCeti.planarPoissonIntegral_add hci1
          (circleIntegrable_const ((-1 : ℝ) * (starRingEnd ℂ c * U 0).re) 0 1) hw_not_sph,
        TauCeti.planarPoissonIntegral_const hw' ((-1 : ℝ) * (starRingEnd ℂ c * U 0).re),
        neg_one_mul, sub_eq_add_neg]
    rw [hv_pi, TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [φ, circleMap, Circle.coe_exp]
  have hv0 : ∫ t in (0 : ℝ)..(2 * Real.pi), φ t = 0 := by
    have h0 := hv_eq_pi h0_mem
    have hv_zero : v 0 = 0 := by simp [v]
    rw [hv_zero] at h0
    have hker0 : ∀ t : ℝ, poissonKernel 0 (0 : ℂ) (circleMap 0 1 t) = 1 := by
      intro t
      rw [poissonKernel_def]
      simp
    simp_rw [hker0, one_mul] at h0
    have h2pi_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp h0.symm).resolve_left h2pi_ne
  have hv_fderiv0 : fderiv ℝ v 0 = 0 := by
    ext w
    let diffU : ℂ → ℂ := fun z ↦ U z - U 0
    have hdiffU_at0 : DifferentiableAt ℝ diffU 0 := hU_diff0.sub (differentiableAt_const _)
    let g : ℂ → ℂ := fun z ↦ starRingEnd ℂ c * diffU z
    have hg_eq : g = planarRealLinear (starRingEnd ℂ c) 0 ∘ diffU := by
      ext z
      simp [g, planarRealLinear_apply]
    have hg_diff : DifferentiableAt ℝ g 0 := hdiffU_at0.const_mul _
    have hvg : v = Complex.reCLM ∘ g := rfl
    rw [hvg, fderiv_comp 0 Complex.reCLM.differentiableAt hg_diff,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar g 0 w]
    have hdz : planarWirtingerDeriv g 0 = starRingEnd ℂ c * planarWirtingerDeriv U 0 := by
      rw [hg_eq, planarWirtingerDeriv_comp (planarRealLinear _ _).differentiableAt hdiffU_at0,
        planarWirtingerDeriv_planarRealLinear (starRingEnd ℂ c) 0 (diffU 0),
        planarWirtingerDerivBar_planarRealLinear (starRingEnd ℂ c) 0 (diffU 0),
        zero_mul, add_zero]
      congr 1
      exact planarWirtingerDeriv_sub_const U (U 0) 0
    have hdzb : planarWirtingerDerivBar g 0 = starRingEnd ℂ c * planarWirtingerDerivBar U 0 := by
      rw [hg_eq, planarWirtingerDerivBar_comp (planarRealLinear _ _).differentiableAt hdiffU_at0,
        planarWirtingerDeriv_planarRealLinear (starRingEnd ℂ c) 0 (diffU 0),
        planarWirtingerDerivBar_planarRealLinear (starRingEnd ℂ c) 0 (diffU 0),
        zero_mul, add_zero]
      congr 1
      exact planarWirtingerDerivBar_sub_const U (U 0) 0
    rw [hdz, hdzb]
    simp only [zero_apply]
    have hconj_re : (starRingEnd ℂ c * planarWirtingerDerivBar U 0 * starRingEnd ℂ w).re =
        (c * starRingEnd ℂ (planarWirtingerDerivBar U 0) * w).re := by
      rw [← Complex.conj_re]
      simp [mul_assoc]
    rw [Complex.add_re, hconj_re, ← Complex.add_re]
    have hfac : starRingEnd ℂ c * planarWirtingerDeriv U 0 * w +
        c * starRingEnd ℂ (planarWirtingerDerivBar U 0) * w =
        (starRingEnd ℂ c * planarWirtingerDeriv U 0 +
          c * starRingEnd ℂ (planarWirtingerDerivBar U 0)) * w := by ring
    rw [hfac, hc_eq, zero_mul, Complex.zero_re]
  have hv_diff0 : DifferentiableAt ℝ v 0 :=
    Complex.reCLM.differentiableAt.comp 0
      ((hU_diff0.sub (differentiableAt_const _)).const_mul _)
  have hvx : deriv (fun x : ℝ ↦
      ∫ t in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 (x : ℂ) (circleMap 0 1 t) * φ t) 0 = 0 := by
    have hev : (fun x : ℝ ↦ v (x : ℂ)) =ᶠ[nhds (0 : ℝ)]
        fun x : ℝ ↦ (2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 (x : ℂ) (circleMap 0 1 t) * φ t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
      refine hv_eq_pi ?_
      simpa [Metric.mem_ball, Complex.norm_real] using hx
    have hline : deriv (fun x : ℝ ↦ v (x : ℂ)) 0 = 0 := by
      have hv_f0 : HasFDerivAt v (fderiv ℝ v 0) (Complex.ofRealCLM 0) := by
        simpa using hv_diff0.hasFDerivAt
      have hd : HasDerivAt (fun x : ℝ ↦ v (x : ℂ))
          (fderiv ℝ v 0 (Complex.ofRealCLM 1)) 0 :=
        hv_f0.comp_hasDerivAt (0 : ℝ) Complex.ofRealCLM.hasDerivAt
      rw [hd.deriv, hv_fderiv0]
      simp
    rw [hev.deriv_eq, deriv_const_mul_field] at hline
    exact (mul_eq_zero.mp hline).resolve_left (inv_ne_zero (by positivity))
  have hvy : deriv (fun y : ℝ ↦
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 1 t) * φ t) 0 = 0 := by
    have hev : (fun y : ℝ ↦ v ((y : ℂ) * Complex.I)) =ᶠ[nhds (0 : ℝ)]
        fun y : ℝ ↦ (2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 1 t) * φ t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
      refine hv_eq_pi ?_
      simpa [Metric.mem_ball, norm_mul, Complex.norm_real, Complex.norm_I] using hy
    have hline : deriv (fun y : ℝ ↦ v ((y : ℂ) * Complex.I)) 0 = 0 := by
      let imCLM : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
      have hcomp_eq : (fun y : ℝ ↦ v ((y : ℂ) * Complex.I)) = v ∘ imCLM := by
        ext y
        simp [imCLM, mul_comm]
      have hv_f0 : HasFDerivAt v (fderiv ℝ v 0) (imCLM 0) := by
        simpa using hv_diff0.hasFDerivAt
      have hd : HasDerivAt (v ∘ imCLM) (fderiv ℝ v 0 (imCLM 1)) 0 :=
        hv_f0.comp_hasDerivAt (0 : ℝ) imCLM.hasDerivAt
      rw [hcomp_eq, hd.deriv, hv_fderiv0]
      simp
    rw [hev.deriv_eq, deriv_const_mul_field] at hline
    exact (mul_eq_zero.mp hline).resolve_left (inv_ne_zero (by positivity))
  have hφ_cont : Continuous φ := by
    have h1 : ∀ t : ℝ, γ (Circle.exp t) = γ (circleMap 0 1 t) := fun t ↦ by
      simp [circleMap, Circle.coe_exp]
    dsimp only [φ]
    simp_rw [h1]
    have hcirc : Continuous (fun t : ℝ ↦ γ (circleMap 0 1 t)) :=
      hγ_cont.comp_continuous (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
    exact Complex.continuous_re.comp (continuous_const.mul (hcirc.sub continuous_const))
  have ⟨θ, hθ_smooth, hθ_pos, hθ_per, hθ_lift⟩ := hΓ
  let r : ℝ := ‖c‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hc_ne
  let ψ : ℝ := -Complex.arg (starRingEnd ℂ c)
  have hpolar : starRingEnd ℂ c = (r : ℂ) * Complex.exp ((-ψ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (starRingEnd ℂ c)
    simpa [r, ψ] using h.symm
  let m₀ : ℝ := (starRingEnd ℂ c * U 0).re
  let μ : ℝ := m₀ / r
  have hU0_lt : ‖U 0‖ < 1 := norm_complexPoissonIntegral_lt_one_of_circleDiffeo hΓ hγ h0_mem
  have hm₀_abs : |m₀| < r := by
    calc
      |m₀| ≤ ‖starRingEnd ℂ c * U 0‖ := Complex.abs_re_le_norm _
      _ = r * ‖U 0‖ := by rw [norm_mul, Complex.norm_conj]
      _ < r * 1 := mul_lt_mul_of_pos_left hU0_lt hr_pos
      _ = r := mul_one _
  have hμ1 : -1 < μ := (lt_div_iff₀ hr_pos).mpr (by linarith [neg_abs_le m₀])
  have hμ2 : μ < 1 := (div_lt_iff₀ hr_pos).mpr (by linarith [le_abs_self m₀])
  obtain ⟨A, B, C, hnonneg, t₀, ht₀_mem, hpos⟩ :=
    exists_trig_witness_for_cos_lift hθ_smooth.continuous (strictMono_of_deriv_pos hθ_pos) hθ_per
      ψ μ hμ1 hμ2
  have hφ_polar (t : ℝ) : φ t = r * (Real.cos (θ t - ψ) - μ) := by
    dsimp only [φ]
    rw [mul_sub, Complex.sub_re, hγ t, ← hθ_lift t, Circle.coe_exp, hpolar]
    have hexp_mul :
        (r : ℂ) * Complex.exp ((-ψ : ℂ) * Complex.I) * Complex.exp ((θ t : ℂ) * Complex.I) =
          (r : ℂ) * Complex.exp (((θ t - ψ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hre1 : ((r : ℂ) * Complex.exp ((-ψ : ℂ) * Complex.I) *
        Complex.exp ((θ t : ℂ) * Complex.I)).re = r * Real.cos (θ t - ψ) := by
      rw [hexp_mul, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      ring
    have hm₀_eq : m₀ = r * μ := by
      dsimp only [μ]
      field_simp [hr_pos.ne']
    rw [hre1]
    have hm₀_unfold : ((r : ℂ) * Complex.exp ((-ψ : ℂ) * Complex.I) * U 0).re = m₀ := by
      dsimp only [m₀]
      rw [hpolar]
    rw [hm₀_unfold, hm₀_eq]
    ring
  have hint_zero : ∫ t in (0 : ℝ)..(2 * Real.pi),
      φ t * (A + B * Real.cos t + C * Real.sin t) = 0 :=
    integral_mul_trig_eq_zero hφ_cont hv0 hvx hvy A B C
  have hprod_cont : Continuous (fun t : ℝ ↦ φ t * (A + B * Real.cos t + C * Real.sin t)) :=
    hφ_cont.mul (by fun_prop)
  have hprod_nonneg : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      0 ≤ φ t * (A + B * Real.cos t + C * Real.sin t) := by
    intro t ht
    rw [hφ_polar t, mul_assoc]
    exact mul_nonneg hr_pos.le (hnonneg t ht)
  have hprod_zero := eqOn_Icc_zero_of_integral_eq_zero (by positivity)
    hprod_cont hprod_nonneg hint_zero
  have ht₀_zero : φ t₀ * (A + B * Real.cos t₀ + C * Real.sin t₀) = 0 :=
    hprod_zero ht₀_mem
  have ht₀_pos : 0 < φ t₀ * (A + B * Real.cos t₀ + C * Real.sin t₀) := by
    rw [hφ_polar t₀, mul_assoc]
    exact mul_pos hr_pos hpos
  linarith

private lemma norm_realBlaschke_lt_one {s : ℝ} (hs : |s| < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖realBlaschke s w‖ < 1 := by
  have hwnorm : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
  have hden : 1 - (s : ℂ) * w ≠ 0 := one_sub_ofReal_mul_ne_zero hs hwnorm.le
  rw [realBlaschke_apply, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hdiff : Complex.normSq (1 - (s : ℂ) * w) - Complex.normSq (w - (s : ℂ)) =
      (1 - s ^ 2) * (1 - ‖w‖ ^ 2) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hs_pos : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.mp hs]
  have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  linarith [mul_pos hs_pos hw_pos]

private lemma isOrientationPreservingCircleDiffeo_comp {Γ₁ Γ₂ : Circle → Circle}
    (h₁ : IsOrientationPreservingCircleDiffeo Γ₁) (h₂ : IsOrientationPreservingCircleDiffeo Γ₂) :
    IsOrientationPreservingCircleDiffeo (Γ₁ ∘ Γ₂) := by
  obtain ⟨θ₁, hθ₁_sm, hθ₁_pos, hθ₁_per, hθ₁_lift⟩ := h₁
  obtain ⟨θ₂, hθ₂_sm, hθ₂_pos, hθ₂_per, hθ₂_lift⟩ := h₂
  refine ⟨θ₁ ∘ θ₂, hθ₁_sm.comp hθ₂_sm, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd : HasDerivAt (θ₁ ∘ θ₂) (deriv θ₁ (θ₂ t) * deriv θ₂ t) t :=
      ((hθ₁_sm.differentiable (by simp) (θ₂ t)).hasDerivAt).comp t
        ((hθ₂_sm.differentiable (by simp) t).hasDerivAt)
    rw [hd.deriv]
    exact mul_pos (hθ₁_pos _) (hθ₂_pos _)
  · simp only [Function.comp_apply, hθ₂_per, hθ₁_per]
  · simp only [Function.comp_apply, hθ₁_lift, hθ₂_lift]

private lemma isOrientationPreservingCircleDiffeo_mul_circle (u : Circle) :
    IsOrientationPreservingCircleDiffeo (fun ζ : Circle ↦ u * ζ) := by
  obtain ⟨α, hα⟩ := Circle.exp_surjective u
  refine ⟨fun t ↦ α + t, contDiff_const.add contDiff_id, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ α + s) 1 t := (hasDerivAt_id t).const_add α
    rw [hd.deriv]
    exact zero_lt_one
  · ring
  · rw [Circle.exp_add, hα]

private lemma isOrientationPreservingCircleDiffeo_realBlaschke {s : ℝ} (hs : |s| < 1) :
    IsOrientationPreservingCircleDiffeo (fun ζ : Circle ↦
      (⟨realBlaschke s (ζ : ℂ), Metric.mem_sphere.mpr (by
        rw [dist_zero_right]
        exact norm_realBlaschke_eq_one hs (Metric.mem_sphere.mpr (by
          rw [dist_zero_right, Circle.norm_coe])))⟩ : Circle)) := by
  obtain ⟨ϑ, hϑ_sm, _, hϑ_pos, hϑ_per, hϑ_lift⟩ := exists_contDiff_lift_realBlaschke hs
  refine ⟨ϑ, hϑ_sm, hϑ_pos, hϑ_per, fun t ↦ ?_⟩
  apply Subtype.ext
  exact hϑ_lift t

/-- **Choquet's nonvanishing Jacobian theorem on the unit disk
(`\label{cc:thm-jacobian-ne-zero}`)**: for any orientation-preserving $C^\infty$ circle
diffeomorphism $\Gamma$ and boundary function $\gamma$ agreeing with $\Gamma$ on the unit circle,
the complex Jacobian of $U = \mathcal{P}[\gamma]$ does not vanish anywhere on
`Metric.ball (0 : ℂ) 1`. -/
theorem complexJacobian_complexPoissonIntegral_ne_zero {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    complexJacobian (complexPoissonIntegral γ) z₀ ≠ 0 := by
  by_cases hz₀_zero : z₀ = 0
  · subst hz₀_zero
    exact complexJacobian_complexPoissonIntegral_zero_ne_zero hΓ hγ
  · let r : ℝ := ‖z₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz₀_zero
    have hr_lt : r < 1 := by simpa [r, Metric.mem_ball] using hz₀
    have hnr_abs : |-r| < 1 := by
      rw [abs_neg, abs_of_pos hr_pos]
      exact hr_lt
    let u : ℂ := z₀ / (r : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact div_self hr_pos.ne'
    let uc : Circle := ⟨u, Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hu_norm)⟩
    let φ₀ : ℂ → ℂ := fun w ↦ u * realBlaschke (-r) (starRingEnd ℂ u * w)
    have hφ₀_zero : φ₀ 0 = z₀ := by
      simp only [φ₀, mul_zero, realBlaschke_apply, zero_sub, Complex.ofReal_neg, neg_neg,
        mul_zero, sub_zero, div_one, u]
      exact div_mul_cancel₀ z₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hφ₀_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, φ₀ w ∈ Metric.ball (0 : ℂ) 1 := by
      intro w hw
      have hwnorm : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
      have hw' : starRingEnd ℂ u * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_conj, hu_norm, one_mul]
        exact hwnorm
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [φ₀]
      rw [norm_mul, hu_norm, one_mul]
      exact norm_realBlaschke_lt_one hnr_abs hw'
    have hφ₀_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, φ₀ ζ ∈ Metric.sphere (0 : ℂ) 1 := by
      intro ζ hζ
      have hζnorm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere] using hζ
      have hζ' : starRingEnd ℂ u * ζ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_conj, hu_norm, one_mul]
        exact hζnorm
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [φ₀]
      rw [norm_mul, hu_norm, one_mul]
      exact norm_realBlaschke_eq_one hnr_abs hζ'
    have hφ₀_diff : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ φ₀ w := by
      intro w hw
      have hwnorm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
      have hw' : ‖starRingEnd ℂ u * w‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj, hu_norm, one_mul]
        exact hwnorm
      exact ((differentiableAt_realBlaschke hnr_abs hw').comp w
        (differentiableAt_id.const_mul _)).const_mul u
    have hφ₀_deriv0 : deriv φ₀ 0 = ((1 - r ^ 2 : ℝ) : ℂ) := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ u * w) (starRingEnd ℂ u) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ u)
      have hd2 : HasDerivAt (realBlaschke (-r)) ((1 - (-r) ^ 2 : ℝ) : ℂ) (starRingEnd ℂ u * 0) := by
        rw [mul_zero]
        have hd0 :=
          (differentiableAt_realBlaschke hnr_abs (by norm_num : ‖(0 : ℂ)‖ ≤ 1)).hasDerivAt
        rw [deriv_realBlaschke hnr_abs (by norm_num : ‖(0 : ℂ)‖ ≤ 1)] at hd0
        simpa using hd0
      have hd3 : HasDerivAt φ₀ (u * (((1 - (-r) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u)) 0 :=
        (hd2.comp 0 hd1).const_mul u
      rw [hd3.deriv]
      have hu_conj : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
        norm_num
      calc
        u * (((1 - (-r) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u)
            = (u * starRingEnd ℂ u) * ((1 - (-r) ^ 2 : ℝ) : ℂ) := by ring
        _ = ((1 - r ^ 2 : ℝ) : ℂ) := by
          rw [hu_conj, one_mul]
          push_cast
          ring
    let Γ₀ : Circle → Circle := fun ζ ↦
      ⟨φ₀ (ζ : ℂ), hφ₀_sphere (ζ : ℂ) (Metric.mem_sphere.mpr (by
        rw [dist_zero_right, Circle.norm_coe]))⟩
    have hΓ₀ : IsOrientationPreservingCircleDiffeo Γ₀ := by
      have h1 := isOrientationPreservingCircleDiffeo_mul_circle uc
      have h2 := isOrientationPreservingCircleDiffeo_realBlaschke hnr_abs
      have h3 := isOrientationPreservingCircleDiffeo_mul_circle uc⁻¹
      have hu_inv : u⁻¹ = starRingEnd ℂ u := inv_eq_of_mul_eq_one_right (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
        norm_num)
      have heq : Γ₀ = (fun ζ ↦ uc * ζ) ∘
          ((fun ζ : Circle ↦ (⟨realBlaschke (-r) (ζ : ℂ), Metric.mem_sphere.mpr (by
            rw [dist_zero_right]
            exact norm_realBlaschke_eq_one hnr_abs (Metric.mem_sphere.mpr (by
              rw [dist_zero_right, Circle.norm_coe])))⟩ : Circle)) ∘
            fun ζ ↦ uc⁻¹ * ζ) := by
        ext ζ
        change u * (((starRingEnd ℂ u * (ζ : ℂ) - ↑(-r)) /
            (1 - ↑(-r) * (starRingEnd ℂ u * (ζ : ℂ))))) =
          u * ((((uc⁻¹ * ζ : Circle) : ℂ) - ↑(-r)) /
            (1 - ↑(-r) * ((uc⁻¹ * ζ : Circle) : ℂ)))
        rw [Circle.coe_mul, Circle.coe_inv, hu_inv]
      rw [heq]
      exact isOrientationPreservingCircleDiffeo_comp h1
        (isOrientationPreservingCircleDiffeo_comp h2 h3)
    have hγ₀_eq : ∀ t : ℝ, (γ ∘ φ₀) (Circle.exp t) = ((Γ ∘ Γ₀) (Circle.exp t) : ℂ) := by
      intro t
      have hmem : (Circle.exp t : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
        Metric.mem_sphere.mpr (by rw [dist_zero_right, Circle.norm_coe])
      obtain ⟨s, hs⟩ := Circle.exp_surjective (Γ₀ (Circle.exp t))
      have hφ_exp : φ₀ (Circle.exp t : ℂ) = (Circle.exp s : ℂ) := congrArg Subtype.val hs.symm
      simp only [Function.comp_apply]
      rw [hφ_exp, hγ s, hs]
    have hγ_cont : ContinuousOn γ (Metric.sphere (0 : ℂ) 1) :=
      continuousOn_of_circleExp_eq hΓ hγ
    set U : ℂ → ℂ := complexPoissonIntegral γ
    set U₁ : ℂ → ℂ := complexPoissonIntegral (γ ∘ φ₀)
    have hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1) :=
      harmonicOnNhd_complexPoissonIntegral hγ_cont
    have hU_cont : ContinuousOn U (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_complexPoissonIntegral hγ_cont
    have hφ₀_cont : ContinuousOn φ₀ (Metric.closedBall (0 : ℂ) 1) :=
      fun w hw ↦ (hφ₀_diff w hw).continuousAt.continuousWithinAt
    have hU₁_harm : HarmonicOnNhd U₁ (Metric.ball (0 : ℂ) 1) :=
      harmonicOnNhd_complexPoissonIntegral (continuousOn_of_circleExp_eq
        (isOrientationPreservingCircleDiffeo_comp hΓ hΓ₀) hγ₀_eq)
    have hU₁_cont : ContinuousOn U₁ (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_complexPoissonIntegral (continuousOn_of_circleExp_eq
        (isOrientationPreservingCircleDiffeo_comp hΓ hΓ₀) hγ₀_eq)
    have hUφ_harm : HarmonicOnNhd (U ∘ φ₀) (Metric.ball (0 : ℂ) 1) := by
      obtain ⟨h, g, hh, hg, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hU_harm
      have hφ_an : AnalyticOnNhd ℂ φ₀ (Metric.ball (0 : ℂ) 1) :=
        DifferentiableOn.analyticOnNhd
          (fun z hz ↦ (hφ₀_diff z (Metric.ball_subset_closedBall hz)).differentiableWithinAt)
          Metric.isOpen_ball
      have hsum_harm : HarmonicOnNhd
          (fun z ↦ (h ∘ φ₀) z + starRingEnd ℂ ((g ∘ φ₀) z)) (Metric.ball (0 : ℂ) 1) :=
        harmonicOnNhd_add_conj_of_analyticOnNhd
          (fun w hw ↦ (hh (φ₀ w) (hφ₀_ball w hw)).comp (hφ_an w hw))
          (fun w hw ↦ (hg (φ₀ w) (hφ₀_ball w hw)).comp (hφ_an w hw))
      intro w hw
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum_harm w hw)
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact (hfg (φ₀ z) (hφ₀_ball z hz)).symm
    have hφ₀_maps : Set.MapsTo φ₀ (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
      intro w hw
      rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hw) with hdist | hdist
      · exact Metric.sphere_subset_closedBall (hφ₀_sphere w (Metric.mem_sphere.mpr hdist))
      · exact Metric.ball_subset_closedBall (hφ₀_ball w (Metric.mem_ball.mpr hdist))
    have hUφ_cont : ContinuousOn (U ∘ φ₀) (Metric.closedBall (0 : ℂ) 1) :=
      hU_cont.comp hφ₀_cont hφ₀_maps
    have hU₁_eq : Set.EqOn U₁ (U ∘ φ₀) (Metric.closedBall (0 : ℂ) 1) := by
      refine eqOn_closedBall_of_harmonicOnNhd_of_continuousOn hU₁_harm hU₁_cont hUφ_harm hUφ_cont ?_
      intro ζ hζ
      simp only [U₁, U, Function.comp_apply, complexPoissonIntegral_eq_self_of_mem_sphere hζ,
        complexPoissonIntegral_eq_self_of_mem_sphere (hφ₀_sphere ζ hζ)]
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
    have hU₁_J0 : complexJacobian U₁ 0 ≠ 0 :=
      complexJacobian_complexPoissonIntegral_zero_ne_zero
        (isOrientationPreservingCircleDiffeo_comp hΓ hΓ₀) hγ₀_eq
    have hev_ball : U₁ =ᶠ[𝓝 (0 : ℂ)] U ∘ φ₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0_mem)
        fun w hw ↦ hU₁_eq (Metric.ball_subset_closedBall hw)
    have hJ0_eq : complexJacobian U₁ 0 = complexJacobian (U ∘ φ₀) 0 := by
      rw [complexJacobian_apply, complexJacobian_apply, hev_ball.planarWirtingerDeriv,
        hev_ball.planarWirtingerDerivBar]
    have hφ₀_diff0 : DifferentiableAt ℂ φ₀ 0 :=
      hφ₀_diff 0 (Metric.mem_closedBall_self zero_le_one)
    have hU_diffz₀ : DifferentiableAt ℝ U (φ₀ 0) := by
      rw [hφ₀_zero]
      exact (hU_harm z₀ hz₀).1.differentiableAt (by decide)
    have hdz_comp : planarWirtingerDeriv (U ∘ φ₀) 0 =
        planarWirtingerDeriv U z₀ * deriv φ₀ 0 := by
      rw [planarWirtingerDeriv_comp hU_diffz₀ (hφ₀_diff0.restrictScalars ℝ), hφ₀_zero,
        planarWirtingerDerivBar_of_differentiableAt hφ₀_diff0,
        planarWirtingerDeriv_of_differentiableAt hφ₀_diff0, map_zero, mul_zero, add_zero]
    have hdzb_comp : planarWirtingerDerivBar (U ∘ φ₀) 0 =
        planarWirtingerDerivBar U z₀ * starRingEnd ℂ (deriv φ₀ 0) := by
      rw [planarWirtingerDerivBar_comp hU_diffz₀ (hφ₀_diff0.restrictScalars ℝ), hφ₀_zero,
        planarWirtingerDerivBar_of_differentiableAt hφ₀_diff0,
        planarWirtingerDeriv_of_differentiableAt hφ₀_diff0, mul_zero, zero_add]
    have hJ_chain : complexJacobian (U ∘ φ₀) 0 =
        ‖deriv φ₀ 0‖ ^ 2 * complexJacobian U z₀ := by
      rw [complexJacobian_apply, complexJacobian_apply, hdz_comp, hdzb_comp, norm_mul, norm_mul,
        Complex.norm_conj]
      ring
    rw [hJ0_eq, hJ_chain] at hU₁_J0
    exact right_ne_zero_of_mul hU₁_J0

end ChoquetCosineTest

end Complex

end
