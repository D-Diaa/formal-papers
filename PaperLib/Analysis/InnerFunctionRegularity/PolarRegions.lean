module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Polar Carleson Regions, Hyperbolic Neighborhoods, and Schwarz–Pick Derivative Bound

Geometric regions on the open unit disc `Metric.ball (0 : ℂ) 1` used in the Garnett–Cohn
Carleson contour construction together with the disc Schwarz–Pick derivative bound under standard
Lean axioms.

## Main declarations

- **Polar Carleson squares & top halves**: `Complex.garnettCarlesonSquare`,
  `Complex.garnettCarlesonTopHalf`, `Complex.measurableSet_garnettCarlesonSquare`
- **Polar boxes & pseudohyperbolic neighborhoods**: `Complex.garnettPolarBox`,
  `Complex.isCompact_garnettPolarBox`, `Complex.diskHyperbolicNbhd`,
  `Complex.isOpen_diskHyperbolicNbhd`, `Complex.measurableSet_diskHyperbolicNbhd`,
  `Complex.ball_subset_diskHyperbolicNbhd_of_mem_closure`
- **Schwarz–Pick bound**: `Complex.norm_deriv_le_two_mul_one_sub_norm_div_of_ball`
-/

public section

namespace Complex

open MeasureTheory Metric Real Set Filter Topology

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pcirc_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    pcirc r θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pcirc hr0]; exact hr1

private lemma one_sub_norm_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ :=
  sub_pos.mpr (mem_ball_zero_iff.mp hz)

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma diskMobiusSub_eq_fn (a : ℂ) :
    diskMobiusSub a = fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z) :=
  funext fun z ↦ by rw [diskMobiusSub_def, Complex.star_def]

/-! ### 1. Polar Carleson Squares, Polar Boxes, and Hyperbolic Neighborhoods -/

section GeometricRegions

/-- The polar Carleson square
$Q(\theta_0, h) = \{z \in \mathbb{D} : 1 - h \le \|z\|,\; z = \|z\| e^{i\theta}
\text{ for some } \theta \in [\theta_0, \theta_0 + h]\}$. -/
@[expose] def garnettCarlesonSquare (θ₀ h : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | 1 - h ≤ ‖z‖ ∧
    ∃ θ ∈ Icc θ₀ (θ₀ + h), z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

lemma garnettCarlesonSquare_def (θ₀ h : ℝ) :
    garnettCarlesonSquare θ₀ h =
      {z ∈ ball (0 : ℂ) 1 | 1 - h ≤ ‖z‖ ∧
        ∃ θ ∈ Icc θ₀ (θ₀ + h), z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := rfl

@[simp]
lemma mem_garnettCarlesonSquare_iff {θ₀ h : ℝ} {z : ℂ} :
    z ∈ garnettCarlesonSquare θ₀ h ↔ z ∈ ball (0 : ℂ) 1 ∧ 1 - h ≤ ‖z‖ ∧
      ∃ θ ∈ Icc θ₀ (θ₀ + h), z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

lemma garnettCarlesonSquare_subset_ball (θ₀ h : ℝ) :
    garnettCarlesonSquare θ₀ h ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

@[simp]
lemma garnettCarlesonSquare_eq_empty_of_nonpos {θ₀ h : ℝ} (hh : h ≤ 0) :
    garnettCarlesonSquare θ₀ h = ∅ := by
  ext z; simp only [mem_garnettCarlesonSquare_iff, mem_empty_iff_false, iff_false, not_and]
  intro hz _; linarith [mem_ball_zero_iff.mp hz]

lemma mul_exp_mem_garnettCarlesonSquare {θ₀ h r θ : ℝ} (hr0 : 0 ≤ r) (hr_lo : 1 - h ≤ r)
    (hr_hi : r < 1) (hθ : θ ∈ Icc θ₀ (θ₀ + h)) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ garnettCarlesonSquare θ₀ h :=
  ⟨pcirc_mem_ball hr0 hr_hi θ, by rwa [norm_pcirc hr0], θ, hθ, by rw [norm_pcirc hr0]⟩

/-- Every polar Carleson square `garnettCarlesonSquare θ₀ h` is measurable in $\mathbb{C}$. -/
lemma measurableSet_garnettCarlesonSquare (θ₀ h : ℝ) :
    MeasurableSet (garnettCarlesonSquare θ₀ h) := by
  by_cases hh : h ≤ 0
  · rw [garnettCarlesonSquare_eq_empty_of_nonpos hh]; exact MeasurableSet.empty
  push Not at hh; set r₀ : ℝ := max 0 (1 - h)
  have hr₀_lt : r₀ < 1 := max_lt zero_lt_one (by linarith)
  rw [show garnettCarlesonSquare θ₀ h = ⋃ n : ℕ, (fun p : ℝ × ℝ ↦ pcirc p.1 p.2) ''
      (Icc r₀ (1 - (1 - r₀) / ((n : ℝ) + 2)) ×ˢ Icc θ₀ (θ₀ + h)) by
    ext z
    simp only [mem_garnettCarlesonSquare_iff, mem_iUnion, mem_image, mem_prod, Prod.exists]
    refine ⟨fun ⟨hz, h1h, θ, hθ, hzeq⟩ ↦ ?_, fun ⟨n, r, θ, ⟨⟨hr_lo, hr_hi⟩, hθ⟩, hzeq⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ((1 - r₀) / (1 - ‖z‖))
      refine ⟨n, ‖z‖, θ, ⟨⟨max_le (norm_nonneg z) h1h, ?_⟩, hθ⟩, hzeq.symm⟩
      have : (1 - r₀) / ((n : ℝ) + 2) < 1 - ‖z‖ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr <| by
          rw [mul_comm]; exact (div_lt_iff₀ (one_sub_norm_pos hz)).mp (by linarith)
      linarith
    · subst hzeq
      have : 0 < (1 - r₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hr₀_lt) (by positivity)
      exact mul_exp_mem_garnettCarlesonSquare ((le_max_left 0 (1 - h)).trans hr_lo)
        ((le_max_right 0 (1 - h)).trans hr_lo) (by linarith) hθ]
  exact MeasurableSet.iUnion fun _ ↦
    ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).isClosed.measurableSet

/-- The top half of a polar Carleson square:
$T(Q(\theta_0, h)) = \{z \in Q(\theta_0, h) : \|z\| \le 1 - h / 2\}$. -/
@[expose] def garnettCarlesonTopHalf (θ₀ h : ℝ) : Set ℂ :=
  {z ∈ garnettCarlesonSquare θ₀ h | ‖z‖ ≤ 1 - h / 2}

lemma garnettCarlesonTopHalf_def (θ₀ h : ℝ) :
    garnettCarlesonTopHalf θ₀ h = {z ∈ garnettCarlesonSquare θ₀ h | ‖z‖ ≤ 1 - h / 2} := rfl

@[simp]
lemma mem_garnettCarlesonTopHalf_iff {θ₀ h : ℝ} {z : ℂ} :
    z ∈ garnettCarlesonTopHalf θ₀ h ↔ z ∈ garnettCarlesonSquare θ₀ h ∧ ‖z‖ ≤ 1 - h / 2 :=
  Iff.rfl

lemma garnettCarlesonTopHalf_subset_garnettCarlesonSquare (θ₀ h : ℝ) :
    garnettCarlesonTopHalf θ₀ h ⊆ garnettCarlesonSquare θ₀ h :=
  fun _ hz ↦ hz.1

lemma mul_exp_mem_garnettCarlesonTopHalf {θ₀ h r θ : ℝ} (hr0 : 0 ≤ r) (hr_lo : 1 - h ≤ r)
    (hr_hi : r ≤ 1 - h / 2) (hh : 0 < h) (hθ : θ ∈ Icc θ₀ (θ₀ + h)) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ garnettCarlesonTopHalf θ₀ h :=
  ⟨mul_exp_mem_garnettCarlesonSquare hr0 hr_lo (by linarith) hθ, by rwa [norm_pcirc hr0]⟩

/-- The closed polar box
$\{r e^{i\theta} : r \in [r_1, r_2],\; \theta \in [\theta_1, \theta_2]\}$. -/
@[expose] noncomputable def garnettPolarBox (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
    (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂)

lemma garnettPolarBox_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    garnettPolarBox r₁ r₂ θ₁ θ₂ =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) := rfl

@[simp]
lemma mem_garnettPolarBox_iff {r₁ r₂ θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ garnettPolarBox r₁ r₂ θ₁ θ₂ ↔
      ∃ r ∈ Icc r₁ r₂, ∃ θ ∈ Icc θ₁ θ₂, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z :=
  ⟨fun ⟨⟨r, θ⟩, ⟨hr, hθ⟩, h⟩ ↦ ⟨r, hr, θ, hθ, h⟩,
   fun ⟨r, hr, θ, hθ, h⟩ ↦ ⟨(r, θ), ⟨hr, hθ⟩, h⟩⟩

lemma garnettPolarBox_subset_ball {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : r₂ < 1) :
    garnettPolarBox r₁ r₂ θ₁ θ₂ ⊆ ball (0 : ℂ) 1 := by
  rintro _ ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
  exact pcirc_mem_ball (hr₁.trans hr1) (hr2.trans_lt hr₂) θ

lemma isCompact_garnettPolarBox (r₁ r₂ θ₁ θ₂ : ℝ) :
    IsCompact (garnettPolarBox r₁ r₂ θ₁ θ₂) := by
  rw [garnettPolarBox_def]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- The $\delta$-pseudohyperbolic neighborhood of $\Omega \subseteq \mathbb{C}$ inside
$\mathbb{D}$: $\{w \in \mathbb{D} : \exists z \in \Omega,\; \rho(w, z) < \delta\}$. -/
@[expose] def diskHyperbolicNbhd (Ω : Set ℂ) (δ : ℝ) : Set ℂ :=
  {w ∈ ball (0 : ℂ) 1 | ∃ z ∈ Ω, diskPseudoDist w z < δ}

lemma diskHyperbolicNbhd_def (Ω : Set ℂ) (δ : ℝ) :
    diskHyperbolicNbhd Ω δ = {w ∈ ball (0 : ℂ) 1 | ∃ z ∈ Ω, diskPseudoDist w z < δ} := rfl

@[simp]
lemma mem_diskHyperbolicNbhd_iff {Ω : Set ℂ} {δ : ℝ} {w : ℂ} :
    w ∈ diskHyperbolicNbhd Ω δ ↔ w ∈ ball (0 : ℂ) 1 ∧ ∃ z ∈ Ω, diskPseudoDist w z < δ :=
  Iff.rfl

lemma diskHyperbolicNbhd_subset_ball (Ω : Set ℂ) (δ : ℝ) :
    diskHyperbolicNbhd Ω δ ⊆ ball (0 : ℂ) 1 :=
  fun _ hw ↦ hw.1

lemma subset_diskHyperbolicNbhd {Ω : Set ℂ} (hΩ : Ω ⊆ ball (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ) :
    Ω ⊆ diskHyperbolicNbhd Ω δ :=
  fun z hz ↦ ⟨hΩ hz, z, hz, by simpa using hδ⟩

/-- For $\Omega \subseteq \mathbb{D}$ and $\delta \in \mathbb{R}$, `diskHyperbolicNbhd Ω δ` is
open. -/
lemma isOpen_diskHyperbolicNbhd {Ω : Set ℂ} (hΩ : Ω ⊆ ball (0 : ℂ) 1) (δ : ℝ) :
    IsOpen (diskHyperbolicNbhd Ω δ) := by
  rw [show diskHyperbolicNbhd Ω δ = ⋃ z ∈ Ω, {w ∈ ball (0 : ℂ) 1 | diskPseudoDist w z < δ} by
    ext w; simp [diskHyperbolicNbhd]]
  refine isOpen_biUnion fun z hz ↦ ?_
  have hdiff : DifferentiableOn ℂ (diskMobiusSub z) (ball (0 : ℂ) 1) := by
    rw [diskMobiusSub_eq_fn]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.mp (hΩ hz))
  exact (continuous_norm.comp_continuousOn hdiff.continuousOn).isOpen_inter_preimage
    isOpen_ball isOpen_Iio

/-- For $\Omega \subseteq \mathbb{D}$ and $\delta \in \mathbb{R}$, `diskHyperbolicNbhd Ω δ` is
measurable. -/
lemma measurableSet_diskHyperbolicNbhd {Ω : Set ℂ} (hΩ : Ω ⊆ ball (0 : ℂ) 1) (δ : ℝ) :
    MeasurableSet (diskHyperbolicNbhd Ω δ) :=
  (isOpen_diskHyperbolicNbhd hΩ δ).measurableSet

/-- Any Euclidean ball around $z \in \overline{\Omega} \cap \mathbb{D}$ of radius
$\alpha (1 - \|z\|)$ with $\alpha < \delta$ and $\alpha < 1$ lies in
`diskHyperbolicNbhd Ω δ`. -/
lemma ball_subset_diskHyperbolicNbhd_of_mem_closure {Ω : Set ℂ} {z : ℂ} (hz_cl : z ∈ closure Ω)
    (hz : z ∈ ball (0 : ℂ) 1) {α δ : ℝ} (hαδ : α < δ) (hα1 : α < 1) :
    ball z (α * (1 - ‖z‖)) ⊆ diskHyperbolicNbhd Ω δ := fun w hw ↦ by
  have hw_lt : ‖w - z‖ < α * (1 - ‖z‖) := by simpa [mem_ball, dist_eq_norm] using hw
  have h1z : 0 < 1 - ‖z‖ := one_sub_norm_pos hz
  have hw_d : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [norm_le_norm_sub_add w z, mul_lt_of_lt_one_left h1z hα1]
  have hden_ge : 1 - ‖z‖ ≤ ‖1 - star z * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (star z * w)
    simp only [norm_one, norm_mul, norm_star] at h
    nlinarith [mem_ball_zero_iff.mp hw_d, norm_nonneg z]
  have hρ_le : diskPseudoDist w z ≤ ‖w - z‖ / (1 - ‖z‖) := by
    rw [diskPseudoDist_def, diskMobiusSub_def, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h1z hden_ge
  have hρ_lt : diskPseudoDist w z < δ := hρ_le.trans_lt (((div_lt_iff₀ h1z).mpr hw_lt).trans hαδ)
  have hcont : ContinuousAt (fun u ↦ diskPseudoDist w u) z := by
    rw [show (fun u ↦ diskPseudoDist w u) = fun u ↦ ‖diskMobiusSub w u‖ from funext fun u ↦ by
      rw [diskPseudoDist_comm, diskPseudoDist_def]]
    have hdiff : DifferentiableOn ℂ (diskMobiusSub w) (ball (0 : ℂ) 1) := by
      rw [diskMobiusSub_eq_fn]
      exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
        (mem_ball_zero_iff.mp hw_d)
    exact (hdiff.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.norm
  obtain ⟨u, hu_lt, huΩ⟩ :=
    mem_closure_iff_nhds.mp hz_cl _ (hcont.eventually (gt_mem_nhds hρ_lt))
  exact ⟨hw_d, u, huΩ, hu_lt⟩

end GeometricRegions

/-! ### 2. Schwarz–Pick Derivative Bound -/

section SchwarzPick

/-- Derivative Schwarz–Pick bound for bounded holomorphic maps on the open unit disc: if
$f$ is complex differentiable on `Metric.ball 0 1` with $\|f(w)\| \le 1$, then
$\|f'(z)\| \le \frac{2 (1 - \|f(z)\|)}{1 - \|z\|}$ for all $z \in \mathbb{D}$. -/
theorem norm_deriv_le_two_mul_one_sub_norm_div_of_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ 2 * (1 - ‖f z‖) / (1 - ‖z‖) := by
  by_cases hex : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖f z₀‖ = 1
  · rcases hex with ⟨z₀, hz₀, hz₀_norm⟩
    have hconst : Set.EqOn f (Function.const ℂ (f z₀)) (ball (0 : ℂ) 1) :=
      Complex.eq_const_of_exists_max hf hz₀ fun w hw ↦ (hb w hw).trans_eq hz₀_norm.symm
    have hev : f =ᶠ[𝓝 z] fun _ ↦ f z₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, hconst⟩
    rw [hev.deriv_eq, deriv_const, norm_zero]
    exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (hb z hz)))
      (one_sub_norm_pos hz).le
  · push Not at hex
    have hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
      mem_ball_zero_iff.mpr ((hb w hw).lt_of_ne (hex w hw))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf hmaps hz
    have hfz1 : 0 < 1 - ‖f z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hmaps hz), norm_nonneg (f z)]
    have hz1 : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
    have h1 : ‖deriv f z‖ ≤ (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hsp hfz1.le
      rwa [div_mul_cancel₀ _ hfz1.ne', one_div, mul_comm, ← div_eq_mul_inv] at this
    refine h1.trans ?_
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hfz_lt : ‖f z‖ ≤ 1 := hb z hz
    exact div_le_div₀ (by nlinarith [norm_nonneg (f z)]) (by nlinarith [norm_nonneg (f z)])
      (one_sub_norm_pos hz) (by nlinarith [norm_nonneg z])

end SchwarzPick

end Complex
