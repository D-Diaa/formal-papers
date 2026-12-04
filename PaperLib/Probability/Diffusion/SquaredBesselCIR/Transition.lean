module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.Defs
public import Mathlib.Probability.ConditionalExpectation
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Module
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Conditional Laplace Transform and Noncentral Chi-Squared Transition Laws for BESQ and CIR

This module derives the affine exponential conditional Laplace transform of a Cox–Ingersoll–Ross
($\mathrm{CIR}$) diffusion via space-time Itô calculus and Riccati ODE splicing, proves Laplace
uniqueness for probability measures supported on $[0, \infty)$, and identifies the exact
noncentral chi-squared transition laws of both $\mathrm{CIR}$ and squared Bessel
($\mathrm{BESQ}^\delta$) processes together with the Poisson-weighted cdf series expansion.

## Main declarations

* `ProbabilityTheory.condExp_exp_neg_mul_isCIRProcess`: conditional Laplace transform
  $\mathbb{P}[e^{-\theta X_{t_2}} \mid \mathcal{F}_{t_1}]$ for $\theta \ge 0$.
* `ProbabilityTheory.eq_of_integral_exp_neg_mul_eq_of_pos`,
  `ProbabilityTheory.eq_of_integral_exp_neg_mul_eq`: half-line Laplace transform uniqueness for
  probability measures supported on $[0, \infty)$.
* `ProbabilityTheory.condExp_Iic_isCIRProcess`: exact noncentral chi-squared transition cdf for
  $\mathrm{CIR}(a, b, c)$ processes ($a \ge 0, c > 0$).
* `ProbabilityTheory.condExp_Iic_isSquaredBesselProcess`: exact noncentral chi-squared transition
  cdf for $\delta$-dimensional squared Bessel processes ($\delta \ge 0$).
* `ProbabilityTheory.noncentralChiSquared_cdf_eq_tsum`: Poisson-weighted series representation of
  `cdf (noncentralChiSquaredMeasure k l) x`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Riccati ODE splicing and half-line Laplace helpers -/

section RiccatiHelpers

private lemma contDiff_one_splice {f₁ f₂ f₁' f₂' : ℝ → ℝ} {T : ℝ}
    (hf₁ : ∀ t ≤ T, HasDerivAt f₁ (f₁' t) t) (hf₂ : ∀ t ≥ T, HasDerivAt f₂ (f₂' t) t)
    (hval : f₁ T = f₂ T) (hderiv : f₁' T = f₂' T)
    (hc₁ : ContinuousOn f₁' (Set.Iic T)) (hc₂ : ContinuousOn f₂' (Set.Ici T)) :
    ContDiff ℝ 1 (fun t ↦ if t ≤ T then f₁ t else f₂ t) ∧
      ∀ t ≤ T, deriv (fun t ↦ if t ≤ T then f₁ t else f₂ t) t = f₁' t := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ T then f₁ t else f₂ t
  let f' : ℝ → ℝ := fun t ↦ if t ≤ T then f₁' t else f₂' t
  have hhas : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    rcases lt_trichotomy t T with ht | rfl | ht
    · rw [show f' t = f₁' t from ite_eq_left ht.le]
      refine (hf₁ t ht.le).congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds ht) ?_)
      intro u (hu : u < T)
      exact ite_eq_left hu.le
    · rw [show f' t = f₁' t from ite_eq_left le_rfl]
      have hleft : HasDerivWithinAt f (f₁' t) (Set.Iic t) t :=
        (hf₁ t le_rfl).hasDerivWithinAt.congr (fun u hu ↦ ite_eq_left hu) (ite_eq_left le_rfl)
      have hright : HasDerivWithinAt f (f₁' t) (Set.Ici t) t := by
        rw [hderiv]
        refine (hf₂ t le_rfl).hasDerivWithinAt.congr (fun u (hu : t ≤ u) ↦ ?_) ?_
        · by_cases hut : u ≤ t
          · dsimp only [f]
            rw [ite_eq_left hut, le_antisymm hut hu, hval]
          · exact ite_eq_right hut
        · dsimp only [f]
          rw [ite_eq_left le_rfl, hval]
      simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [show f' t = f₂' t from ite_eq_right ht.not_ge]
      refine (hf₂ t ht.le).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds ht) ?_)
      intro u (hu : T < u)
      exact ite_eq_right hu.not_ge
  have hcont : Continuous f' := by
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := T)]
    refine ContinuousOn.union_of_isClosed (hc₁.congr fun u hu ↦ ite_eq_left hu)
      (hc₂.congr fun u (hu : T ≤ u) ↦ ?_) isClosed_Iic isClosed_Ici
    by_cases hut : u ≤ T
    · dsimp only [f']
      rw [ite_eq_left hut, le_antisymm hut hu, hderiv]
    · exact ite_eq_right hut
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hhas t).differentiableAt, ?_⟩, fun t ht ↦ ?_⟩
  · have hdeq : deriv f = f' := funext fun t ↦ (hhas t).deriv; rwa [hdeq]
  · rw [(hhas t).deriv]; exact ite_eq_left ht

private noncomputable def cirPhi (b u : ℝ) : ℝ :=
  if b = 0 then u else (Real.exp (b * u) - 1) / b

private lemma continuous_cirPhi (b : ℝ) : Continuous (cirPhi b) := by
  unfold cirPhi
  by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] <;> fun_prop

private lemma hasDerivAt_cirPhi (b u : ℝ) : HasDerivAt (cirPhi b) (Real.exp (b * u)) u := by
  by_cases hb : b = 0
  · subst hb
    have h0 : cirPhi 0 = id := funext fun x ↦ ite_eq_left rfl
    rw [h0]
    simpa using hasDerivAt_id u
  · rw [show cirPhi b = fun x ↦ (Real.exp (b * x) - 1) / b from funext fun x ↦ ite_eq_right hb]
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (b * x) - 1) (Real.exp (b * u) * b - 0) u := by
      simpa using (((hasDerivAt_id u).const_mul b).exp).sub_const 1
    refine (h1.div_const b).congr_deriv ?_
    field_simp
    ring

private lemma cirPhi_nonneg {b u : ℝ} (hu : 0 ≤ u) : 0 ≤ cirPhi b u := by
  have hmono : Monotone (cirPhi b) := monotone_of_deriv_nonneg
    (fun x ↦ (hasDerivAt_cirPhi b x).differentiableAt)
    (fun x ↦ by rw [(hasDerivAt_cirPhi b x).deriv]; exact (Real.exp_pos _).le)
  have h0 : cirPhi b 0 = 0 := by by_cases hb : b = 0 <;> simp [cirPhi, hb]
  exact h0 ▸ hmono hu

private lemma half_sq_mul_cirPhi_eq (b : ℝ) {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) :
    (1 / 2 : ℝ) * c ^ 2 * cirPhi b h = 2 * Real.exp (b * h) / cirEta b c h := by
  by_cases hb : b = 0
  · subst hb
    simp only [cirPhi, cirEta_apply, ↓reduceIte, zero_mul, Real.exp_zero, mul_one]
    field_simp; ring
  · simp only [cirPhi, cirEta_apply, ite_eq_right hb]
    have hexp : Real.exp (b * h) ≠ 0 := Real.exp_ne_zero _
    field_simp; ring

private lemma sqrt_mul_exp_neg_le_one {z : ℝ} (hz : 0 ≤ z) : Real.sqrt z * Real.exp (-z) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos z)]
  rcases le_total z 1 with hz1 | hz1
  · exact (Real.sqrt_le_one.mpr hz1).trans (Real.one_le_exp hz)
  · calc Real.sqrt z ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq hz
      _ ≤ Real.exp z := by linarith [Real.add_one_le_exp z]

end RiccatiHelpers

/-! ### 2. Conditional Laplace transform and half-line Laplace uniqueness -/

/-- **Conditional Laplace transform of a CIR diffusion**: for any CIR process $X$ with
parameters $(a, b, c)$ ($a \ge 0, b \in \mathbb{R}, c > 0$), times $t_1 < t_2$ with
$h = t_2 - t_1 > 0$, and $\theta \ge 0$,
$$
  \mathbb{P}\bigl[e^{-\theta X_{t_2}} \mid \mathcal{F}_{t_1}\bigr]
  = \left(1 + \frac{2\theta e^{bh}}{\eta_{b,c}(h)}\right)^{-2a/c^2}
    \exp\!\left(-\frac{\theta e^{bh}}{1 + \frac{2\theta e^{bh}}{\eta_{b,c}(h)}}\,X_{t_1}\right)
  \quad \mathbb{P}\text{-a.s.}
$$ -/
theorem condExp_exp_neg_mul_isCIRProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRProcess ℱ W P a b c X)
    {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) {θ : ℝ} (hθ : 0 ≤ θ) :
    let h : ℝ := (t₂ : ℝ) - t₁
    P[fun ω ↦ Real.exp (-θ * X t₂ ω) | ℱ t₁] =ᵐ[P] fun ω ↦
      (1 + 2 * θ * Real.exp (b * h) / cirEta b c h) ^ (-(2 * a / c ^ 2)) *
        Real.exp (-(θ * Real.exp (b * h) /
          (1 + 2 * θ * Real.exp (b * h) / cirEta b c h)) * X t₁ ω) := by
  intro h
  have := (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hh : 0 < h := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  let T : ℝ := (t₂ : ℝ)
  let g : ℝ → ℝ := fun u ↦ 1 + (1 / 2) * c ^ 2 * θ * cirPhi b u
  have hg_deriv : ∀ u, HasDerivAt g ((1 / 2) * c ^ 2 * θ * Real.exp (b * u)) u := fun u ↦ by
    refine ((hasDerivAt_const u (1 : ℝ)).add
      ((hasDerivAt_cirPhi b u).const_mul ((1 / 2) * c ^ 2 * θ))).congr_deriv ?_
    ring
  have hg_ge_one : ∀ u, 0 ≤ u → 1 ≤ g u := fun u hu ↦ by
    have h1 : 0 ≤ (1 / 2) * c ^ 2 * θ * cirPhi b u :=
      mul_nonneg (by positivity) (cirPhi_nonneg hu)
    dsimp [g]; linarith
  have hg0 : g 0 = 1 := by by_cases hb : b = 0 <;> simp [g, cirPhi, hb]
  let β₀ : ℝ → ℝ := fun t ↦ θ * Real.exp (b * (T - t)) / g (T - t)
  let α₀ : ℝ → ℝ := fun t ↦ (g (T - t)) ^ (-(2 * a / c ^ 2))
  have hD_deriv : ∀ t,
      HasDerivAt (fun s ↦ g (T - s)) (-(1 / 2) * c ^ 2 * θ * Real.exp (b * (T - t))) t :=
    fun t ↦ by
      refine ((hg_deriv (T - t)).comp t
        (by simpa using (hasDerivAt_id t).const_sub T)).congr_deriv ?_
      ring
  have hβ₀_deriv : ∀ t ≤ T, HasDerivAt β₀ (-b * β₀ t + (1 / 2) * c ^ 2 * (β₀ t) ^ 2) t := by
    intro t htT
    have hg_pos := lt_of_lt_of_le zero_lt_one (hg_ge_one (T - t) (sub_nonneg.mpr htT))
    have hN : HasDerivAt (fun s ↦ θ * Real.exp (b * (T - s)))
        (-b * (θ * Real.exp (b * (T - t)))) t := by
      refine ((((hasDerivAt_id t).const_sub T).const_mul b).exp.const_mul θ).congr_deriv ?_
      dsimp; ring
    refine (hN.div (hD_deriv t) hg_pos.ne').congr_deriv ?_
    dsimp only [β₀]; field_simp [hg_pos.ne']; ring
  have hα₀_deriv : ∀ t ≤ T, HasDerivAt α₀ (a * α₀ t * β₀ t) t := by
    intro t htT
    have hg_pos := lt_of_lt_of_le zero_lt_one (hg_ge_one (T - t) (sub_nonneg.mpr htT))
    refine ((hD_deriv t).rpow_const (Or.inl hg_pos.ne')).congr_deriv ?_
    dsimp only [α₀, β₀]
    rw [Real.rpow_sub hg_pos, Real.rpow_one]
    field_simp [hg_pos.ne', hc.ne']
  let β₁ : ℝ → ℝ := fun t ↦ θ + (-b * θ + (1 / 2) * c ^ 2 * θ ^ 2) * (t - T)
  let α₁ : ℝ → ℝ := fun t ↦ 1 + a * θ * (t - T)
  let β : ℝ → ℝ := fun t ↦ if t ≤ T then β₀ t else β₁ t
  let α : ℝ → ℝ := fun t ↦ if t ≤ T then α₀ t else α₁ t
  have hg_cont : Continuous (fun t ↦ g (T - t)) :=
    continuous_const.add
      (continuous_const.mul ((continuous_cirPhi b).comp (continuous_const.sub continuous_id)))
  have hβ₀_cont : ContinuousOn β₀ (Set.Iic T) :=
    ContinuousOn.div (by fun_prop) hg_cont.continuousOn
      fun t ht ↦ (lt_of_lt_of_le zero_lt_one (hg_ge_one (T - t) (sub_nonneg.mpr ht))).ne'
  have hα₀_cont : ContinuousOn α₀ (Set.Iic T) := hg_cont.continuousOn.rpow_const
    fun t ht ↦ Or.inl (lt_of_lt_of_le zero_lt_one (hg_ge_one (T - t) (sub_nonneg.mpr ht))).ne'
  obtain ⟨hβ_cd, hβ_deriv⟩ := contDiff_one_splice
    (f₁ := β₀) (f₂ := β₁) (f₁' := fun t ↦ -b * β₀ t + (1 / 2) * c ^ 2 * (β₀ t) ^ 2)
    (f₂' := fun _ ↦ -b * θ + (1 / 2) * c ^ 2 * θ ^ 2) hβ₀_deriv
    (fun t _ ↦ ((((hasDerivAt_id t).sub_const T).const_mul
      (-b * θ + (1 / 2) * c ^ 2 * θ ^ 2)).const_add θ).congr_deriv (by ring))
    (by simp [β₀, β₁, hg0]) (by simp [β₀, hg0])
    ((continuousOn_const.mul hβ₀_cont).add (continuousOn_const.mul (hβ₀_cont.pow 2)))
    continuousOn_const
  obtain ⟨hα_cd, hα_deriv⟩ := contDiff_one_splice
    (f₁ := α₀) (f₂ := α₁) (f₁' := fun t ↦ a * α₀ t * β₀ t) (f₂' := fun _ ↦ a * θ) hα₀_deriv
    (fun t _ ↦ ((((hasDerivAt_id t).sub_const T).const_mul (a * θ)).const_add 1).congr_deriv
      (by ring))
    (by simp [α₀, α₁, hg0]) (by simp [α₀, β₀, hg0])
    ((continuousOn_const.mul hα₀_cont).mul hβ₀_cont) continuousOn_const
  have hM := hX.isItoProcess.exp_affine_spaceTime hα_cd hβ_cd
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ α (t : ℝ) * Real.exp (-β (t : ℝ) * X t ω)
  let μM : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-β (t : ℝ) * X t ω) *
    (deriv α (t : ℝ) - α (t : ℝ) * deriv β (t : ℝ) * X t ω -
      α (t : ℝ) * β (t : ℝ) * (a + b * X t ω) +
      (1 / 2) * α (t : ℝ) * (β (t : ℝ)) ^ 2 * (c * Real.sqrt (X t ω)) ^ 2)
  let σM : ℝ≥0 → Ω → ℝ := fun t ω ↦
    -α (t : ℝ) * β (t : ℝ) * Real.exp (-β (t : ℝ) * X t ω) * (c * Real.sqrt (X t ω))
  have hβ_nn : ∀ t ≤ T, 0 ≤ β t := fun t htT ↦ by
    dsimp only [β]; rw [ite_eq_left htT]
    exact div_nonneg (mul_nonneg hθ (Real.exp_pos _).le)
      (lt_of_lt_of_le zero_lt_one (hg_ge_one (T - t) (sub_nonneg.mpr htT))).le
  have hα_pos : ∀ t ≤ T, 0 < α t := fun t htT ↦ by
    dsimp only [α]; rw [ite_eq_left htT]
    exact Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (hg_ge_one (T - t) (sub_nonneg.mpr htT))) _
  have hα_le_one : ∀ t ≤ T, α t ≤ 1 := fun t htT ↦ by
    dsimp only [α]; rw [ite_eq_left htT]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (hg_ge_one (T - t) (sub_nonneg.mpr htT)) (neg_nonpos.mpr (by positivity))
  let K : ℝ := c * Real.sqrt (θ * max 1 (Real.exp (b * T)))
  have hK0 : 0 ≤ K := by positivity
  have h_drift_zero : ∀ (t : ℝ≥0) ω, t ≤ t₂ → 0 ≤ X t ω → μM t ω = 0 := by
    intro t ω htt₂ hXnn
    have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htt₂
    dsimp only [μM, α, β]
    rw [hα_deriv (t : ℝ) htT, hβ_deriv (t : ℝ) htT, ite_eq_left htT, ite_eq_left htT,
      mul_pow, Real.sq_sqrt hXnn]
    ring
  have h_diff_bdd : ∀ (t : ℝ≥0) ω, t ≤ t₂ → 0 ≤ X t ω → |σM t ω| ≤ K := by
    intro t ω htt₂ hXnn
    have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htt₂
    have hβt_nn := hβ_nn (t : ℝ) htT
    have hαt_pos := hα_pos (t : ℝ) htT
    have hαt_le := hα_le_one (t : ℝ) htT
    have hβt_le : β (t : ℝ) ≤ θ * max 1 (Real.exp (b * T)) := by
      dsimp only [β]; rw [ite_eq_left htT]
      have hexp_le : Real.exp (b * (T - (t : ℝ))) ≤ max 1 (Real.exp (b * T)) := by
        rcases le_total 0 b with _ | hb0
        · exact (Real.exp_le_exp.mpr (by nlinarith [t.coe_nonneg])).trans (le_max_right _ _)
        · exact (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg hb0 (sub_nonneg.mpr htT))).trans (le_max_left _ _)
      exact (div_le_self (by positivity) (hg_ge_one (T - (t : ℝ)) (sub_nonneg.mpr htT))).trans
        (mul_le_mul_of_nonneg_left hexp_le hθ)
    have hrt :
        Real.sqrt (β (t : ℝ)) * Real.sqrt (β (t : ℝ) * X t ω) = β (t : ℝ) * Real.sqrt (X t ω) := by
      rw [Real.sqrt_mul hβt_nn, ← mul_assoc, Real.mul_self_sqrt hβt_nn]
    have habs : |σM t ω| = c * α (t : ℝ) * Real.sqrt (β (t : ℝ)) *
        (Real.sqrt (β (t : ℝ) * X t ω) * Real.exp (-(β (t : ℝ) * X t ω))) := by
      dsimp only [σM]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hαt_pos, abs_of_nonneg hβt_nn,
        abs_of_pos (Real.exp_pos _), abs_of_pos hc, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc α (t : ℝ) * β (t : ℝ) * Real.exp (-β (t : ℝ) * X t ω) * (c * Real.sqrt (X t ω))
          = c * α (t : ℝ) * (β (t : ℝ) * Real.sqrt (X t ω)) *
              Real.exp (-(β (t : ℝ) * X t ω)) := by ring_nf
        _ = c * α (t : ℝ) * (Real.sqrt (β (t : ℝ)) * Real.sqrt (β (t : ℝ) * X t ω)) *
              Real.exp (-(β (t : ℝ) * X t ω)) := by rw [← hrt]
        _ = c * α (t : ℝ) * Real.sqrt (β (t : ℝ)) *
              (Real.sqrt (β (t : ℝ) * X t ω) * Real.exp (-(β (t : ℝ) * X t ω))) := by ring
    rw [habs]
    calc c * α (t : ℝ) * Real.sqrt (β (t : ℝ)) *
          (Real.sqrt (β (t : ℝ) * X t ω) * Real.exp (-(β (t : ℝ) * X t ω)))
        ≤ c * 1 * Real.sqrt (θ * max 1 (Real.exp (b * T))) * 1 := by
          gcongr; exact sqrt_mul_exp_neg_le_one (mul_nonneg hβt_nn hXnn)
      _ = K := by ring
  let σ_tilde : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ t₂ ∧ |σM t ω| ≤ K then σM t ω else 0
  have hσ_tilde_pred : IsStronglyPredictable ℱ σ_tilde := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hM.locallyBrownianIntegrable_diff.isStronglyPredictable.ite
      ((measurableSet_Iic.preimage ℱ.measurable_fst_predictable).inter (measurableSet_Iic.preimage
        (continuous_abs.measurable.comp
          hM.locallyBrownianIntegrable_diff.isStronglyPredictable.measurable)))
      stronglyMeasurable_zero
  have hσ_tilde_bi : BrownianIntegrable ℱ P σ_tilde :=
    ⟨hσ_tilde_pred, fun _ ↦
      MemLp.of_bound (hσ_tilde_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      K (.of_forall fun ⟨t, ω⟩ ↦ by
        change |σ_tilde t ω| ≤ K
        dsimp only [σ_tilde]
        split_ifs with hcond
        · exact hcond.2
        · rw [abs_zero]; exact hK0)⟩
  have hW := hX.isItoProcess.isFilteredPreBrownian
  have hcW := hX.isItoProcess.ae_continuous_W
  have hM_diff : (fun ω ↦ M t₂ ω - M t₁ ω) =ᵐ[P]
      fun ω ↦ hW.itoIntegral σ_tilde t₂ ω - hW.itoIntegral σ_tilde t₁ ω := by
    filter_upwards [hM.eq_indist, hX.ae_nonneg,
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hcW hM.locallyBrownianIntegrable_diff
        hσ_tilde_bi t₁,
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hcW hM.locallyBrownianIntegrable_diff
        hσ_tilde_bi t₂]
      with ω hMeq hXnn hloc1 hloc2
    have hd1 : (∫ s in Set.Ioc 0 t₁, μM s ω ∂nnvolume) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ h_drift_zero s ω (hs.2.trans ht.le) (hXnn s)
    have hd2 : (∫ s in Set.Ioc 0 t₂, μM s ω ∂nnvolume) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ h_drift_zero s ω hs.2 (hXnn s)
    have hi1 : hW.localItoIntegral (fun t ω ↦ ((-α (t : ℝ) * β (t : ℝ)) *
        Real.exp (-β (t : ℝ) * X t ω) * (c * Real.sqrt (X t ω)))) t₁ ω =
        hW.itoIntegral σ_tilde t₁ ω :=
      hloc1 fun s hs ↦
        (ite_eq_left ⟨hs.2.trans ht.le, h_diff_bdd s ω (hs.2.trans ht.le) (hXnn s)⟩).symm
    have hi2 : hW.localItoIntegral (fun t ω ↦ ((-α (t : ℝ) * β (t : ℝ)) *
        Real.exp (-β (t : ℝ) * X t ω) * (c * Real.sqrt (X t ω)))) t₂ ω =
        hW.itoIntegral σ_tilde t₂ ω :=
      hloc2 fun s hs ↦ (ite_eq_left ⟨hs.2, h_diff_bdd s ω hs.2 (hXnn s)⟩).symm
    have hM1 := hMeq t₁; have hM2 := hMeq t₂
    change M t₁ ω = M 0 ω + (∫ s in Set.Ioc 0 t₁, μM s ω ∂nnvolume) + _ at hM1
    change M t₂ ω = M 0 ω + (∫ s in Set.Ioc 0 t₂, μM s ω ∂nnvolume) + _ at hM2
    rw [hd1, add_zero, hi1] at hM1
    rw [hd2, add_zero, hi2] at hM2
    linarith
  have hM_int : ∀ t ≤ t₂, Integrable (M t) P := fun t htt₂ ↦
    Integrable.of_bound ((hM.stronglyAdapted_X t).mono (ℱ.le t)).aestronglyMeasurable 1
      (hX.ae_nonneg.mono fun ω hXnn ↦ by
        have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htt₂
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hα_pos (t : ℝ) htT), abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (-β (t : ℝ) * X t ω) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hβ_nn (t : ℝ) htT)) (hXnn t))
        exact (mul_le_mul_of_nonneg_right (hα_le_one (t : ℝ) htT) (Real.exp_pos _).le).trans
          (by simpa using hexp1))
  have hmart := hW.martingale_itoIntegral hcW hσ_tilde_bi
  have hcond_M : P[M t₂ | ℱ t₁] =ᵐ[P] M t₁ := by
    filter_upwards [condExp_congr_ae (m := ℱ t₁) (hM_diff.mono fun ω hω ↦ show M t₂ ω = M t₁ ω +
        (hW.itoIntegral σ_tilde t₂ ω - hW.itoIntegral σ_tilde t₁ ω) by linarith),
      condExp_add (m := ℱ t₁) (hM_int t₁ ht.le) ((hmart.integrable t₂).sub (hmart.integrable t₁)),
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t₁) (hM.stronglyAdapted_X t₁)
        (hM_int t₁ ht.le)),
      condExp_sub (m := ℱ t₁) (hmart.integrable t₂) (hmart.integrable t₁),
      hmart.condExp_ae_eq ht.le,
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t₁) (hmart.stronglyAdapted t₁)
        (hmart.integrable t₁))]
      with ω h1 h2 h3 h4 h5 h6
    change P[M t₁ | ℱ t₁] ω = M t₁ ω at h3
    change P[M t₂ | ℱ t₁] ω =
      P[M t₁ + (hW.itoIntegral σ_tilde t₂ - hW.itoIntegral σ_tilde t₁) | ℱ t₁] ω at h1
    simp only [Pi.add_apply, Pi.sub_apply] at h2 h4 h5 h6
    linarith
  have hMt₂ : M t₂ = fun ω ↦ Real.exp (-θ * X t₂ ω) := by
    ext ω; dsimp only [M, α, β]
    rw [ite_eq_left le_rfl, ite_eq_left le_rfl,
      show β₀ T = θ by simp [β₀, hg0], show α₀ T = 1 by simp [α₀, hg0], one_mul]
  have hMt₁ : M t₁ = fun ω ↦
      (1 + 2 * θ * Real.exp (b * h) / cirEta b c h) ^ (-(2 * a / c ^ 2)) *
        Real.exp (-(θ * Real.exp (b * h) /
          (1 + 2 * θ * Real.exp (b * h) / cirEta b c h)) * X t₁ ω) := by
    ext ω
    have ht₁T : (t₁ : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht.le
    have hg_eq : g h = 1 + 2 * θ * Real.exp (b * h) / cirEta b c h := by
      dsimp only [g]
      rw [mul_assoc ((1 / 2) * c ^ 2) θ (cirPhi b h), mul_comm θ (cirPhi b h),
        ← mul_assoc ((1 / 2) * c ^ 2) (cirPhi b h) θ, half_sq_mul_cirPhi_eq b hc.ne' hh.ne']
      ring
    simp only [M, α, β, ite_eq_left ht₁T, α₀, β₀, show T - (t₁ : ℝ) = h from rfl, hg_eq]
  rwa [hMt₂, hMt₁] at hcond_M

/-- **Laplace transform uniqueness on $[0, \infty)$**: two probability measures on $\mathbb{R}$
supported on $[0, \infty)$ whose Laplace transforms agree for all $\theta > 0$ are equal. -/
theorem eq_of_integral_exp_neg_mul_eq_of_pos {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (heq : ∀ θ : ℝ, 0 < θ → ∫ x, Real.exp (-θ * x) ∂μ = ∫ x, Real.exp (-θ * x) ∂ν) : μ = ν := by
  let μ₀ : Measure ℝ≥0 := μ.comap ((↑) : ℝ≥0 → ℝ)
  let ν₀ : Measure ℝ≥0 := ν.comap ((↑) : ℝ≥0 → ℝ)
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap_μ : μ₀.map ((↑) : ℝ≥0 → ℝ) = μ := by
    rw [hemb.map_comap, NNReal.range_coe]; exact Measure.restrict_eq_self_of_ae_mem hμ
  have hmap_ν : ν₀.map ((↑) : ℝ≥0 → ℝ) = ν := by
    rw [hemb.map_comap, NNReal.range_coe]; exact Measure.restrict_eq_self_of_ae_mem hν
  have hfin_μ : IsFiniteMeasure μ₀ :=
    ⟨by rw [hemb.comap_apply, Set.image_univ, NNReal.range_coe]; exact measure_lt_top μ _⟩
  have hfin_ν : IsFiniteMeasure ν₀ :=
    ⟨by rw [hemb.comap_apply, Set.image_univ, NNReal.range_coe]; exact measure_lt_top ν _⟩
  have h0_eq : μ₀ = ν₀ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
    have hL :
        (∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂μ₀) = ∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂μ := by
      conv_rhs => rw [← hmap_μ]
      exact (hemb.integral_map (fun x : ℝ ↦ Real.exp (-(n : ℝ) * x))).symm
    have hR :
        (∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂ν₀) = ∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂ν := by
      conv_rhs => rw [← hmap_ν]
      exact (hemb.integral_map (fun x : ℝ ↦ Real.exp (-(n : ℝ) * x))).symm
    rw [hL, hR]
    rcases n with _ | k
    · simp
    · exact heq (k + 1 : ℕ) (Nat.cast_pos.mpr (Nat.succ_pos k))
  rw [← hmap_μ, ← hmap_ν, h0_eq]

/-- **Laplace transform uniqueness on $[0, \infty)$**: two probability measures on $\mathbb{R}$
supported on $[0, \infty)$ whose Laplace transforms agree for all $\theta \ge 0$ are equal. -/
theorem eq_of_integral_exp_neg_mul_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (heq : ∀ θ : ℝ, 0 ≤ θ → ∫ x, Real.exp (-θ * x) ∂μ = ∫ x, Real.exp (-θ * x) ∂ν) : μ = ν :=
  eq_of_integral_exp_neg_mul_eq_of_pos hμ hν fun θ hθ ↦ heq θ hθ.le

/-! ### 3. Noncentral chi-squared transition laws and cdf series -/

section TransitionLaws

private noncomputable def cirTransitionMeasure (a b c h : ℝ) (z : ℝ≥0) : Measure ℝ :=
  (noncentralChiSquaredMeasure (4 * a / c ^ 2)
    ⟨max 0 ((z : ℝ) * cirEta b c h), le_max_left 0 _⟩).map
    (fun y ↦ y * Real.exp (b * h) / cirEta b c h)

private lemma measurable_cirTransitionMeasure (a b c h : ℝ) :
    Measurable (cirTransitionMeasure a b c h) := by
  have hsub :
      Measurable (fun z : ℝ≥0 ↦ (⟨max 0 ((z : ℝ) * cirEta b c h), le_max_left 0 _⟩ : ℝ≥0)) :=
    (measurable_const.max (NNReal.continuous_coe.measurable.mul_const (cirEta b c h))).subtype_mk
  have hf : Measurable (fun y : ℝ ↦ y * Real.exp (b * h) / cirEta b c h) := by fun_prop
  exact (Measure.measurable_map _ hf).comp
    (measurable_noncentralChiSquaredMeasure.comp (measurable_const.prodMk hsub))

private lemma isProbabilityMeasure_cirTransitionMeasure {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {c : ℝ} (hc : 0 < c) (h : ℝ) (z : ℝ≥0) :
    IsProbabilityMeasure (cirTransitionMeasure a b c h z) :=
  have := isProbabilityMeasure_noncentralChiSquaredMeasure (k := 4 * a / c ^ 2) (by positivity)
    ⟨max 0 ((z : ℝ) * cirEta b c h), le_max_left 0 _⟩
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
    (fun y : ℝ ↦ y * Real.exp (b * h) / cirEta b c h)).aemeasurable).mpr inferInstance

private lemma ae_nonneg_cirTransitionMeasure (a b : ℝ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (z : ℝ≥0) : ∀ᵐ y ∂(cirTransitionMeasure a b c h z), 0 ≤ y := by
  have hη := cirEta_pos b hc hh
  rw [cirTransitionMeasure, ae_map_iff (by fun_prop : Measurable
    (fun y : ℝ ↦ y * Real.exp (b * h) / cirEta b c h)).aemeasurable measurableSet_Ici]
  exact (ae_nonneg_noncentralChiSquaredMeasure _ _).mono fun y hy ↦ by positivity

private lemma cirTransitionMeasure_Iic {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {c h : ℝ} (hc : 0 < c)
    (hh : 0 < h) (z : ℝ≥0) (x : ℝ) :
    cirTransitionMeasure a b c h z (Set.Iic x) =
      ENNReal.ofReal (cdf (noncentralChiSquaredMeasure (4 * a / c ^ 2)
        ⟨(z : ℝ) * cirEta b c h, mul_nonneg z.coe_nonneg (cirEta_pos b hc hh).le⟩)
        (x * cirEta b c h / Real.exp (b * h))) := by
  have hη := cirEta_pos b hc hh
  have hexp := Real.exp_pos (b * h)
  let l : ℝ≥0 := ⟨(z : ℝ) * cirEta b c h, mul_nonneg z.coe_nonneg hη.le⟩
  have hprob := isProbabilityMeasure_noncentralChiSquaredMeasure (k := 4 * a / c ^ 2)
    (by positivity) l
  have hmax : (⟨max 0 ((z : ℝ) * cirEta b c h), le_max_left 0 _⟩ : ℝ≥0) = l :=
    NNReal.eq (max_eq_right (mul_nonneg z.coe_nonneg hη.le))
  rw [cirTransitionMeasure, hmax, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun y : ℝ ↦ y * Real.exp (b * h) / cirEta b c h) ⁻¹' Set.Iic x =
      Set.Iic (x * cirEta b c h / Real.exp (b * h)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [div_le_iff₀ hη, le_div_iff₀ hexp]
  rw [hpre, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma integral_exp_neg_cirTransitionMeasure {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {c h : ℝ}
    (hc : 0 < c) (hh : 0 < h) (z : ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫ y, Real.exp (-θ * y) ∂(cirTransitionMeasure a b c h z)) =
      (1 + 2 * θ * Real.exp (b * h) / cirEta b c h) ^ (-(2 * a / c ^ 2)) *
        Real.exp (-(θ * Real.exp (b * h) /
          (1 + 2 * θ * Real.exp (b * h) / cirEta b c h)) * (z : ℝ)) := by
  have hη := cirEta_pos b hc hh
  let l : ℝ≥0 := ⟨(z : ℝ) * cirEta b c h, mul_nonneg z.coe_nonneg hη.le⟩
  have hmax : (⟨max 0 ((z : ℝ) * cirEta b c h), le_max_left 0 _⟩ : ℝ≥0) = l :=
    NNReal.eq (max_eq_right (mul_nonneg z.coe_nonneg hη.le))
  rw [cirTransitionMeasure, hmax, integral_map (by fun_prop : Measurable
    (fun y : ℝ ↦ y * Real.exp (b * h) / cirEta b c h)).aemeasurable (by fun_prop)]
  let u : ℝ := -(θ * Real.exp (b * h) / cirEta b c h)
  have hu_lt : u < 2⁻¹ := by have : u ≤ 0 := neg_nonpos.mpr (by positivity); linarith
  rw [show (fun y : ℝ ↦ Real.exp (-θ * (y * Real.exp (b * h) / cirEta b c h))) =
    fun y ↦ Real.exp (u * y) from funext fun y ↦ by dsimp only [u]; ring_nf]
  change mgf id (noncentralChiSquaredMeasure (4 * a / c ^ 2) l) u = _
  rw [mgf_id_noncentralChiSquaredMeasure (by positivity) l hu_lt]
  have hbase : 1 - 2 * u = 1 + 2 * θ * Real.exp (b * h) / cirEta b c h := by dsimp only [u]; ring
  have hexp_arg : (l : ℝ) * u / (1 - 2 * u) =
      -(θ * Real.exp (b * h) / (1 + 2 * θ * Real.exp (b * h) / cirEta b c h)) * (z : ℝ) := by
    rw [hbase]
    change ((z : ℝ) * cirEta b c h) * (-(θ * Real.exp (b * h) / cirEta b c h)) /
      (1 + 2 * θ * Real.exp (b * h) / cirEta b c h) = _
    field_simp [hη.ne']
  have hpow : -(4 * a / c ^ 2 / 2) = -(2 * a / c ^ 2) := by ring
  rw [hexp_arg, hbase, hpow]

private lemma cir_condMeasure_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRProcess ℱ W P a b c X)
    {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) {A : Set Ω} (hA : MeasurableSet[ℱ t₁] A)
    (hPA0 : P A ≠ 0) (hPA_top : P A ≠ ⊤) :
    let h : ℝ := (t₂ : ℝ) - t₁
    let PA : Measure Ω := (P A)⁻¹ • P.restrict A
    let Z : Ω → ℝ≥0 := fun ω ↦ ⟨max 0 (X t₁ ω), le_max_left 0 _⟩
    PA.map (X t₂) = (PA.map Z).bind (cirTransitionMeasure a b c h) := by
  intro h PA Z
  have := (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hh : 0 < h := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  have hη := cirEta_pos b hc hh
  have hXt₂_meas : Measurable (X t₂) :=
    (hX.isItoProcess.stronglyAdapted_X t₂).measurable.mono (ℱ.le t₂) le_rfl
  have hZ_meas : Measurable[ℱ t₁] Z :=
    (measurable_const.max (hX.isItoProcess.stronglyAdapted_X t₁).measurable).subtype_mk
  have hZ_amb : Measurable Z := hZ_meas.mono (ℱ.le t₁) le_rfl
  have hκ_meas := measurable_cirTransitionMeasure a b c h
  have hPA_prob : IsProbabilityMeasure PA := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hPA0 hPA_top]⟩
  have hPA_ae : ∀ᵐ ω ∂PA, ∀ t, 0 ≤ X t ω :=
    MeasureTheory.Measure.ae_smul_measure (ae_restrict_of_ae hX.ae_nonneg) _
  have hμA_prob : IsProbabilityMeasure (PA.map (X t₂)) :=
    (Measure.isProbabilityMeasure_map_iff hXt₂_meas.aemeasurable).mpr inferInstance
  have hμA_nn : ∀ᵐ y ∂(PA.map (X t₂)), 0 ≤ y := by
    rw [ae_map_iff hXt₂_meas.aemeasurable measurableSet_Ici]
    exact hPA_ae.mono fun ω hω ↦ hω t₂
  have hPAZ_prob : IsProbabilityMeasure (PA.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_amb.aemeasurable).mpr inferInstance
  have hκ_prob : ∀ z, IsProbabilityMeasure (cirTransitionMeasure a b c h z) :=
    fun z ↦ isProbabilityMeasure_cirTransitionMeasure ha b hc h z
  have hνA_prob : IsProbabilityMeasure ((PA.map Z).bind (cirTransitionMeasure a b c h)) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]; simp [measure_univ]⟩
  have hνA_nn : ∀ᵐ y ∂((PA.map Z).bind (cirTransitionMeasure a b c h)), 0 ≤ y := by
    rw [ae_iff]
    change ((PA.map Z).bind (cirTransitionMeasure a b c h)) (Set.Ici (0 : ℝ))ᶜ = 0
    rw [Measure.bind_apply measurableSet_Ici.compl hκ_meas.aemeasurable]
    have hnull : ∀ z : ℝ≥0, cirTransitionMeasure a b c h z (Set.Ici (0 : ℝ))ᶜ = 0 :=
      fun z ↦ ae_iff.mp (ae_nonneg_cirTransitionMeasure a b hc hh z)
    simp_rw [hnull]
    simp
  refine eq_of_integral_exp_neg_mul_eq hμA_nn hνA_nn fun θ hθ ↦ ?_
  let Aθ : ℝ := (1 + 2 * θ * Real.exp (b * h) / cirEta b c h) ^ (-(2 * a / c ^ 2))
  let Bθ : ℝ := θ * Real.exp (b * h) / (1 + 2 * θ * Real.exp (b * h) / cirEta b c h)
  have hL : (∫ y, Real.exp (-θ * y) ∂(PA.map (X t₂))) =
      (P A).toReal⁻¹ * ∫ ω in A, Real.exp (-θ * X t₂ ω) ∂P := by
    rw [integral_map hXt₂_meas.aemeasurable (by fun_prop)]
    simp only [PA, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have hint_exp : Integrable (fun ω ↦ Real.exp (-θ * X t₂ ω)) P :=
    Integrable.of_bound ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.comp
      hXt₂_meas).aestronglyMeasurable 1 (hX.ae_nonneg.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (hω t₂))
  have hL2 :
      (∫ ω in A, Real.exp (-θ * X t₂ ω) ∂P) = ∫ ω in A, Aθ * Real.exp (-Bθ * (Z ω : ℝ)) ∂P := by
    rw [← setIntegral_condExp (ℱ.le t₁) hint_exp hA]
    refine setIntegral_congr_ae (ℱ.le t₁ A hA) ?_
    filter_upwards [condExp_exp_neg_mul_isCIRProcess ha hc hX ht hθ, hX.ae_nonneg]
      with ω hω hnn _
    rw [hω, show (Z ω : ℝ) = X t₁ ω from max_eq_right (hnn t₁)]
  have hR : (∫ y, Real.exp (-θ * y) ∂((PA.map Z).bind (cirTransitionMeasure a b c h))) =
      (P A).toReal⁻¹ * ∫ ω in A, Aθ * Real.exp (-Bθ * (Z ω : ℝ)) ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ (Real.exp_pos _).le) (by fun_prop),
      Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop)]
    have hinner : (fun z : ℝ≥0 ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (-θ * y)) ∂(cirTransitionMeasure a b c h z)) =
        fun z : ℝ≥0 ↦ ENNReal.ofReal (Aθ * Real.exp (-Bθ * (z : ℝ))) := funext fun z ↦ by
      have hint_κ : Integrable (fun y ↦ Real.exp (-θ * y)) (cirTransitionMeasure a b c h z) :=
        Integrable.of_bound (by fun_prop) 1 ((ae_nonneg_cirTransitionMeasure a b hc hh z).mono
          fun y hy ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) hy)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_κ (.of_forall fun y ↦ (Real.exp_pos _).le),
        integral_exp_neg_cirTransitionMeasure ha b hc hh z hθ]
    have hinner_meas :
        Measurable (fun z : ℝ≥0 ↦ ENNReal.ofReal (Aθ * Real.exp (-Bθ * (z : ℝ)))) :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).measurable
    rw [hinner, lintegral_map hinner_meas hZ_amb]
    have hint_Z : Integrable (fun ω ↦ Aθ * Real.exp (-Bθ * (Z ω : ℝ))) PA := by
      refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ ?_)
      have hD1 : 1 ≤ 1 + 2 * θ * Real.exp (b * h) / cirEta b c h := by
        have : 0 ≤ 2 * θ * Real.exp (b * h) / cirEta b c h := by positivity
        linarith
      have hexpZ : Real.exp (-Bθ * (Z ω : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Z ω).coe_nonneg)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hD1 (neg_nonpos.mpr (by positivity)))
        (Real.exp_pos _).le).trans (by simpa using hexpZ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Z (.of_forall fun ω ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ by positivity)]
    simp only [PA, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  exact hL.trans (hL2.symm ▸ hR.symm)

/-- **Exact noncentral chi-squared transition law of a CIR diffusion**: for any CIR process $X$
with parameters $(a, b, c)$ ($a \ge 0, b \in \mathbb{R}, c > 0$), times $t_1 < t_2$ with
$h = t_2 - t_1 > 0$, and $x \in \mathbb{R}$,
$$
  \mathbb{P}(X_{t_2} \le x \mid \mathcal{F}_{t_1})
  = F_{\chi'^2_{4a/c^2}(\max(0, X_{t_1})\,\eta_{b,c}(h))}\!\left(
    \frac{x\,\eta_{b,c}(h)}{e^{bh}}\right)
  \quad \mathbb{P}\text{-a.s.}
$$ -/
theorem condExp_Iic_isCIRProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRProcess ℱ W P a b c X)
    {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) (x : ℝ) :
    let h : ℝ := (t₂ : ℝ) - t₁
    P[(Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ∘ X t₂ | ℱ t₁] =ᵐ[P] fun ω ↦
      cdf (noncentralChiSquaredMeasure (4 * a / c ^ 2)
        ⟨max 0 (X t₁ ω) * cirEta b c h,
          mul_nonneg (le_max_left _ _)
            (cirEta_pos b hc (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht))).le⟩)
        (x * cirEta b c h / Real.exp (b * h)) := by
  intro h
  have := (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hh : 0 < h := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  have hη := cirEta_pos b hc hh
  let η_nn : ℝ≥0 := ⟨cirEta b c h, hη.le⟩
  let Z : Ω → ℝ≥0 := fun ω ↦ ⟨max 0 (X t₁ ω), le_max_left 0 _⟩
  have hZ_meas : Measurable[ℱ t₁] Z :=
    (measurable_const.max (hX.isItoProcess.stronglyAdapted_X t₁).measurable).subtype_mk
  have hZ_amb : Measurable Z := hZ_meas.mono (ℱ.le t₁) le_rfl
  have hXt₂_meas : Measurable (X t₂) :=
    (hX.isItoProcess.stronglyAdapted_X t₂).measurable.mono (ℱ.le t₂) le_rfl
  have hκ_meas := measurable_cirTransitionMeasure a b c h
  let G : Ω → ℝ := fun ω ↦
    cdf (noncentralChiSquaredMeasure (4 * a / c ^ 2) (Z ω * η_nn))
      (x * cirEta b c h / Real.exp (b * h))
  have hcdf_meas : Measurable (fun l : ℝ≥0 ↦
      cdf (noncentralChiSquaredMeasure (4 * a / c ^ 2) l)
        (x * cirEta b c h / Real.exp (b * h))) := by
    have heq : (fun l : ℝ≥0 ↦ cdf (noncentralChiSquaredMeasure (4 * a / c ^ 2) l)
        (x * cirEta b c h / Real.exp (b * h))) =
        fun l : ℝ≥0 ↦ (noncentralChiSquaredMeasure (4 * a / c ^ 2) l
          (Set.Iic (x * cirEta b c h / Real.exp (b * h)))).toReal := funext fun l ↦ by
      have := isProbabilityMeasure_noncentralChiSquaredMeasure (k := 4 * a / c ^ 2)
        (by positivity) l
      rw [cdf_eq_real, measureReal_def]
    rw [heq]
    exact ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Iic).comp
      (measurable_noncentralChiSquaredMeasure.comp (measurable_const.prodMk measurable_id)))
  have hG_sm : StronglyMeasurable[ℱ t₁] G :=
    (hcdf_meas.comp (hZ_meas.mul_const η_nn)).stronglyMeasurable
  have hG_int : Integrable G P :=
    Integrable.of_bound (hG_sm.mono (ℱ.le t₁)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      have := isProbabilityMeasure_noncentralChiSquaredMeasure (k := 4 * a / c ^ 2) (by positivity)
        (Z ω * η_nn)
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)
  let f : Ω → ℝ := (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ∘ X t₂
  have hf_int : Integrable f P :=
    Integrable.of_bound ((measurable_const.indicator measurableSet_Iic).comp
      hXt₂_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simp only [f]; by_cases hx : X t₂ ω ∈ Set.Iic x <;> simp [hx])
  have hcond : P[f | ℱ t₁] =ᵐ[P] G := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t₁) hf_int
      (fun A _ _ ↦ hG_int.integrableOn) (fun A hA _ ↦ ?_) hG_sm.aestronglyMeasurable).symm
    rcases eq_or_ne (P A) 0 with hPA0 | hPA0
    · rw [setIntegral_measure_zero G hPA0, setIntegral_measure_zero f hPA0]
    have hPA_top : P A ≠ ⊤ := measure_ne_top P A
    let PA : Measure Ω := (P A)⁻¹ • P.restrict A
    have hμν := cir_condMeasure_eq ha hc hX ht hA hPA0 hPA_top
    have hIic : ((PA.map (X t₂)) (Set.Iic x)).toReal =
        (((PA.map Z).bind (cirTransitionMeasure a b c h)) (Set.Iic x)).toReal := by rw [hμν]
    have hIicL : ((PA.map (X t₂)) (Set.Iic x)).toReal = (P A).toReal⁻¹ * ∫ ω in A, f ω ∂P := by
      rw [Measure.map_apply hXt₂_meas measurableSet_Iic, smul_apply,
        Measure.restrict_apply (hXt₂_meas measurableSet_Iic), Set.inter_comm, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv]
      congr 1
      change (P (A ∩ X t₂ ⁻¹' Set.Iic x)).toReal =
        ∫ ω in A, (X t₂ ⁻¹' Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
      rw [setIntegral_indicator (hXt₂_meas measurableSet_Iic), setIntegral_const,
        Measure.real_def, smul_eq_mul, mul_one]
    have hIicR : (((PA.map Z).bind (cirTransitionMeasure a b c h)) (Set.Iic x)).toReal =
        (P A).toReal⁻¹ * ∫ ω in A, G ω ∂P := by
      rw [Measure.bind_apply measurableSet_Iic hκ_meas.aemeasurable]
      have hκ_eq : (fun z : ℝ≥0 ↦ cirTransitionMeasure a b c h z (Set.Iic x)) = fun z : ℝ≥0 ↦
          ENNReal.ofReal (cdf (noncentralChiSquaredMeasure (4 * a / c ^ 2)
            (z * η_nn)) (x * cirEta b c h / Real.exp (b * h))) := funext fun z ↦ by
        rw [cirTransitionMeasure_Iic ha b hc hh z x,
          show (⟨(z : ℝ) * cirEta b c h, mul_nonneg z.coe_nonneg hη.le⟩ : ℝ≥0) = z * η_nn from
            by ext; rfl]
      have hκ_meas_iic : Measurable (fun z : ℝ≥0 ↦ ENNReal.ofReal
          (cdf (noncentralChiSquaredMeasure (4 * a / c ^ 2) (z * η_nn))
            (x * cirEta b c h / Real.exp (b * h)))) :=
        ENNReal.measurable_ofReal.comp (hcdf_meas.comp (measurable_id.mul_const η_nn))
      rw [hκ_eq, lintegral_map hκ_meas_iic hZ_amb]
      have hG_PA : Integrable G PA :=
        (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hPA_top)
          (ENNReal.inv_ne_top.mpr hPA0)).mpr hG_int.integrableOn
      rw [← ofReal_integral_eq_lintegral_ofReal hG_PA (.of_forall fun ω ↦ cdf_nonneg _ _),
        ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ cdf_nonneg _ _)]
      simp only [PA, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      rfl
    rw [hIicL, hIicR] at hIic
    exact (mul_left_cancel₀ (inv_ne_zero (ENNReal.toReal_pos hPA0 hPA_top).ne') hIic).symm
  refine hcond.mono fun ω hω ↦ ?_
  rw [hω]; congr 2

/-- **Exact noncentral chi-squared transition law of a squared Bessel process**: specialization
of `condExp_Iic_isCIRProcess` to `a = δ`, `b = 0`, `c = 2`. -/
theorem condExp_Iic_isSquaredBesselProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {δ : ℝ}
    (hδ : 0 ≤ δ) {Y : ℝ≥0 → Ω → ℝ} (hY : IsSquaredBesselProcess ℱ B P δ Y)
    {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) (x : ℝ) :
    let h : ℝ := (t₂ : ℝ) - t₁
    P[(Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) ∘ Y t₂ | ℱ t₁] =ᵐ[P] fun ω ↦
      cdf (noncentralChiSquaredMeasure δ
        ⟨max 0 (Y t₁ ω) / h,
          div_nonneg (le_max_left _ _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.le))⟩)
        (x / h) := by
  intro h
  have hcir := condExp_Iic_isCIRProcess hδ (by norm_num : (0 : ℝ) < 2)
    (isSquaredBesselProcess_iff_isCIRProcess.mp hY) ht x
  refine hcir.mono fun ω hω ↦ ?_
  have heta : cirEta 0 2 h = 1 / h := by simp [cirEta_apply]; field_simp; ring
  have hsub :
      (⟨max 0 (Y t₁ ω) * cirEta 0 2 h,
        mul_nonneg (le_max_left _ _)
          (cirEta_pos 0 (by norm_num : (0 : ℝ) < 2)
            (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht))).le⟩ : ℝ≥0) =
      ⟨max 0 (Y t₁ ω) / h,
        div_nonneg (le_max_left _ _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.le))⟩ := by
    ext
    dsimp only
    rw [heta, one_div, div_eq_mul_inv]
  have harg : x * cirEta 0 2 h / Real.exp (0 * h) = x / h := by
    rw [heta, zero_mul, Real.exp_zero, div_one, one_div, div_eq_mul_inv]
  rw [hω]; dsimp only; rw [show 4 * δ / 2 ^ 2 = δ by ring, hsub, harg]

/-- **Poisson-weighted series representation of the noncentral chi-squared cdf**: for every
degree $k \ge 0$, noncentrality $l \ge 0$, and cutoff $x \in \mathbb{R}$,
$$
  F_{\chi'^2_k(l)}(x)
  = \sum_{n=0}^{\infty} e^{-l/2}\,\frac{(l/2)^n}{n!}\,F_{\chi^2_{k + 2n}}(x).
$$ -/
theorem noncentralChiSquared_cdf_eq_tsum {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) (x : ℝ) :
    cdf (noncentralChiSquaredMeasure k l) x = ∑' n : ℕ,
      (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ n / (n.factorial : ℝ)) *
        cdf (chiSquaredMeasure (k + 2 * n)) x :=
  (hasSum_cdf_noncentralChiSquaredMeasure hk l x).tsum_eq.symm

end TransitionLaws

end ProbabilityTheory
