module

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Weighted Radial Sturm–Liouville Equations: Identities and Picone Inequalities

This module develops the foundational calculus, Wronskian, energy, and singular Picone variational
identities on $(0, R]$ for the weighted radial Sturm–Liouville differential equation
$$w''(r) + \left(\frac{m - 1}{r} + h'(r)\right) w'(r)
  + \left(\lambda - \frac{\ell(\ell + m - 2)}{r^2}\right) w(r) = 0$$
with integer dimension $m \ge 1$, radius $R > 0$, spherical harmonic degree $\ell \in \mathbb{N}$,
spectral parameter $\lambda \in \mathbb{R}$, and radial weight $h \in C^1([0, R])$.

## Main declarations

* `ODE.IsWeightedRadialSol`, `ODE.isWeightedRadialSol_def`, `ODE.isWeightedRadialSol_iff`,
  `ODE.IsWeightedRadialSol.contDiffOn_one`: solution predicate on $(0, R]$ with $[0, R]$-continuity
  of $w$ and $w'$, linear closure under scalar multiplication and negation, and $C^1([0, R])$
  regularity.
* `ODE.IsWeightedRadialSol.hasDerivAt_divergence`,
  `ODE.IsWeightedRadialSol.isSturmLiouvilleSolOn_Icc`,
  `ODE.hasDerivAt_weightedRadial_wronskian`, `ODE.weightedRadial_wronskian_integral`,
  `ODE.IsWeightedRadialSol.energy_sub_boundary_eq`, `ODE.IsWeightedRadialSol.energy_eq`,
  `ODE.IsWeightedRadialSol.bilinear_energy_eq_of_ell_zero`: divergence-form derivative identity,
  bridge to `ODE.IsSturmLiouvilleSolOn` on compact subintervals of $(0, R]$, weighted Wronskian
  identities, energy integration by parts, and weak bilinear identity.
* `ODE.intervalIntegrable_weightedRadialRayleigh`,
  `ODE.IsWeightedRadialSol.rayleigh_le_of_pos`,
  `ODE.IsWeightedRadialSol.rayleigh_le_of_one_node`,
  `ODE.IsWeightedRadialSol.rayleigh_le_of_one_node_orth`: unconditional interval integrability of
  the singular radial Rayleigh integrand and one-dimensional Picone variational inequalities for
  positive solutions (arbitrary $\ell \in \mathbb{N}$) and one-node $\ell = 0$ solutions on the
  orthogonal complement of a ground state.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace ODE

/-! ### Solution Predicate, Divergence Form, Wronskian, and Energy Identities -/

section SolutionPredicate

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hr' : r = a := le_antisymm hr.2 hr.1
    subst hr'
    rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
    intro s hs
    simpa using mem_of_mem_nhds hs
  · have h1 : IntervalIntegrable f volume a r :=
      (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    rcases eq_or_lt_of_le hr.1 with har_eq | har
    · subst har_eq
      have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab_lt
      have h2 : StronglyMeasurableAtFilter f (𝓝[>] a) volume := by
        rw [← hnhds]
        exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo a
      have h3 : ContinuousWithinAt f (Ioi a) a := by
        rw [ContinuousWithinAt, ← hnhds]; exact (hf a hr).mono Ioo_subset_Icc_self
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1 h2 h3).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
      · subst hrb_eq
        have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab_lt
        have h2 : StronglyMeasurableAtFilter f (𝓝[≤] r) volume := by
          rw [← hnhds]; exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r
        have h3 : ContinuousWithinAt f (Iic r) r := by
          rw [ContinuousWithinAt, ← hnhds]; exact hf r hr
        exact (intervalIntegral.integral_hasDerivWithinAt_right h1 h2 h3).mono Icc_subset_Iic_self
      · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
        exact (intervalIntegral.integral_hasDerivAt_right h1
          ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
          (hf.continuousAt hmem)).hasDerivWithinAt

/-- Solution predicate on `(0, R]` for the weighted radial Sturm–Liouville eigenvalue ODE
`w''(r) + ((m - 1) / r + h'(r)) w'(r) + (lam - ℓ(ℓ + m - 2) / r²) w(r) = 0` on `(0, R)`,
with `ContDiffOn ℝ 2 w (Ioc 0 R)` and `w` and `deriv w` continuous on `[0, R]`. -/
@[expose]
def IsWeightedRadialSol (m ℓ : ℕ) (h : ℝ → ℝ) (lam R : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w (Ioc 0 R) ∧ ContinuousOn w (Icc 0 R) ∧ ContinuousOn (deriv w) (Icc 0 R) ∧
    ∀ r ∈ Ioo 0 R, deriv (deriv w) r + ((m - 1 : ℝ) / r + deriv h r) * deriv w r +
      (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * w r = 0

/-- Definitional unfolding of `ODE.IsWeightedRadialSol`. -/
theorem isWeightedRadialSol_def (m ℓ : ℕ) (h : ℝ → ℝ) (lam R : ℝ) (w : ℝ → ℝ) :
    IsWeightedRadialSol m ℓ h lam R w =
      (ContDiffOn ℝ 2 w (Ioc 0 R) ∧ ContinuousOn w (Icc 0 R) ∧
        ContinuousOn (deriv w) (Icc 0 R) ∧
        ∀ r ∈ Ioo 0 R, deriv (deriv w) r + ((m - 1 : ℝ) / r + deriv h r) * deriv w r +
          (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * w r = 0) := rfl

/-- Characterization of `ODE.IsWeightedRadialSol`. -/
@[simp, grind =]
theorem isWeightedRadialSol_iff {m ℓ : ℕ} {h : ℝ → ℝ} {lam R : ℝ} {w : ℝ → ℝ} :
    IsWeightedRadialSol m ℓ h lam R w ↔
      ContDiffOn ℝ 2 w (Ioc 0 R) ∧ ContinuousOn w (Icc 0 R) ∧ ContinuousOn (deriv w) (Icc 0 R) ∧
        ∀ r ∈ Ioo 0 R, deriv (deriv w) r + ((m - 1 : ℝ) / r + deriv h r) * deriv w r +
          (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * w r = 0 := Iff.rfl

variable {m ℓ : ℕ} {h w w₁ w₂ : ℝ → ℝ} {lam R : ℝ}

/-- `C²` regularity of `w` on `(0, R]` from `ODE.IsWeightedRadialSol`. -/
theorem IsWeightedRadialSol.contDiffOn_two (hw : IsWeightedRadialSol m ℓ h lam R w) :
    ContDiffOn ℝ 2 w (Ioc 0 R) := hw.1

/-- Continuity of `w` on `[0, R]` from `ODE.IsWeightedRadialSol`. -/
theorem IsWeightedRadialSol.continuousOn (hw : IsWeightedRadialSol m ℓ h lam R w) :
    ContinuousOn w (Icc 0 R) := hw.2.1

/-- Continuity of `deriv w` on `[0, R]` from `ODE.IsWeightedRadialSol`. -/
theorem IsWeightedRadialSol.continuousOn_deriv (hw : IsWeightedRadialSol m ℓ h lam R w) :
    ContinuousOn (deriv w) (Icc 0 R) := hw.2.2.1

/-- Pointwise ODE identity on `(0, R)` from `ODE.IsWeightedRadialSol`. -/
theorem IsWeightedRadialSol.ode_eq (hw : IsWeightedRadialSol m ℓ h lam R w) {r : ℝ}
    (hr : r ∈ Ioo 0 R) :
    deriv (deriv w) r + ((m - 1 : ℝ) / r + deriv h r) * deriv w r +
      (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * w r = 0 := hw.2.2.2 r hr

/-- At every interior point `r ∈ (0, R)`, an `ODE.IsWeightedRadialSol` has `HasDerivAt` for `w`. -/
theorem IsWeightedRadialSol.hasDerivAt_left (hw : IsWeightedRadialSol m ℓ h lam R w) {r : ℝ}
    (hr : r ∈ Ioo 0 R) : HasDerivAt w (deriv w r) r := by
  have hmem : Ioc 0 R ∈ 𝓝 r := Ioc_mem_nhds hr.1 hr.2
  exact ((hw.contDiffOn_two.differentiableOn (by norm_num) r
    (Ioo_subset_Ioc_self hr)).differentiableAt hmem).hasDerivAt

/-- At every interior point `r ∈ (0, R)`, `deriv w` has `HasDerivAt` equal to
`deriv (deriv w) r`. -/
theorem IsWeightedRadialSol.hasDerivAt_deriv (hw : IsWeightedRadialSol m ℓ h lam R w) {r : ℝ}
    (hr : r ∈ Ioo 0 R) : HasDerivAt (deriv w) (deriv (deriv w) r) r := by
  have hmem : Ioo 0 R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  have hc1 : ContDiffOn ℝ 1 (deriv w) (Ioo 0 R) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    have hcd := hw.contDiffOn_two.mono Ioo_subset_Ioc_self
    rw [h2, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hcd
    exact hcd.2.2
  exact ((hc1.differentiableOn (by norm_num) r hr).differentiableAt hmem).hasDerivAt

/-- By the fundamental theorem of calculus, an `ODE.IsWeightedRadialSol` has `HasDerivWithinAt`
within `[0, R]` equal to `deriv w r` at every `r ∈ [0, R]` when `0 < R`. -/
theorem IsWeightedRadialSol.hasDerivWithinAt_left (hw : IsWeightedRadialSol m ℓ h lam R w)
    (hR : 0 < R) {r : ℝ} (hr : r ∈ Icc 0 R) :
    HasDerivWithinAt w (deriv w r) (Icc 0 R) r := by
  have hprim : ∀ x ∈ Icc 0 R, w x = w 0 + ∫ t in (0 : ℝ)..x, deriv w t := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | _
    · simp
    · have hd : ∀ t ∈ Ioo 0 x, HasDerivAt w (deriv w t) t :=
        fun t ht ↦ hw.hasDerivAt_left ⟨ht.1, ht.2.trans_le hx.2⟩
      have hi : IntervalIntegrable (deriv w) volume 0 x :=
        (hw.continuousOn_deriv.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hw.continuousOn.mono (Icc_subset_Icc_right hx.2)) hd hi
      linarith
  exact ((hasDerivWithinAt_primitive_Icc hR.le hw.continuousOn_deriv hr).const_add (w 0)).congr
    (fun x hx ↦ hprim x hx) (hprim r hr)

/-- On `[0, R]` (`0 < R`), `derivWithin w (Icc 0 R)` agrees pointwise with `deriv w` for any
`ODE.IsWeightedRadialSol`. -/
theorem IsWeightedRadialSol.derivWithin_eq_deriv (hw : IsWeightedRadialSol m ℓ h lam R w)
    (hR : 0 < R) {r : ℝ} (hr : r ∈ Icc 0 R) :
    derivWithin w (Icc 0 R) r = deriv w r :=
  (hw.hasDerivWithinAt_left hR hr).derivWithin (uniqueDiffOn_Icc hR r hr)

/-- Every `ODE.IsWeightedRadialSol` is `C¹` on the closed interval `[0, R]` when `0 < R`. -/
theorem IsWeightedRadialSol.contDiffOn_one (hw : IsWeightedRadialSol m ℓ h lam R w) (hR : 0 < R) :
    ContDiffOn ℝ 1 w (Icc 0 R) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)]
  exact ⟨fun r hr ↦ (hw.hasDerivWithinAt_left hR hr).differentiableWithinAt,
    hw.continuousOn_deriv.congr fun r hr ↦ hw.derivWithin_eq_deriv hR hr⟩

/-- The zero function solves `ODE.IsWeightedRadialSol`. -/
theorem isWeightedRadialSol_zero (m ℓ : ℕ) (h : ℝ → ℝ) (lam R : ℝ) :
    IsWeightedRadialSol m ℓ h lam R 0 := by
  refine ⟨contDiffOn_const, continuousOn_const, ?_, fun r _ ↦ by simp⟩
  have hdz : deriv (0 : ℝ → ℝ) = 0 := by ext x; simp
  rw [hdz]; exact continuousOn_const

private lemma deriv_const_mul_eq (c : ℝ) (f : ℝ → ℝ) :
    deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x := by
  ext x
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasDerivAt.const_mul c).deriv
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun hcf ↦
        hf ((hcf.const_mul c⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [hc]))
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot,
        mul_zero]

/-- Scalar multiplication preserves `ODE.IsWeightedRadialSol`. -/
theorem IsWeightedRadialSol.const_mul (hw : IsWeightedRadialSol m ℓ h lam R w) (c : ℝ) :
    IsWeightedRadialSol m ℓ h lam R (fun r ↦ c * w r) := by
  refine ⟨contDiffOn_const.mul hw.contDiffOn_two, continuousOn_const.mul hw.continuousOn, ?_, ?_⟩
  · rw [deriv_const_mul_eq]
    exact continuousOn_const.mul hw.continuousOn_deriv
  · intro r hr
    rw [deriv_const_mul_eq, deriv_const_mul_eq]
    have hode := hw.ode_eq hr
    linear_combination c * hode

/-- Negation preserves `ODE.IsWeightedRadialSol`. -/
theorem IsWeightedRadialSol.neg (hw : IsWeightedRadialSol m ℓ h lam R w) :
    IsWeightedRadialSol m ℓ h lam R (fun r ↦ -w r) := by
  simpa only [neg_one_mul] using hw.const_mul (-1)

/-- **Divergence-form identity** on `(0, R)` for `ODE.IsWeightedRadialSol`:
`(r^(m - 1) exp(h(r)) w'(r))' = (ℓ(ℓ + m - 2)/r² - λ) r^(m - 1) exp(h(r)) w(r)`. -/
theorem IsWeightedRadialSol.hasDerivAt_divergence (hm : 1 ≤ m)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hw : IsWeightedRadialSol m ℓ h lam R w) {r : ℝ}
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun s ↦ s ^ (m - 1) * Real.exp (h s) * deriv w s)
      (((ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 - lam) *
        r ^ (m - 1) * Real.exp (h r) * w r) r := by
  have hrpos : 0 < r := hr.1
  have hmem : Icc 0 R ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hh_diff : DifferentiableAt ℝ h r :=
    (hh.differentiableOn (by norm_num) r (Ioo_subset_Icc_self hr)).differentiableAt hmem
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (m - 1)) (((m - 1 : ℕ) : ℝ) * r ^ (m - 1 - 1)) r :=
    hasDerivAt_pow (m - 1) r
  have hexp : HasDerivAt (fun s ↦ Real.exp (h s)) (Real.exp (h r) * deriv h r) r :=
    hh_diff.hasDerivAt.exp
  have hd := ((hpow.mul hexp).mul (hw.hasDerivAt_deriv hr))
  refine hd.congr_deriv ?_
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hpow_rel : ((m - 1 : ℕ) : ℝ) * r ^ (m - 1 - 1) = (m - 1 : ℝ) / r * r ^ (m - 1) := by
    rw [hm_cast]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · have hsub : m - 1 = (m - 1 - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
      field_simp [hrpos.ne']
  have hode := hw.ode_eq hr
  dsimp only [Pi.mul_apply]
  rw [hpow_rel]
  linear_combination r ^ (m - 1) * Real.exp (h r) * hode

/-- By the fundamental theorem of calculus on `(0, R]`, the divergence-form identity extends to
`HasDerivWithinAt` on `[a, b] ⊆ (0, R]`, providing a direct bridge to `ODE.IsSturmLiouvilleSolOn`.
-/
theorem IsWeightedRadialSol.isSturmLiouvilleSolOn_Icc (hm : 1 ≤ m)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hw : IsWeightedRadialSol m ℓ h lam R w) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R) :
    IsSturmLiouvilleSolOn (fun r ↦ r ^ (m - 1) * Real.exp (h r))
      (fun r ↦ (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * r ^ (m - 1) * Real.exp (h r))
      w (fun r ↦ r ^ (m - 1) * Real.exp (h r) * deriv w r) (Icc a b) := by
  have hR : 0 < R := ha.trans_le (hab.trans hb)
  have hsub : Icc a b ⊆ Icc 0 R := Icc_subset_Icc ha.le hb
  let p : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r)
  let q : ℝ → ℝ := fun r ↦
    (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * r ^ (m - 1) * Real.exp (h r)
  let u₁ : ℝ → ℝ := fun r ↦ p r * deriv w r
  have hp_pos : ∀ r ∈ Icc a b, 0 < p r := fun r hr ↦
    mul_pos (pow_pos (ha.trans_le hr.1) _) (Real.exp_pos _)
  have hq_cont : ContinuousOn (fun s ↦ -(q s * w s)) (Icc a b) := by
    have hpot : ContinuousOn
        (fun r : ℝ ↦ lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) (Icc a b) :=
      continuousOn_const.sub (continuousOn_const.div (continuous_pow 2).continuousOn
        fun r (hr : r ∈ Icc a b) ↦ pow_ne_zero 2 (ha.trans_le hr.1).ne')
    exact (((hpot.mul ((continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub)))).mul
      (hw.continuousOn.mono hsub)).neg).congr fun r _ ↦ by
        dsimp only [q, Pi.neg_apply, Pi.mul_apply, Function.comp_apply]; ring
  have hu₁_cont : ContinuousOn u₁ (Icc a b) :=
    ((continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))).mul
      (hw.continuousOn_deriv.mono hsub)
  have hprim : ∀ x ∈ Icc a b, u₁ x = u₁ a + ∫ t in a..x, -(q t * w t) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | _
    · simp
    · have hd : ∀ t ∈ Ioo a x, HasDerivAt u₁ (-(q t * w t)) t := fun t ht ↦
        (hw.hasDerivAt_divergence hm hh ⟨ha.trans ht.1, ht.2.trans_le (hx.2.trans hb)⟩).congr_deriv
          (by dsimp only [q]; ring)
      have hi : IntervalIntegrable (fun t ↦ -(q t * w t)) volume a x :=
        (hq_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hu₁_cont.mono (Icc_subset_Icc_right hx.2)) hd hi
      linarith
  rw [isSturmLiouvilleSolOn_iff]
  intro r hr
  refine ⟨hp_pos r hr, ?_, ?_⟩
  · refine ((hw.hasDerivWithinAt_left hR (hsub hr)).mono hsub).congr_deriv ?_
    exact (mul_div_cancel_left₀ _ (hp_pos r hr).ne').symm
  · exact ((hasDerivWithinAt_primitive_Icc hab hq_cont hr).const_add (u₁ a)).congr
      (fun x hx ↦ hprim x hx) (hprim r hr)

/-- **Weighted Wronskian derivative identity** on `(0, R)` for two `ODE.IsWeightedRadialSol`
functions with eigenvalues `lam₁` and `lam₂`:
`(r^(m - 1) exp(h(r)) (w₁'(r) w₂(r) - w₁(r) w₂'(r)))' =`
`(lam₂ - lam₁) r^(m - 1) exp(h(r)) w₁(r) w₂(r)`. -/
theorem hasDerivAt_weightedRadial_wronskian (hm : 1 ≤ m) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    {lam₁ lam₂ : ℝ} (hw₁ : IsWeightedRadialSol m ℓ h lam₁ R w₁)
    (hw₂ : IsWeightedRadialSol m ℓ h lam₂ R w₂) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun s ↦ s ^ (m - 1) * Real.exp (h s) * (deriv w₁ s * w₂ s - w₁ s * deriv w₂ s))
      ((lam₂ - lam₁) * r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r) r := by
  have hd1 := hw₁.hasDerivAt_divergence hm hh hr
  have hd2 := hw₂.hasDerivAt_divergence hm hh hr
  have h1 := hd1.mul (hw₂.hasDerivAt_left hr)
  have h2 := (hw₁.hasDerivAt_left hr).mul hd2
  refine ((h1.sub h2).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)

/-- **Integrated weighted Wronskian identity** on any `[a, b] ⊆ [0, R]` for two
`ODE.IsWeightedRadialSol` functions. -/
theorem weightedRadial_wronskian_integral (hm : 1 ≤ m) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    {lam₁ lam₂ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hw₁ : IsWeightedRadialSol m ℓ h lam₁ R w₁) (hw₂ : IsWeightedRadialSol m ℓ h lam₂ R w₂) :
    b ^ (m - 1) * Real.exp (h b) * (deriv w₁ b * w₂ b - w₁ b * deriv w₂ b) -
      a ^ (m - 1) * Real.exp (h a) * (deriv w₁ a * w₂ a - w₁ a * deriv w₂ a) =
      ∫ r in a..b, (lam₂ - lam₁) * r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := by
  let W : ℝ → ℝ := fun s ↦ s ^ (m - 1) * Real.exp (h s) * (deriv w₁ s * w₂ s - w₁ s * deriv w₂ s)
  have hIsub : Icc a b ⊆ Icc 0 R := Icc_subset_Icc ha hb
  have hW_cont : ContinuousOn W (Icc a b) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ s ^ (m - 1)) (Icc a b) :=
      (continuous_pow (m - 1)).continuousOn
    have h2 : ContinuousOn (fun s ↦ Real.exp (h s)) (Icc a b) :=
      Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hIsub)
    have h3 : ContinuousOn (fun s ↦ deriv w₁ s * w₂ s - w₁ s * deriv w₂ s) (Icc a b) :=
      ((hw₁.continuousOn_deriv.mono hIsub).mul (hw₂.continuousOn.mono hIsub)).sub
        ((hw₁.continuousOn.mono hIsub).mul (hw₂.continuousOn_deriv.mono hIsub))
    exact (h1.mul h2).mul h3
  have hW_deriv : ∀ r ∈ Ioo a b,
      HasDerivAt W ((lam₂ - lam₁) * r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r) r :=
    fun r hr ↦ hasDerivAt_weightedRadial_wronskian hm hh hw₁ hw₂
      ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
  have hint_cont : ContinuousOn
      (fun r ↦ (lam₂ - lam₁) * r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r) (Icc a b) :=
    (((continuousOn_const.mul (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hIsub))).mul
      (hw₁.continuousOn.mono hIsub)).mul (hw₂.continuousOn.mono hIsub)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hW_cont hW_deriv
    (hint_cont.intervalIntegrable_of_Icc hab)).symm

/-- **Energy / integration-by-parts identity** on `[0, b] ⊆ [0, R]` for an `ODE.IsWeightedRadialSol`
with `w(r) = r^ℓ y(r)` (`y` continuous on `[0, b]`) and `deriv w 0 = 0` when `m = 1` and `ℓ = 0`.
-/
theorem IsWeightedRadialSol.energy_sub_boundary_eq (hm : 1 ≤ m) {b : ℝ} (hb_pos : 0 < b)
    (hb : b ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hw : IsWeightedRadialSol m ℓ h lam R w)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 b)) (hwy : ∀ r ∈ Icc 0 b, w r = r ^ ℓ * y r)
    (h0 : m = 1 → ℓ = 0 → deriv w 0 = 0) :
    (∫ r in (0 : ℝ)..b, ((deriv w r) ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) *
        r ^ (m - 1) * Real.exp (h r)) -
      b ^ (m - 1) * Real.exp (h b) * deriv w b * w b =
      lam * ∫ r in (0 : ℝ)..b, (w r) ^ 2 * r ^ (m - 1) * Real.exp (h r) := by
  have hsub : Icc 0 b ⊆ Icc 0 R := Icc_subset_Icc_right hb
  let P : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r) * deriv w r * w r
  let f : ℝ → ℝ := fun r ↦ ((deriv w r) ^ 2 +
    (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) *
    r ^ (m - 1) * Real.exp (h r) - lam * (w r) ^ 2 * r ^ (m - 1) * Real.exp (h r)
  have hP_cont : ContinuousOn P (Icc 0 b) :=
    (((continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))).mul
      (hw.continuousOn_deriv.mono hsub)).mul (hw.continuousOn.mono hsub)
  have hP_deriv : ∀ r ∈ Ioo 0 b, HasDerivAt P (f r) r := fun r hr ↦
    ((hw.hasDerivAt_divergence hm hh ⟨hr.1, hr.2.trans_le hb⟩).mul
      (hw.hasDerivAt_left ⟨hr.1, hr.2.trans_le hb⟩)).congr_deriv (by dsimp only [f]; ring)
  have hf_eq : EqOn f (fun r ↦
      ((deriv w r) ^ 2 - lam * (w r) ^ 2) * r ^ (m - 1) * Real.exp (h r) +
      (if ℓ = 0 then 0 else (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) *
        r ^ (m + 2 * ℓ - 3) * (y r) ^ 2 * Real.exp (h r))) (Ioc 0 b) := by
    intro r hr
    have hwr := hwy r (Ioc_subset_Icc_self hr)
    dsimp only [f]
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp only [↓reduceIte, CharP.cast_eq_zero, zero_mul, zero_div, add_zero]; ring
    · simp only [hℓ, ↓reduceIte]
      have hr0 : r ≠ 0 := hr.1.ne'
      have hpow : (r ^ ℓ) ^ 2 / r ^ 2 * r ^ (m - 1) = r ^ (m + 2 * ℓ - 3) := by
        have h2 : m + 2 * ℓ - 3 + 2 = 2 * ℓ + (m - 1) := by omega
        rw [← pow_mul, mul_comm ℓ 2, div_mul_eq_mul_div, ← pow_add,
          div_eq_iff (pow_ne_zero 2 hr0), ← pow_add, h2]
      rw [hwr]
      calc ((deriv w r) ^ 2 + (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (r ^ ℓ * y r) ^ 2) *
            r ^ (m - 1) * Real.exp (h r) - lam * (r ^ ℓ * y r) ^ 2 * r ^ (m - 1) * Real.exp (h r)
          = ((deriv w r) ^ 2 - lam * (r ^ ℓ * y r) ^ 2) * r ^ (m - 1) * Real.exp (h r) +
            (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) * ((r ^ ℓ) ^ 2 / r ^ 2 * r ^ (m - 1)) *
            (y r) ^ 2 * Real.exp (h r) := by ring
        _ = _ := by rw [hpow]
  have hf_cont_rhs : ContinuousOn (fun r ↦
      ((deriv w r) ^ 2 - lam * (w r) ^ 2) * r ^ (m - 1) * Real.exp (h r) +
      (if ℓ = 0 then 0 else (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) *
        r ^ (m + 2 * ℓ - 3) * (y r) ^ 2 * Real.exp (h r))) (Icc 0 b) := by
    refine ((((((hw.continuousOn_deriv.mono hsub).pow 2).sub
      (continuousOn_const.mul ((hw.continuousOn.mono hsub).pow 2))).mul
      (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub)))).add ?_
    split_ifs
    · exact continuousOn_const
    · exact (((continuousOn_const.mul (continuous_pow (m + 2 * ℓ - 3)).continuousOn).mul
        (hy_cont.pow 2)).mul (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub)))
  have hf_int : IntervalIntegrable f volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le]
    exact (hf_cont_rhs.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr ↦ (hf_eq hr).symm) measurableSet_Ioc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_pos.le hP_cont hP_deriv
    hf_int
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rcases eq_or_ne ℓ 0 with rfl | hℓ
      · rw [h0 rfl rfl, mul_zero, zero_mul]
      · have hw0 : w 0 = 0 := by rw [hwy 0 ⟨le_rfl, hb_pos.le⟩, zero_pow hℓ, zero_mul]
        rw [hw0, mul_zero]
    · rw [zero_pow (by omega), zero_mul, zero_mul, zero_mul]
  have hg_int : IntervalIntegrable
      (fun r ↦ lam * (w r) ^ 2 * r ^ (m - 1) * Real.exp (h r)) volume 0 b :=
    ((((continuousOn_const.mul ((hw.continuousOn.mono hsub).pow 2)).mul
      (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub)))
      ).intervalIntegrable_of_Icc hb_pos.le
  have hsum_int : IntervalIntegrable
      (fun r ↦ ((deriv w r) ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) *
        r ^ (m - 1) * Real.exp (h r)) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le]
    have hadd := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).1 hf_int).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).1 hg_int)
    exact hadd.congr_fun (fun r _ ↦ by dsimp only [Pi.add_apply, f]; ring) measurableSet_Ioc
  have hsub_int := intervalIntegral.integral_sub hsum_int hg_int
  have hmul : ∫ r in (0 : ℝ)..b, lam * (w r) ^ 2 * r ^ (m - 1) * Real.exp (h r) =
      lam * ∫ r in (0 : ℝ)..b, (w r) ^ 2 * r ^ (m - 1) * Real.exp (h r) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring
  rw [hP0, sub_zero, hsub_int, hmul] at hftc
  linarith

/-- **Energy / integration-by-parts identity** on `[0, R]` for an `ODE.IsWeightedRadialSol` with
`w(r) = r^ℓ y(r)` (`y` continuous on `[0, R]`), `deriv w 0 = 0` when `m = 1` and `ℓ = 0`, and Robin
boundary condition `deriv w R + α * w R = 0`. -/
theorem IsWeightedRadialSol.energy_eq (hm : 1 ≤ m) (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {α : ℝ} (hw : IsWeightedRadialSol m ℓ h lam R w)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 R)) (hwy : ∀ r ∈ Icc 0 R, w r = r ^ ℓ * y r)
    (h0 : m = 1 → ℓ = 0 → deriv w 0 = 0) (hrobin : deriv w R + α * w R = 0) :
    (∫ r in (0 : ℝ)..R, ((deriv w r) ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) *
        r ^ (m - 1) * Real.exp (h r)) +
      α * (w R) ^ 2 * R ^ (m - 1) * Real.exp (h R) =
      lam * ∫ r in (0 : ℝ)..R, (w r) ^ 2 * r ^ (m - 1) * Real.exp (h r) := by
  have hftc := hw.energy_sub_boundary_eq hm hR le_rfl hh hy_cont hwy h0
  have hdr : deriv w R = -(α * w R) := by linarith
  have hPR : R ^ (m - 1) * Real.exp (h R) * deriv w R * w R =
      -(α * (w R) ^ 2 * R ^ (m - 1) * Real.exp (h R)) := by rw [hdr]; ring
  linarith

/-- **Weak bilinear energy identity** on `[0, R]` for an `ℓ = 0` radial Robin solution `w` tested
against any `v` with `ContDiffOn ℝ 1 v (Icc 0 R)`. -/
theorem IsWeightedRadialSol.bilinear_energy_eq_of_ell_zero (hm : 1 ≤ m) (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {α : ℝ} (hw : IsWeightedRadialSol m 0 h lam R w)
    (h0 : m = 1 → deriv w 0 = 0) (hrobin : deriv w R + α * w R = 0)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc 0 R)) :
    (∫ r in (0 : ℝ)..R, derivWithin v (Icc 0 R) r * deriv w r *
        r ^ (m - 1) * Real.exp (h r)) +
      α * v R * w R * R ^ (m - 1) * Real.exp (h R) =
      lam * ∫ r in (0 : ℝ)..R, v r * w r * r ^ (m - 1) * Real.exp (h r) := by
  have hdv_cont : ContinuousOn (derivWithin v (Icc 0 R)) (Icc 0 R) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)).1 hv |>.2
  let P : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r) * deriv w r * v r
  let f : ℝ → ℝ := fun r ↦ (derivWithin v (Icc 0 R) r * deriv w r - lam * v r * w r) *
    r ^ (m - 1) * Real.exp (h r)
  have hP_cont : ContinuousOn P (Icc 0 R) :=
    (((continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn)).mul
      hw.continuousOn_deriv).mul hv.continuousOn
  have hP_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt P (f r) r := by
    intro r hr
    have hv_der : HasDerivAt v (derivWithin v (Icc 0 R) r) r :=
      ((hv.differentiableOn (by norm_num) r (Ioo_subset_Icc_self hr)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    have hd := (hw.hasDerivAt_divergence hm hh hr).mul hv_der
    refine hd.congr_deriv ?_
    dsimp only [f]
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, zero_sub]
    ring
  have hf_A : ContinuousOn
      (fun r ↦ derivWithin v (Icc 0 R) r * deriv w r * r ^ (m - 1) * Real.exp (h r))
      (Icc 0 R) :=
    (((hdv_cont.mul hw.continuousOn_deriv).mul (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn))
  have hf_B : ContinuousOn
      (fun r ↦ lam * (v r * w r * r ^ (m - 1) * Real.exp (h r))) (Icc 0 R) :=
    continuousOn_const.mul ((((hv.continuousOn.mul hw.continuousOn).mul
      (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn)))
  have hiA := hf_A.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hiB := hf_B.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hf_cont : ContinuousOn f (Icc 0 R) :=
    (hf_A.sub hf_B).congr fun r _ ↦ by dsimp only [f, Pi.sub_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hP_cont hP_deriv
    (hf_cont.intervalIntegrable_of_Icc hR.le)
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [h0 rfl, mul_zero, zero_mul]
    · rw [zero_pow (by omega), zero_mul, zero_mul, zero_mul]
  have hPR : P R = -(α * v R * w R * R ^ (m - 1) * Real.exp (h R)) := by
    dsimp only [P]
    have hdr : deriv w R = -(α * w R) := by linarith
    rw [hdr]; ring
  have hsplit : ∫ r in (0 : ℝ)..R, f r =
      (∫ r in (0 : ℝ)..R, derivWithin v (Icc 0 R) r * deriv w r * r ^ (m - 1) * Real.exp (h r)) -
        lam * ∫ r in (0 : ℝ)..R, v r * w r * r ^ (m - 1) * Real.exp (h r) := by
    have h1 : ∫ r in (0 : ℝ)..R, f r =
        (∫ r in (0 : ℝ)..R, derivWithin v (Icc 0 R) r * deriv w r * r ^ (m - 1) * Real.exp (h r)) -
          ∫ r in (0 : ℝ)..R, lam * (v r * w r * r ^ (m - 1) * Real.exp (h r)) := by
      rw [← intervalIntegral.integral_sub hiA hiB]
      exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [f]; ring
    rw [h1, intervalIntegral.integral_const_mul]
  linarith

end SolutionPredicate

/-! ### Singular 1D Picone Variational Inequalities -/

section PiconeVariational

variable {m ℓ : ℕ} {h : ℝ → ℝ} {lam R : ℝ}

private lemma exists_continuousOn_div_of_contDiffOn_one {v : ℝ → ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ 1 v (Icc 0 R)) (hv0 : v 0 = 0) :
    ∃ V : ℝ → ℝ, ContinuousOn V (Icc 0 R) ∧ ∀ r ∈ Icc 0 R, v r = r * V r := by
  let V : ℝ → ℝ := fun r ↦ if r = 0 then derivWithin v (Icc 0 R) 0 else v r / r
  refine ⟨V, ?_, fun r _ ↦ ?_⟩
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [ContinuousWithinAt]
      have hIcc : Icc (0 : ℝ) R = insert 0 (Ioc 0 R) := by
        ext x; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h, h2⟩),
          fun h ↦ h.elim (fun he ↦ ⟨he.ge, he ▸ hR.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
      rw [hIcc, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_left.2 fun _ hs ↦ mem_of_mem_nhds hs, ?_⟩
      have hd0 : HasDerivWithinAt v (derivWithin v (Icc 0 R) 0) (Ioc 0 R) 0 :=
        ((hv.differentiableOn (by norm_num) 0 ⟨le_rfl, hR.le⟩).hasDerivWithinAt).mono
          Ioc_subset_Icc_self
      have hsl := (hasDerivWithinAt_iff_tendsto_slope'
        (fun (h0 : (0 : ℝ) ∈ Ioc 0 R) ↦ lt_irrefl (0 : ℝ) h0.1)).1 hd0
      have hV0 : V 0 = derivWithin v (Icc 0 R) 0 := by simp [V]
      rw [hV0]
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [V, hs.1.ne', slope_def_field, hv0]
    · have hcont_ioc : ContinuousOn (fun s ↦ v s / s) (Ioc 0 R) :=
        (hv.continuousOn.mono Ioc_subset_Icc_self).div continuousOn_id fun s hs ↦ hs.1.ne'
      have hmem : Ioc 0 R ∈ 𝓝[Icc 0 R] r :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hr0, fun _ hx ↦ ⟨hx.1, hx.2.2⟩⟩
      refine ((hcont_ioc r ⟨hr0, hr.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
        (by simp [V, hr0.ne'])
      filter_upwards [hmem] with s hs
      simp [V, hs.1.ne']
  · dsimp only [V]
    split_ifs with hr0
    · rw [hr0, hv0, zero_mul]
    · exact (mul_div_cancel₀ _ hr0).symm

/-- **Unconditional interval integrability of the weighted radial Rayleigh integrand** on `[0, R]`
for every `v` with `ContDiffOn ℝ 1 v (Icc 0 R)` and `1 ≤ ℓ → v 0 = 0`. -/
theorem intervalIntegrable_weightedRadialRayleigh (m ℓ : ℕ) {h v : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hv : ContDiffOn ℝ 1 v (Icc 0 R))
    (hv0 : 1 ≤ ℓ → v 0 = 0) :
    IntervalIntegrable (fun r ↦
      (derivWithin v (Icc 0 R) r ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
        r ^ (m - 1) * Real.exp (h r)) volume 0 R := by
  have hdv_cont : ContinuousOn (derivWithin v (Icc 0 R)) (Icc 0 R) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)).1 hv |>.2
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · have hc : ContinuousOn (fun r ↦
        (derivWithin v (Icc 0 R) r ^ 2 +
          ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
          r ^ (m - 1) * Real.exp (h r)) (Icc 0 R) := by
      simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
      exact (((hdv_cont.pow 2).mul (continuous_pow (m - 1)).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn))
    exact hc.intervalIntegrable_of_Icc hR.le
  · obtain ⟨V, hV_cont, hvV⟩ := exists_continuousOn_div_of_contDiffOn_one hR hv
      (hv0 (Nat.pos_of_ne_zero hℓ))
    let G : ℝ → ℝ := fun r ↦
      (derivWithin v (Icc 0 R) r ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) * V r ^ 2) * r ^ (m - 1) * Real.exp (h r)
    have hG_cont : ContinuousOn G (Icc 0 R) :=
      ((((hdv_cont.pow 2).add (continuousOn_const.mul (hV_cont.pow 2))).mul
        (continuous_pow (m - 1)).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    refine (hG_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr ↦ ?_)
      measurableSet_Ioc
    dsimp only [G]
    rw [hvV r (Ioc_subset_Icc_self hr)]
    have hr0 : r ≠ 0 := hr.1.ne'
    field_simp [hr0]

private lemma hasDerivAt_picone_radial (hm : 1 ≤ m) {g v : ℝ → ℝ} {r : ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hg : IsWeightedRadialSol m ℓ h lam R g)
    (hv : ContDiffOn ℝ 1 v (Icc 0 R)) (hr : r ∈ Ioo 0 R) (hgr : g r ≠ 0) :
    HasDerivAt (fun s ↦ s ^ (m - 1) * Real.exp (h s) * v s ^ 2 * (deriv g s / g s))
      (((derivWithin v (Icc 0 R) r ^ 2 +
          (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2 - lam * v r ^ 2) -
        (derivWithin v (Icc 0 R) r - v r * (deriv g r / g r)) ^ 2) *
        r ^ (m - 1) * Real.exp (h r)) r := by
  have hv_der : HasDerivAt v (derivWithin v (Icc 0 R) r) r :=
    ((hv.differentiableOn (by norm_num) r (Ioo_subset_Icc_self hr)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
  have hv_sq : HasDerivAt (fun s ↦ v s ^ 2) (2 * v r * derivWithin v (Icc 0 R) r) r :=
    ((hv_der.mul hv_der).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ sq (v s))).congr_deriv (by ring)
  have hg_div := hg.hasDerivAt_divergence hm hh hr
  have hg_der := hg.hasDerivAt_left hr
  have hnum := hv_sq.mul hg_div
  have hquot := hnum.div hg_der hgr
  have hev : (fun s ↦ s ^ (m - 1) * Real.exp (h s) * v s ^ 2 * (deriv g s / g s)) =ᶠ[𝓝 r]
      (((fun s ↦ v s ^ 2) * fun s ↦ s ^ (m - 1) * Real.exp (h s) * deriv g s) / g) :=
    Eventually.of_forall fun s ↦ by dsimp only [Pi.div_apply, Pi.mul_apply]; ring
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  field_simp [hgr]
  ring

private lemma picone_sub_le_integral_Icc (hm : 1 ≤ m) {g v : ℝ → ℝ} {c d : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hg : IsWeightedRadialSol m ℓ h lam R g) (hv : ContDiffOn ℝ 1 v (Icc 0 R))
    (hc0 : 0 ≤ c) (hcd : c ≤ d) (hdR : d ≤ R)
    (hpos_r : ℓ ≠ 0 → 0 < c) (hg_ne : ∀ r ∈ Icc c d, g r ≠ 0) :
    d ^ (m - 1) * Real.exp (h d) * v d ^ 2 * (deriv g d / g d) -
      c ^ (m - 1) * Real.exp (h c) * v c ^ 2 * (deriv g c / g c) ≤
      ∫ r in c..d,
        ((derivWithin v (Icc 0 R) r ^ 2 +
            (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
          r ^ (m - 1) * Real.exp (h r) -
          lam * (v r ^ 2 * r ^ (m - 1) * Real.exp (h r))) := by
  have hsub : Icc c d ⊆ Icc 0 R := Icc_subset_Icc hc0 hdR
  have hdv_cont : ContinuousOn (derivWithin v (Icc 0 R)) (Icc 0 R) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)).1 hv |>.2
  let Q : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r) * v r ^ 2 * (deriv g r / g r)
  let F : ℝ → ℝ := fun r ↦
    (derivWithin v (Icc 0 R) r ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
      r ^ (m - 1) * Real.exp (h r) -
      lam * (v r ^ 2 * r ^ (m - 1) * Real.exp (h r))
  let S : ℝ → ℝ := fun r ↦
    (derivWithin v (Icc 0 R) r - v r * (deriv g r / g r)) ^ 2 * r ^ (m - 1) * Real.exp (h r)
  have hQ_cont : ContinuousOn Q (Icc c d) :=
    ((((continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))).mul
      ((hv.continuousOn.mono hsub).pow 2)).mul
      ((hg.continuousOn_deriv.mono hsub).div (hg.continuousOn.mono hsub) hg_ne))
  have hF_cont : ContinuousOn F (Icc c d) := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · have hc1 : ContinuousOn (fun r ↦
          derivWithin v (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (h r) -
            lam * (v r ^ 2 * r ^ (m - 1) * Real.exp (h r))) (Icc c d) :=
        ((((hdv_cont.mono hsub).pow 2).mul (continuous_pow (m - 1)).continuousOn).mul
          (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))).sub
          (continuousOn_const.mul ((((hv.continuousOn.mono hsub).pow 2).mul
            (continuous_pow (m - 1)).continuousOn).mul
            (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))))
      exact hc1.congr fun r _ ↦ by
        dsimp only [F]; simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
    · have hc_pos : 0 < c := hpos_r hℓ
      have hpot : ContinuousOn
          (fun r : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) (Icc c d) :=
        continuousOn_const.div (continuous_pow 2).continuousOn
          fun r (hr : r ∈ Icc c d) ↦ pow_ne_zero 2 (hc_pos.trans_le hr.1).ne'
      exact (((((hdv_cont.mono hsub).pow 2).add (hpot.mul ((hv.continuousOn.mono hsub).pow 2))).mul
        (continuous_pow (m - 1)).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))).sub
        (continuousOn_const.mul ((((hv.continuousOn.mono hsub).pow 2).mul
          (continuous_pow (m - 1)).continuousOn).mul
          (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))))
  have hS_cont : ContinuousOn S (Icc c d) :=
    (((((hdv_cont.mono hsub).sub ((hv.continuousOn.mono hsub).mul
      ((hg.continuousOn_deriv.mono hsub).div (hg.continuousOn.mono hsub) hg_ne))).pow 2).mul
      (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub)))
  have hQ_der : ∀ r ∈ Ioo c d, HasDerivAt Q (F r - S r) r := fun r hr ↦
    (hasDerivAt_picone_radial hm hh hg hv ⟨hc0.trans_lt hr.1, hr.2.trans_le hdR⟩
      (hg_ne r (Ioo_subset_Icc_self hr))).congr_deriv (by dsimp only [F, S]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hQ_cont hQ_der
    ((hF_cont.sub hS_cont).intervalIntegrable_of_Icc hcd)
  have hle : ∫ r in c..d, (F r - S r) ≤ ∫ r in c..d, F r :=
    intervalIntegral.integral_mono_on hcd ((hF_cont.sub hS_cont).intervalIntegrable_of_Icc hcd)
      (hF_cont.intervalIntegrable_of_Icc hcd) fun r hr ↦ by
        have hS_nn : 0 ≤ S r := mul_nonneg (mul_nonneg (sq_nonneg _)
          (pow_nonneg (hc0.trans hr.1) _)) (Real.exp_pos _).le
        linarith
  linarith

/-- **Singular 1D Picone variational inequality for positive radial Robin solutions.** Let `g` be a
positive solution of the weighted radial Sturm–Liouville equation on `(0, R]` with regular
factorization `g(r) = r^ℓ y(r)` (`y ∈ C¹([0, R])`, `0 < y 0`), `deriv g 0 = 0` when `m = 1` and
`ℓ = 0`, and Robin boundary condition `deriv g R + α * g R = 0`. Then every `v ∈ C¹([0, R])` with
`1 ≤ ℓ → v 0 = 0` satisfies the Rayleigh inequality for `lam`. -/
theorem IsWeightedRadialSol.rayleigh_le_of_pos (hm : 1 ≤ m) (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {α : ℝ} {g y v : ℝ → ℝ}
    (hg : IsWeightedRadialSol m ℓ h lam R g) (hg_pos : ∀ r ∈ Ioc 0 R, 0 < g r)
    (hy : ContDiffOn ℝ 1 y (Icc 0 R)) (hy0 : 0 < y 0)
    (hgy : ∀ r ∈ Icc 0 R, g r = r ^ ℓ * y r)
    (h0 : m = 1 → ℓ = 0 → deriv g 0 = 0) (hrobin : deriv g R + α * g R = 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 R)) (hv0 : 1 ≤ ℓ → v 0 = 0) :
    lam * ∫ r in (0 : ℝ)..R, v r ^ 2 * r ^ (m - 1) * Real.exp (h r) ≤
      (∫ r in (0 : ℝ)..R,
        (derivWithin v (Icc 0 R) r ^ 2 +
          (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
          r ^ (m - 1) * Real.exp (h r)) +
        α * v R ^ 2 * R ^ (m - 1) * Real.exp (h R) := by
  let Q : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r) * v r ^ 2 * (deriv g r / g r)
  let F : ℝ → ℝ := fun r ↦
    (derivWithin v (Icc 0 R) r ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
      r ^ (m - 1) * Real.exp (h r) -
      lam * (v r ^ 2 * r ^ (m - 1) * Real.exp (h r))
  have hi_ray := intervalIntegrable_weightedRadialRayleigh m ℓ hR hh hv hv0
  have hi_l2 : IntervalIntegrable
      (fun r ↦ lam * (v r ^ 2 * r ^ (m - 1) * Real.exp (h r))) volume 0 R :=
    (continuousOn_const.mul ((((hv.continuousOn.pow 2).mul
      (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn)))).intervalIntegrable_of_Icc hR.le
  have hi_F : IntervalIntegrable F volume 0 R := hi_ray.sub hi_l2
  have hstep : ∀ ε ∈ Ioo 0 R, Q R - Q ε ≤ ∫ r in ε..R, F r := fun ε hε ↦
    picone_sub_le_integral_Icc hm hR hh hg hv hε.1.le hε.2.le le_rfl (fun _ ↦ hε.1)
      fun r hr ↦ (hg_pos r ⟨hε.1.trans_le hr.1, hr.2⟩).ne'
  have hQ_zero : Tendsto Q (𝓝[Ioo 0 R] 0) (𝓝 0) := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · have hg0 : g 0 ≠ 0 := by rw [hgy 0 ⟨le_rfl, hR.le⟩, pow_zero, one_mul]; exact hy0.ne'
      have hQ0 : Q 0 = 0 := by
        dsimp only [Q]
        rcases eq_or_lt_of_le hm with rfl | hm2
        · rw [h0 rfl rfl, zero_div, mul_zero]
        · rw [zero_pow (by omega), zero_mul, zero_mul, zero_mul]
      have hQ_at : ContinuousWithinAt Q (Icc 0 R) 0 :=
        (((((continuous_pow (m - 1)).continuousWithinAt.mul
          (Real.continuous_exp.continuousAt.comp_continuousWithinAt (hh.continuousOn 0
            ⟨le_rfl, hR.le⟩))).mul ((hv.continuousOn 0 ⟨le_rfl, hR.le⟩).pow 2)).mul
          ((hg.continuousOn_deriv 0 ⟨le_rfl, hR.le⟩).div
            (hg.continuousOn 0 ⟨le_rfl, hR.le⟩) hg0)))
      simpa only [hQ0] using (hQ_at.mono Ioo_subset_Icc_self).tendsto
    · obtain ⟨V, hV_cont, hvV⟩ := exists_continuousOn_div_of_contDiffOn_one hR hv
        (hv0 (Nat.pos_of_ne_zero hℓ))
      have hdy_cont : ContinuousOn (derivWithin y (Icc 0 R)) (Icc 0 R) :=
        (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)).1 hy |>.2
      let A : ℝ → ℝ := fun r ↦
        r ^ m * Real.exp (h r) * V r ^ 2 * ((ℓ : ℝ) * y r + r * derivWithin y (Icc 0 R) r) / y r
      have hA0 : A 0 = 0 := by simp [A, zero_pow (by omega : m ≠ 0)]
      have hA_at : ContinuousWithinAt A (Icc 0 R) 0 :=
        ((((((continuous_pow m).continuousWithinAt.mul
          (Real.continuous_exp.continuousAt.comp_continuousWithinAt (hh.continuousOn 0
            ⟨le_rfl, hR.le⟩))).mul ((hV_cont 0 ⟨le_rfl, hR.le⟩).pow 2)).mul
          ((continuousWithinAt_const.mul (hy.continuousOn 0 ⟨le_rfl, hR.le⟩)).add
            (continuousWithinAt_id.mul (hdy_cont 0 ⟨le_rfl, hR.le⟩)))).div
          (hy.continuousOn 0 ⟨le_rfl, hR.le⟩) hy0.ne'))
      have hA_lim : Tendsto A (𝓝[Ioo 0 R] 0) (𝓝 0) := by
        simpa only [hA0] using (hA_at.mono Ioo_subset_Icc_self).tendsto
      refine hA_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : r ≠ 0 := hr.1.ne'
      have hy_pos : 0 < y r := by
        have hgr := hg_pos r (Ioo_subset_Ioc_self hr)
        rw [hgy r (Ioo_subset_Icc_self hr)] at hgr
        exact pos_of_mul_pos_right hgr (pow_pos hr.1 ℓ).le
      have hy_der : HasDerivAt y (derivWithin y (Icc 0 R) r) r :=
        ((hy.differentiableOn (by norm_num) r
          (Ioo_subset_Icc_self hr)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      have hdg : deriv g r = (ℓ : ℝ) * r ^ (ℓ - 1) * y r + r ^ ℓ * derivWithin y (Icc 0 R) r := by
        have hev : g =ᶠ[𝓝 r] fun s ↦ s ^ ℓ * y s :=
          eventually_of_mem (Icc_mem_nhds hr.1 hr.2) hgy
        exact (((hasDerivAt_pow ℓ r).mul hy_der).congr_of_eventuallyEq hev).deriv
      dsimp only [A, Q]
      rw [hvV r (Ioo_subset_Icc_self hr), hgy r (Ioo_subset_Icc_self hr), hdg]
      have hpow_m : r ^ m = r ^ (m - 1) * r := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hpow_l : r ^ ℓ = r ^ (ℓ - 1) * r := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
      have hr_pow_ne : r ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hr0
      rw [hpow_m, hpow_l]
      field_simp [hr0, hy_pos.ne', hr_pow_ne]
  have hint_lim : Tendsto (fun ε ↦ ∫ r in ε..R, F r) (𝓝[Ioo 0 R] 0)
      (𝓝 (∫ r in (0 : ℝ)..R, F r)) := by
    have hi_Icc : IntegrableOn F (Icc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).1 hi_F
    have hprim_cont : ContinuousOn (fun ε ↦ ∫ r in (0 : ℝ)..ε, F r) (Icc 0 R) := by
      have hi := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rwa [uIcc_of_le hR.le])
      rwa [uIcc_of_le hR.le] at hi
    have h0_lim : Tendsto (fun ε ↦ (∫ r in (0 : ℝ)..R, F r) - ∫ r in (0 : ℝ)..ε, F r)
        (𝓝[Ioo 0 R] 0) (𝓝 ((∫ r in (0 : ℝ)..R, F r) - 0)) :=
      tendsto_const_nhds.sub
        (by simpa using ((hprim_cont 0 ⟨le_rfl, hR.le⟩).mono Ioo_subset_Icc_self).tendsto)
    rw [sub_zero] at h0_lim
    refine h0_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hi1 : IntervalIntegrable F volume 0 ε :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hε.1.le).2
        (hi_Icc.mono_set (Icc_subset_Icc_right hε.2.le))
    have hi2 : IntervalIntegrable F volume ε R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hε.2.le).2
        (hi_Icc.mono_set (Icc_subset_Icc_left hε.1.le))
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hneBot : (𝓝[Ioo 0 R] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo hR.ne]; exact left_mem_Icc.2 hR.le
  have hQR_le : Q R ≤ ∫ r in (0 : ℝ)..R, F r := by
    have h1 : Tendsto (fun ε ↦ Q R - Q ε) (𝓝[Ioo 0 R] 0) (𝓝 (Q R - 0)) :=
      tendsto_const_nhds.sub hQ_zero
    rw [sub_zero] at h1
    exact le_of_tendsto_of_tendsto h1 hint_lim (eventually_nhdsWithin_of_forall hstep)
  have hQR_eq : Q R = -(α * v R ^ 2 * R ^ (m - 1) * Real.exp (h R)) := by
    dsimp only [Q]
    have hgR : g R ≠ 0 := (hg_pos R ⟨hR, le_rfl⟩).ne'
    have hdr : deriv g R = -(α * g R) := by linarith
    rw [hdr]; field_simp [hgR]
  have hsplit : ∫ r in (0 : ℝ)..R, F r =
      (∫ r in (0 : ℝ)..R,
        (derivWithin v (Icc 0 R) r ^ 2 +
          (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
          r ^ (m - 1) * Real.exp (h r)) -
      lam * ∫ r in (0 : ℝ)..R, v r ^ 2 * r ^ (m - 1) * Real.exp (h r) := by
    rw [intervalIntegral.integral_sub hi_ray hi_l2, intervalIntegral.integral_const_mul]
  linarith

private lemma tendsto_picone_interior_node {f u : ℝ → ℝ} {a : ℝ}
    (hm : 1 ≤ m) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hf : IsWeightedRadialSol m 0 h lam R f) (hf_nontriv : ∃ r ∈ Icc (a / 2) R, f r ≠ 0)
    (ha : a ∈ Ioo 0 R) (hfa : f a = 0)
    (hf_ioo : ∀ r ∈ Ioo 0 R \ {a}, f r ≠ 0)
    (hu : ContDiffOn ℝ 1 u (Icc 0 R)) (hua : u a = 0) :
    Tendsto (fun r ↦ r ^ (m - 1) * Real.exp (h r) * u r ^ 2 * (deriv f r / f r))
      (𝓝[Ioo 0 R \ {a}] a) (𝓝 0) := by
  have ha2_pos : 0 < a / 2 := half_pos ha.1
  have ha2_le : a / 2 ≤ R := (half_lt_self ha.1).le.trans ha.2.le
  have hsl_f := hf.isSturmLiouvilleSolOn_Icc hm hh ha2_pos ha2_le le_rfl
  have hp_cont : ContinuousOn (fun r : ℝ ↦ r ^ (m - 1) * Real.exp (h r)) (Icc (a / 2) R) :=
    (continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn
        (hh.continuousOn.mono (Icc_subset_Icc ha2_pos.le le_rfl)))
  have hq_cont : ContinuousOn (fun r : ℝ ↦
      (lam - ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + (m : ℝ) - 2) / r ^ 2) *
        r ^ (m - 1) * Real.exp (h r)) (Icc (a / 2) R) := by
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, sub_zero]
    exact (continuousOn_const.mul hp_cont).congr fun r _ ↦ by dsimp only [Pi.mul_apply]; ring
  have hdfa_ne : deriv f a ≠ 0 := by
    have hq_ne := quasiDeriv_ne_zero_of_eq_zero hp_cont hq_cont hsl_f hf_nontriv
      ⟨(half_lt_self ha.1).le, ha.2.le⟩ hfa
    exact fun h0 ↦ hq_ne (by simp [h0])
  have hu_der : HasDerivAt u (derivWithin u (Icc 0 R) a) a :=
    ((hu.differentiableOn (by norm_num) a (Ioo_subset_Icc_self ha)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ha.1 ha.2)
  have hf_der : HasDerivAt f (deriv f a) a := hf.hasDerivAt_left ha
  have hsl_u := ((hasDerivWithinAt_iff_tendsto_slope).1 hu_der.hasDerivWithinAt).mono_left
    (nhdsWithin_mono a (sdiff_subset_sdiff_left (subset_univ (Ioo 0 R))))
  have hsl_f' := ((hasDerivWithinAt_iff_tendsto_slope).1 hf_der.hasDerivWithinAt).mono_left
    (nhdsWithin_mono a (sdiff_subset_sdiff_left (subset_univ (Ioo 0 R))))
  have hu_lim : Tendsto u (𝓝[Ioo 0 R \ {a}] a) (𝓝 0) := by
    rw [← hua]; exact (hu_der.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hwt_lim : Tendsto (fun r ↦ r ^ (m - 1) * Real.exp (h r) * deriv f r)
      (𝓝[Ioo 0 R \ {a}] a) (𝓝 (a ^ (m - 1) * Real.exp (h a) * deriv f a)) := by
    have hc : ContinuousOn (fun r ↦ r ^ (m - 1) * Real.exp (h r) * deriv f r) (Icc 0 R) :=
      ((continuous_pow (m - 1)).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn)).mul hf.continuousOn_deriv
    exact (hc.continuousAt (Icc_mem_nhds ha.1 ha.2)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (((hwt_lim.mul hu_lim).mul hsl_u).mul (hsl_f'.inv₀ hdfa_ne))
  simp only [mul_zero, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hra : r - a ≠ 0 := sub_ne_zero.2 hr.2
  have hfr : f r ≠ 0 := hf_ioo r hr
  simp only [slope_def_field, hua, hfa, sub_zero]
  field_simp [hra, hfr]

/-- **Nodal-domain 1D Picone variational inequality** for a one-node `ℓ = 0` radial Robin solution
`f` (`f > 0` on `[0, a)`, `f a = 0`, `f < 0` on `(a, R]`) tested against any `u ∈ C¹([0, R])`
vanishing at the node `u a = 0`. -/
theorem IsWeightedRadialSol.rayleigh_le_of_one_node (hm : 1 ≤ m) (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {α τ₂ a : ℝ} {f u : ℝ → ℝ}
    (hf : IsWeightedRadialSol m 0 h τ₂ R f)
    (ha : a ∈ Ioo 0 R) (hf_pos : ∀ r ∈ Ico 0 a, 0 < f r) (hfa : f a = 0)
    (hf_neg : ∀ r ∈ Ioc a R, f r < 0)
    (h0 : m = 1 → deriv f 0 = 0) (hrobin : deriv f R + α * f R = 0)
    (hu : ContDiffOn ℝ 1 u (Icc 0 R)) (hua : u a = 0) :
    τ₂ * ∫ r in (0 : ℝ)..R, u r ^ 2 * r ^ (m - 1) * Real.exp (h r) ≤
      (∫ r in (0 : ℝ)..R, derivWithin u (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (h r)) +
        α * u R ^ 2 * R ^ (m - 1) * Real.exp (h R) := by
  let Q : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r) * u r ^ 2 * (deriv f r / f r)
  let F₀ : ℝ → ℝ := fun r ↦
    (derivWithin u (Icc 0 R) r ^ 2 - τ₂ * u r ^ 2) * r ^ (m - 1) * Real.exp (h r)
  have hdu_cont : ContinuousOn (derivWithin u (Icc 0 R)) (Icc 0 R) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)).1 hu |>.2
  have hF₀_cont : ContinuousOn F₀ (Icc 0 R) :=
    ((((hdu_cont.pow 2).sub (continuousOn_const.mul (hu.continuousOn.pow 2))).mul
      (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn))
  have hf_ne : ∀ r ∈ Ioo 0 R \ {a}, f r ≠ 0 := by
    intro r ⟨hr, hra⟩
    rcases lt_or_gt_of_ne (mem_singleton_iff.not.1 hra) with hlt | hgt
    · exact (hf_pos r ⟨hr.1.le, hlt⟩).ne'
    · exact (hf_neg r ⟨hgt, hr.2.le⟩).ne
  have hQ_lim_a := tendsto_picone_interior_node hm hh hf
    ⟨R, ⟨(half_lt_self ha.1).le.trans ha.2.le, le_rfl⟩, (hf_neg R ⟨ha.2, le_rfl⟩).ne⟩
    ha hfa hf_ne hu hua
  have hQ0 : Q 0 = 0 := by
    dsimp only [Q]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [h0 rfl, zero_div, mul_zero]
    · rw [zero_pow (by omega), zero_mul, zero_mul, zero_mul]
  have hleft_step : ∀ b ∈ Ioo 0 a, Q b ≤ ∫ r in (0 : ℝ)..b, F₀ r := by
    intro b hb
    have h1 := picone_sub_le_integral_Icc hm hR hh hf hu le_rfl hb.1.le (hb.2.le.trans ha.2.le)
      (fun hℓ ↦ (hℓ rfl).elim) fun r hr ↦ (hf_pos r ⟨hr.1, hr.2.trans_lt hb.2⟩).ne'
    have hcongr : ∫ r in (0 : ℝ)..b,
        ((derivWithin u (Icc 0 R) r ^ 2 +
            ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + (m : ℝ) - 2) / r ^ 2 * u r ^ 2) *
          r ^ (m - 1) * Real.exp (h r) -
          τ₂ * (u r ^ 2 * r ^ (m - 1) * Real.exp (h r))) = ∫ r in (0 : ℝ)..b, F₀ r :=
      intervalIntegral.integral_congr fun r _ ↦ by
        dsimp only [F₀]; simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]; ring
    change Q b - Q 0 ≤ _ at h1
    linarith
  have hprim : ContinuousOn (fun b ↦ ∫ r in (0 : ℝ)..b, F₀ r) (Icc 0 R) := by
    have hi := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le hR.le]; exact hF₀_cont.integrableOn_Icc)
    rwa [uIcc_of_le hR.le] at hi
  have hleft_int : 0 ≤ ∫ r in (0 : ℝ)..a, F₀ r := by
    have hsub_l : Ioo 0 a ⊆ Ioo 0 R \ {a} := fun r hr ↦ ⟨⟨hr.1, hr.2.trans ha.2⟩, hr.2.ne⟩
    have hQl : Tendsto Q (𝓝[Ioo 0 a] a) (𝓝 0) := hQ_lim_a.mono_left (nhdsWithin_mono a hsub_l)
    have hIl : Tendsto (fun b ↦ ∫ r in (0 : ℝ)..b, F₀ r) (𝓝[Ioo 0 a] a)
        (𝓝 (∫ r in (0 : ℝ)..a, F₀ r)) :=
      ((hprim a (Ioo_subset_Icc_self ha)).mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_right ha.2.le))).tendsto
    have hneBot : (𝓝[Ioo 0 a] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo ha.1.ne]; exact right_mem_Icc.2 ha.1.le
    exact le_of_tendsto_of_tendsto hQl hIl (eventually_nhdsWithin_of_forall hleft_step)
  have hright_step : ∀ b ∈ Ioo a R, Q R - Q b ≤ ∫ r in b..R, F₀ r := by
    intro b hb
    have h1 := picone_sub_le_integral_Icc hm hR hh hf hu (ha.1.le.trans hb.1.le) hb.2.le le_rfl
      (fun hℓ ↦ (hℓ rfl).elim) fun r hr ↦ (hf_neg r ⟨hb.1.trans_le hr.1, hr.2⟩).ne
    have hcongr : ∫ r in b..R,
        ((derivWithin u (Icc 0 R) r ^ 2 +
            ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + (m : ℝ) - 2) / r ^ 2 * u r ^ 2) *
          r ^ (m - 1) * Real.exp (h r) -
          τ₂ * (u r ^ 2 * r ^ (m - 1) * Real.exp (h r))) = ∫ r in b..R, F₀ r :=
      intervalIntegral.integral_congr fun r _ ↦ by
        dsimp only [F₀]; simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]; ring
    change Q R - Q b ≤ _ at h1
    linarith
  have hright_int : Q R ≤ ∫ r in a..R, F₀ r := by
    have hsub_r : Ioo a R ⊆ Ioo 0 R \ {a} := fun r hr ↦ ⟨⟨ha.1.trans hr.1, hr.2⟩, hr.1.ne'⟩
    have hQr : Tendsto (fun b ↦ Q R - Q b) (𝓝[Ioo a R] a) (𝓝 (Q R - 0)) :=
      tendsto_const_nhds.sub (hQ_lim_a.mono_left (nhdsWithin_mono a hsub_r))
    rw [sub_zero] at hQr
    have hIr_sub : Tendsto (fun b ↦ (∫ r in (0 : ℝ)..R, F₀ r) - ∫ r in (0 : ℝ)..b, F₀ r)
        (𝓝[Ioo a R] a) (𝓝 ((∫ r in (0 : ℝ)..R, F₀ r) - ∫ r in (0 : ℝ)..a, F₀ r)) :=
      tendsto_const_nhds.sub (((hprim a (Ioo_subset_Icc_self ha)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha.1.le))).tendsto)
    have hadj_a : (∫ r in (0 : ℝ)..R, F₀ r) - ∫ r in (0 : ℝ)..a, F₀ r = ∫ r in a..R, F₀ r := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hF₀_cont.mono (Icc_subset_Icc_right ha.2.le)).intervalIntegrable_of_Icc
          (μ := volume) ha.1.le)
        ((hF₀_cont.mono (Icc_subset_Icc_left ha.1.le)).intervalIntegrable_of_Icc
          (μ := volume) ha.2.le)
      linarith
    rw [hadj_a] at hIr_sub
    have hIr : Tendsto (fun b ↦ ∫ r in b..R, F₀ r) (𝓝[Ioo a R] a) (𝓝 (∫ r in a..R, F₀ r)) := by
      refine hIr_sub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb0 : 0 ≤ b := ha.1.le.trans hb.1.le
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hF₀_cont.mono (Icc_subset_Icc_right hb.2.le)).intervalIntegrable_of_Icc
          (μ := volume) hb0)
        ((hF₀_cont.mono (Icc_subset_Icc_left hb0)).intervalIntegrable_of_Icc
          (μ := volume) hb.2.le)
      linarith
    have hneBot : (𝓝[Ioo a R] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo ha.2.ne]; exact left_mem_Icc.2 ha.2.le
    exact le_of_tendsto_of_tendsto hQr hIr (eventually_nhdsWithin_of_forall hright_step)
  have hQR_eq : Q R = -(α * u R ^ 2 * R ^ (m - 1) * Real.exp (h R)) := by
    dsimp only [Q]
    have hfR : f R ≠ 0 := (hf_neg R ⟨ha.2, le_rfl⟩).ne
    have hdr : deriv f R = -(α * f R) := by linarith
    rw [hdr]; field_simp [hfR]
  have hadd_F₀ : (∫ r in (0 : ℝ)..a, F₀ r) + ∫ r in a..R, F₀ r = ∫ r in (0 : ℝ)..R, F₀ r :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hF₀_cont.mono (Icc_subset_Icc_right ha.2.le)).intervalIntegrable_of_Icc
        (μ := volume) ha.1.le)
      ((hF₀_cont.mono (Icc_subset_Icc_left ha.1.le)).intervalIntegrable_of_Icc
        (μ := volume) ha.2.le)
  have hi_du : IntervalIntegrable
      (fun r ↦ derivWithin u (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (h r)) volume 0 R :=
    (((hdu_cont.pow 2).mul (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn)).intervalIntegrable_of_Icc hR.le
  have hi_u2 : IntervalIntegrable
      (fun r ↦ τ₂ * (u r ^ 2 * r ^ (m - 1) * Real.exp (h r))) volume 0 R :=
    (continuousOn_const.mul ((((hu.continuousOn.pow 2).mul
      (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn)))).intervalIntegrable_of_Icc hR.le
  have hsplit : ∫ r in (0 : ℝ)..R, F₀ r =
      (∫ r in (0 : ℝ)..R, derivWithin u (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (h r)) -
      τ₂ * ∫ r in (0 : ℝ)..R, u r ^ 2 * r ^ (m - 1) * Real.exp (h r) := by
    have h1 : ∫ r in (0 : ℝ)..R, F₀ r =
        (∫ r in (0 : ℝ)..R, derivWithin u (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (h r)) -
        ∫ r in (0 : ℝ)..R, τ₂ * (u r ^ 2 * r ^ (m - 1) * Real.exp (h r)) := by
      rw [← intervalIntegral.integral_sub hi_du hi_u2]
      exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [F₀]; ring
    rw [h1, intervalIntegral.integral_const_mul]
  linarith

/-- **Nodal-shift Picone variational inequality on `w₀^⊥`** for a one-node `ℓ = 0` radial Robin
solution `f` with eigenvalue `τ₂ ≥ τ₁`, where `w₀` is an `ℓ = 0` Robin eigenfunction at `τ₁`
nonvanishing at the node `a ∈ (0, R)`. -/
theorem IsWeightedRadialSol.rayleigh_le_of_one_node_orth (hm : 1 ≤ m) (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {α τ₁ τ₂ a : ℝ} {w₀ f v : ℝ → ℝ}
    (hw₀ : IsWeightedRadialSol m 0 h τ₁ R w₀) (hw₀_0 : m = 1 → deriv w₀ 0 = 0)
    (hw₀_robin : deriv w₀ R + α * w₀ R = 0) (hw₀_a : w₀ a ≠ 0)
    (hf : IsWeightedRadialSol m 0 h τ₂ R f) (hτ : τ₁ ≤ τ₂)
    (ha : a ∈ Ioo 0 R) (hf_pos : ∀ r ∈ Ico 0 a, 0 < f r) (hfa : f a = 0)
    (hf_neg : ∀ r ∈ Ioc a R, f r < 0)
    (hf_0 : m = 1 → deriv f 0 = 0) (hf_robin : deriv f R + α * f R = 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 R))
    (horth : ∫ r in (0 : ℝ)..R, v r * w₀ r * r ^ (m - 1) * Real.exp (h r) = 0) :
    τ₂ * ∫ r in (0 : ℝ)..R, v r ^ 2 * r ^ (m - 1) * Real.exp (h r) ≤
      (∫ r in (0 : ℝ)..R, derivWithin v (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (h r)) +
        α * v R ^ 2 * R ^ (m - 1) * Real.exp (h R) := by
  let c : ℝ := v a / w₀ a
  let u : ℝ → ℝ := fun r ↦ v r - c * w₀ r
  have hw₀_c1 : ContDiffOn ℝ 1 w₀ (Icc 0 R) := hw₀.contDiffOn_one hR
  have hu_c1 : ContDiffOn ℝ 1 u (Icc 0 R) := hv.sub (contDiffOn_const.mul hw₀_c1)
  have hua : u a = 0 := by dsimp only [u, c]; rw [div_mul_cancel₀ _ hw₀_a, sub_self]
  have hpic := hf.rayleigh_le_of_one_node hm hR hh ha hf_pos hfa hf_neg hf_0 hf_robin hu_c1 hua
  have hdu_eq : ∀ r ∈ Icc 0 R,
      derivWithin u (Icc 0 R) r = derivWithin v (Icc 0 R) r - c * deriv w₀ r := fun r hr ↦ by
    have hdv := (hv.differentiableOn (by norm_num) r hr).hasDerivWithinAt
    have hdw := (hw₀.hasDerivWithinAt_left hR hr).const_mul c
    exact (hdv.sub hdw).derivWithin (uniqueDiffOn_Icc hR r hr)
  have hdv_cont : ContinuousOn (derivWithin v (Icc 0 R)) (Icc 0 R) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)).1 hv |>.2
  let ρ : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r)
  have hρ_cont : ContinuousOn ρ (Icc 0 R) :=
    (continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn)
  have hi_v2 : IntervalIntegrable (fun r ↦ v r ^ 2 * ρ r) volume 0 R :=
    ((hv.continuousOn.pow 2).mul hρ_cont).intervalIntegrable_of_Icc hR.le
  have hi_vw : IntervalIntegrable (fun r ↦ v r * w₀ r * ρ r) volume 0 R :=
    ((hv.continuousOn.mul hw₀.continuousOn).mul hρ_cont).intervalIntegrable_of_Icc hR.le
  have hi_w2 : IntervalIntegrable (fun r ↦ w₀ r ^ 2 * ρ r) volume 0 R :=
    ((hw₀.continuousOn.pow 2).mul hρ_cont).intervalIntegrable_of_Icc hR.le
  have hu2_expand : ∫ r in (0 : ℝ)..R, u r ^ 2 * (r ^ (m - 1) * Real.exp (h r)) =
      (∫ r in (0 : ℝ)..R, v r ^ 2 * (r ^ (m - 1) * Real.exp (h r))) +
        c ^ 2 * ∫ r in (0 : ℝ)..R, w₀ r ^ 2 * (r ^ (m - 1) * Real.exp (h r)) := by
    have hcongr : ∫ r in (0 : ℝ)..R, u r ^ 2 * ρ r =
        ∫ r in (0 : ℝ)..R, ((v r ^ 2 * ρ r - 2 * c * (v r * w₀ r * ρ r)) +
          c ^ 2 * (w₀ r ^ 2 * ρ r)) :=
      intervalIntegral.integral_congr fun r _ ↦ by dsimp only [u]; ring
    have horth' : ∫ r in (0 : ℝ)..R, v r * w₀ r * ρ r = 0 := by
      simpa only [ρ, mul_assoc] using horth
    rw [intervalIntegral.integral_add (hi_v2.sub (hi_vw.const_mul (2 * c)))
      (hi_w2.const_mul (c ^ 2)),
      intervalIntegral.integral_sub hi_v2 (hi_vw.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      horth', mul_zero, sub_zero] at hcongr
    exact hcongr
  have hi_dv2 : IntervalIntegrable (fun r ↦ derivWithin v (Icc 0 R) r ^ 2 * ρ r) volume 0 R :=
    ((hdv_cont.pow 2).mul hρ_cont).intervalIntegrable_of_Icc hR.le
  have hi_dvw :
      IntervalIntegrable (fun r ↦ derivWithin v (Icc 0 R) r * deriv w₀ r * ρ r) volume 0 R :=
    ((hdv_cont.mul hw₀.continuousOn_deriv).mul hρ_cont).intervalIntegrable_of_Icc hR.le
  have hi_dw2 : IntervalIntegrable (fun r ↦ deriv w₀ r ^ 2 * ρ r) volume 0 R :=
    ((hw₀.continuousOn_deriv.pow 2).mul hρ_cont).intervalIntegrable_of_Icc hR.le
  have hdu2_expand :
      ∫ r in (0 : ℝ)..R, derivWithin u (Icc 0 R) r ^ 2 * (r ^ (m - 1) * Real.exp (h r)) =
      (∫ r in (0 : ℝ)..R, derivWithin v (Icc 0 R) r ^ 2 * (r ^ (m - 1) * Real.exp (h r))) -
        2 * c * (∫ r in (0 : ℝ)..R,
          derivWithin v (Icc 0 R) r * deriv w₀ r * (r ^ (m - 1) * Real.exp (h r))) +
        c ^ 2 * ∫ r in (0 : ℝ)..R, deriv w₀ r ^ 2 * (r ^ (m - 1) * Real.exp (h r)) := by
    have hcongr : ∫ r in (0 : ℝ)..R, derivWithin u (Icc 0 R) r ^ 2 * ρ r =
        ∫ r in (0 : ℝ)..R, ((derivWithin v (Icc 0 R) r ^ 2 * ρ r -
          2 * c * (derivWithin v (Icc 0 R) r * deriv w₀ r * ρ r)) +
          c ^ 2 * (deriv w₀ r ^ 2 * ρ r)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR.le] at hr
      rw [hdu_eq r hr]; ring
    rw [intervalIntegral.integral_add (hi_dv2.sub (hi_dvw.const_mul (2 * c)))
      (hi_dw2.const_mul (c ^ 2)),
      intervalIntegral.integral_sub hi_dv2 (hi_dvw.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcongr
    exact hcongr
  have hbil := hw₀.bilinear_energy_eq_of_ell_zero hm hR hh hw₀_0 hw₀_robin hv
  rw [horth, mul_zero] at hbil
  have hen := hw₀.energy_eq hm hR hh hw₀.continuousOn (fun r _ ↦ by simp) (fun hm1 _ ↦ hw₀_0 hm1)
    hw₀_robin
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero] at hen
  have hw2_nonneg : 0 ≤ ∫ r in (0 : ℝ)..R, w₀ r ^ 2 * (r ^ (m - 1) * Real.exp (h r)) :=
    intervalIntegral.integral_nonneg hR.le fun r hr ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le)
  have hdiff_nonneg :
      0 ≤ c ^ 2 * (τ₂ - τ₁) * ∫ r in (0 : ℝ)..R, w₀ r ^ 2 * (r ^ (m - 1) * Real.exp (h r)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hτ)) hw2_nonneg
  simp only [mul_assoc] at hpic hbil hen hu2_expand hdu2_expand ⊢
  set Iv2 := ∫ r in (0 : ℝ)..R, v r ^ 2 * (r ^ (m - 1) * Real.exp (h r))
  set Iw2 := ∫ r in (0 : ℝ)..R, w₀ r ^ 2 * (r ^ (m - 1) * Real.exp (h r))
  set Idv2 := ∫ r in (0 : ℝ)..R, derivWithin v (Icc 0 R) r ^ 2 * (r ^ (m - 1) * Real.exp (h r))
  set Idvw := ∫ r in (0 : ℝ)..R,
    derivWithin v (Icc 0 R) r * (deriv w₀ r * (r ^ (m - 1) * Real.exp (h r)))
  set Idw2 := ∫ r in (0 : ℝ)..R, deriv w₀ r ^ 2 * (r ^ (m - 1) * Real.exp (h r))
  set W := R ^ (m - 1) * Real.exp (h R)
  have hlhs : τ₂ * ∫ r in (0 : ℝ)..R, u r ^ 2 * (r ^ (m - 1) * Real.exp (h r)) =
      τ₂ * Iv2 + c ^ 2 * (τ₂ * Iw2) := by
    rw [hu2_expand]; ring
  have hrhs_eq :
      (∫ r in (0 : ℝ)..R, derivWithin u (Icc 0 R) r ^ 2 * (r ^ (m - 1) * Real.exp (h r))) +
        α * (u R ^ 2 * W) =
      (Idv2 + α * (v R ^ 2 * W)) - 2 * c * (Idvw + α * (v R * (w₀ R * W))) +
        c ^ 2 * (Idw2 + α * (w₀ R ^ 2 * W)) := by
    rw [hdu2_expand]
    dsimp only [u]
    ring
  rw [hlhs, hrhs_eq, hbil, hen] at hpic
  have hdiff' : 0 ≤ c ^ 2 * (τ₂ * Iw2) - c ^ 2 * (τ₁ * Iw2) := by
    have : c ^ 2 * (τ₂ * Iw2) - c ^ 2 * (τ₁ * Iw2) = c ^ 2 * (τ₂ - τ₁) * Iw2 := by ring
    rw [this]; exact hdiff_nonneg
  linarith

end PiconeVariational

end ODE

end
