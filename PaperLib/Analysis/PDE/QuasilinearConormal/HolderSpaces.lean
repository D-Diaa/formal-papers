module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spatial and Parabolic Interval Hölder Spaces and Uniformly Elliptic Diffusivity Potentials

One-dimensional spatial $C^{2+\beta}([a, b])$ and anisotropic parabolic
$\mathscr{H}^{2+\beta, 1+\beta/2}([a, b] \times [t_0, t_1])$ Hölder spaces on closed intervals,
their local-in-time counterparts $\mathscr{H}^{2+\beta, 1+\beta/2}_{\mathrm{loc}}([a, b] \times
[0, T))$, Landau–Kolmogorov–Krylov $(1 + \beta)/2$ temporal Hölder regularity of the first spatial
derivative, and global $C^3$-diffeomorphism inversion of uniformly elliptic diffusivity potentials
for quasilinear parabolic conormal boundary-value problems.

## Main definitions

* `PaperLib.QuasilinearConormal.spatialDerivOn`,
  `PaperLib.QuasilinearConormal.spatialSecondDerivOn`,
  `PaperLib.QuasilinearConormal.timeDerivOn`, `PaperLib.QuasilinearConormal.timeDerivIci`:
  within-interval spatial and temporal derivative operators.
* `PaperLib.QuasilinearConormal.MemIntervalC2Holder`,
  `PaperLib.QuasilinearConormal.MemIntervalParabolicHolder21`,
  `PaperLib.QuasilinearConormal.MemLocIntervalParabolicHolder21`: spatial $C^{2+\beta}([a, b])$,
  compact parabolic $\mathscr{H}^{2+\beta, 1+\beta/2}([a, b] \times [t_0, t_1])$, and
  local-in-time parabolic Hölder spaces.
* `PaperLib.QuasilinearConormal.IsUniformlyEllipticPotential`,
  `PaperLib.QuasilinearConormal.potentialInv`: uniformly elliptic scalar diffusivity potentials
  and their global inverses.

## Main results

* `PaperLib.QuasilinearConormal.MemIntervalC2Holder.comp_contDiff_three`,
  `PaperLib.QuasilinearConormal.not_memIntervalC2Holder_signedSq_sub_midpoint`: spatial
  $C^{2+\beta}([a, b])$ composition closure and $C^1 \setminus C^{2+\beta}$ counterexample.
* `PaperLib.QuasilinearConormal.MemIntervalParabolicHolder21.continuousOn_uncurry`,
  `PaperLib.QuasilinearConormal.MemIntervalParabolicHolder21.exists_spatialDerivOn_holder_time`,
  `PaperLib.QuasilinearConormal.MemIntervalParabolicHolder21.continuousOn_spatialDerivOn`: joint
  continuity and $(1 + \beta)/2$ temporal Hölder continuity of $\partial_x z$.
* `PaperLib.QuasilinearConormal.contDiff_potentialInv`,
  `PaperLib.QuasilinearConormal.memIntervalC2Holder_potentialInv_comp`: global
  $C^3$-diffeomorphism theory for uniformly elliptic potentials and $C^{2+\beta}([a, b])$
  pullback regularity.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics, vol. 12, American Mathematical Society, 1996, `doi:10.1090/gsm/012`.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs, vol. 23, American Mathematical
  Society, 1968, `doi:10.1090/mmono/023`.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  `doi:10.1142/3302`.
-/

public section

noncomputable section

namespace PaperLib.QuasilinearConormal

open Set Filter
open scoped Topology

/-! ### Within-interval spatial and temporal derivatives -/

section IntervalDerivatives

/-- First spatial derivative of `f : ℝ → ℝ` within the closed interval `[a, b]` at `x`. -/
def spatialDerivOn (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Set.Icc a b) x

/-- Function-level unfolding of `spatialDerivOn`. -/
theorem spatialDerivOn_def (a b : ℝ) (f : ℝ → ℝ) :
    spatialDerivOn a b f = derivWithin f (Set.Icc a b) := by rfl

@[simp, grind =]
theorem spatialDerivOn_apply (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    spatialDerivOn a b f x = derivWithin f (Set.Icc a b) x := by rfl

/-- Second spatial derivative of `f : ℝ → ℝ` within the closed interval `[a, b]` at `x`. -/
def spatialSecondDerivOn (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin (derivWithin f (Set.Icc a b)) (Set.Icc a b) x

/-- Function-level unfolding of `spatialSecondDerivOn`. -/
theorem spatialSecondDerivOn_def (a b : ℝ) (f : ℝ → ℝ) :
    spatialSecondDerivOn a b f = derivWithin (derivWithin f (Set.Icc a b)) (Set.Icc a b) := by rfl

@[simp, grind =]
theorem spatialSecondDerivOn_apply (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    spatialSecondDerivOn a b f x =
      derivWithin (derivWithin f (Set.Icc a b)) (Set.Icc a b) x := by rfl

/-- First temporal derivative of `z : ℝ → ℝ → ℝ` within the closed time interval `[t₀, t₁]`. -/
def timeDerivOn (t₀ t₁ : ℝ) (z : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := derivWithin (z x) (Set.Icc t₀ t₁) t

/-- Function-level unfolding of `timeDerivOn`. -/
theorem timeDerivOn_def (t₀ t₁ : ℝ) (z : ℝ → ℝ → ℝ) (x : ℝ) :
    timeDerivOn t₀ t₁ z x = derivWithin (z x) (Set.Icc t₀ t₁) := by rfl

@[simp, grind =]
theorem timeDerivOn_apply (t₀ t₁ : ℝ) (z : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDerivOn t₀ t₁ z x t = derivWithin (z x) (Set.Icc t₀ t₁) t := by rfl

/-- First temporal derivative of `z : ℝ → ℝ → ℝ` within the nonnegative half-line `[0, ∞)`. -/
def timeDerivIci (z : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := derivWithin (z x) (Set.Ici 0) t

/-- Function-level unfolding of `timeDerivIci`. -/
theorem timeDerivIci_def (z : ℝ → ℝ → ℝ) (x : ℝ) :
    timeDerivIci z x = derivWithin (z x) (Set.Ici 0) := by rfl

@[simp, grind =]
theorem timeDerivIci_apply (z : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDerivIci z x t = derivWithin (z x) (Set.Ici 0) t := by rfl

/-- Congruence of `spatialDerivOn a b` under equality on `Set.Icc a b`. -/
theorem spatialDerivOn_congr {a b x : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : spatialDerivOn a b f x = spatialDerivOn a b g x :=
  derivWithin_congr hfg (hfg hx)

/-- Congruence of `spatialSecondDerivOn a b` under equality on `Set.Icc a b`. -/
theorem spatialSecondDerivOn_congr {a b x : ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    spatialSecondDerivOn a b f x = spatialSecondDerivOn a b g x := by
  have h1 : Set.EqOn (derivWithin f (Set.Icc a b)) (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
    fun y hy ↦ derivWithin_congr hfg (hfg hy)
  exact derivWithin_congr h1 (h1 hx)

/-- Congruence of `timeDerivOn t₀ t₁` under equality along `Set.Icc t₀ t₁`. -/
theorem timeDerivOn_congr {t₀ t₁ x t : ℝ} {z w : ℝ → ℝ → ℝ}
    (hzw : Set.EqOn (z x) (w x) (Set.Icc t₀ t₁)) (ht : t ∈ Set.Icc t₀ t₁) :
    timeDerivOn t₀ t₁ z x t = timeDerivOn t₀ t₁ w x t :=
  derivWithin_congr hzw (hzw ht)

/-- Congruence of `timeDerivIci` under equality along `Set.Ici 0`. -/
theorem timeDerivIci_congr {x t : ℝ} {z w : ℝ → ℝ → ℝ}
    (hzw : Set.EqOn (z x) (w x) (Set.Ici 0)) (ht : t ∈ Set.Ici 0) :
    timeDerivIci z x t = timeDerivIci w x t :=
  derivWithin_congr hzw (hzw ht)

/-- On `Set.Ioo a b`, `spatialDerivOn a b f` agrees with `deriv f`. -/
theorem spatialDerivOn_eq_deriv {a b x : ℝ} (f : ℝ → ℝ) (hx : x ∈ Set.Ioo a b) :
    spatialDerivOn a b f x = deriv f x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- On `Set.Ioo a b`, `spatialSecondDerivOn a b f` agrees with `deriv (deriv f)`. -/
theorem spatialSecondDerivOn_eq_deriv {a b x : ℝ} (f : ℝ → ℝ) (hx : x ∈ Set.Ioo a b) :
    spatialSecondDerivOn a b f x = deriv (deriv f) x := by
  have hloc : derivWithin f (Set.Icc a b) =ᶠ[𝓝 x] deriv f :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  rw [spatialSecondDerivOn_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hloc.deriv_eq

/-- On `Set.Ioo t₀ t₁`, `timeDerivOn t₀ t₁ z x` agrees with `deriv (z x)`. -/
theorem timeDerivOn_eq_deriv {t₀ t₁ x t : ℝ} (z : ℝ → ℝ → ℝ) (ht : t ∈ Set.Ioo t₀ t₁) :
    timeDerivOn t₀ t₁ z x t = deriv (z x) t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

/-- On `Set.Ioi 0`, `timeDerivIci z x` agrees with `deriv (z x)`. -/
theorem timeDerivIci_eq_deriv {x t : ℝ} (z : ℝ → ℝ → ℝ) (ht : t ∈ Set.Ioi 0) :
    timeDerivIci z x t = deriv (z x) t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

private lemma eventuallyEq_Icc_zero_Ici {S t : ℝ} (ht : t < S) :
    Set.Icc 0 S =ᶠ[𝓝 t] Set.Ici 0 :=
  Filter.eventuallyEqSet_iff.mpr
    (Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hs ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs.le⟩⟩)

/-- Differentiability within `[0, S]` at `t ∈ [0, S)` transfers to `[0, ∞)`. -/
theorem differentiableWithinAt_Ici_of_Icc {S : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ico 0 S)
    (hf : DifferentiableWithinAt ℝ f (Set.Icc 0 S) t) :
    DifferentiableWithinAt ℝ f (Set.Ici 0) t :=
  (differentiableWithinAt_congr_set (eventuallyEq_Icc_zero_Ici ht.2)).mp hf

/-- On `[0, S)`, `timeDerivOn 0 S z x t` coincides with `timeDerivIci z x t`. -/
theorem timeDerivOn_eq_timeDerivIci {S : ℝ} (z : ℝ → ℝ → ℝ) (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 S) : timeDerivOn 0 S z x t = timeDerivIci z x t :=
  derivWithin_congr_set (eventuallyEq_Icc_zero_Ici ht.2)

/-- Restricting `[t₀, t₁]` to a nondegenerate subinterval `[t₀', t₁']` preserves `timeDerivOn`. -/
theorem timeDerivOn_mono {t₀ t₁ t₀' t₁' : ℝ} (ht₀ : t₀ ≤ t₀') (ht₁ : t₁' ≤ t₁)
    (ht' : t₀' < t₁') {z : ℝ → ℝ → ℝ} {x t : ℝ}
    (hd : DifferentiableWithinAt ℝ (z x) (Set.Icc t₀ t₁) t) (ht : t ∈ Set.Icc t₀' t₁') :
    timeDerivOn t₀' t₁' z x t = timeDerivOn t₀ t₁ z x t :=
  derivWithin_subset (Set.Icc_subset_Icc ht₀ ht₁) (uniqueDiffOn_Icc ht' t ht) hd

/-- Within-interval spatial derivative of a constant function is zero. -/
theorem spatialDerivOn_const (a b c x : ℝ) : spatialDerivOn a b (fun _ ↦ c) x = 0 := by
  simp [derivWithin_fun_const]

/-- Within-interval spatial derivative of a sum. -/
theorem spatialDerivOn_add {a b x : ℝ} {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Icc a b) x)
    (hg : DifferentiableWithinAt ℝ g (Set.Icc a b) x) :
    spatialDerivOn a b (fun y ↦ f y + g y) x = spatialDerivOn a b f x + spatialDerivOn a b g x :=
  derivWithin_fun_add hf hg

/-- Within-interval spatial derivative of a difference. -/
theorem spatialDerivOn_sub {a b x : ℝ} {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Icc a b) x)
    (hg : DifferentiableWithinAt ℝ g (Set.Icc a b) x) :
    spatialDerivOn a b (fun y ↦ f y - g y) x = spatialDerivOn a b f x - spatialDerivOn a b g x :=
  derivWithin_fun_sub hf hg

/-- Within-interval spatial derivative of a negation. -/
theorem spatialDerivOn_neg (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    spatialDerivOn a b (fun y ↦ -f y) x = -spatialDerivOn a b f x := derivWithin.fun_neg

/-- Within-interval spatial derivative of a scalar multiple. -/
theorem spatialDerivOn_const_mul (a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    spatialDerivOn a b (fun y ↦ c * f y) x = c * spatialDerivOn a b f x :=
  derivWithin_const_mul_field c

/-- Within-interval second spatial derivative of a constant function is zero. -/
theorem spatialSecondDerivOn_const (a b c x : ℝ) :
    spatialSecondDerivOn a b (fun _ ↦ c) x = 0 := by simp [derivWithin_fun_const]

/-- Within-interval second spatial derivative of a negation. -/
theorem spatialSecondDerivOn_neg (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    spatialSecondDerivOn a b (fun y ↦ -f y) x = -spatialSecondDerivOn a b f x := by
  simp only [spatialSecondDerivOn_apply]
  have h1 : derivWithin (fun y ↦ -f y) (Set.Icc a b) = fun y ↦ -derivWithin f (Set.Icc a b) y := by
    ext y; exact derivWithin.fun_neg
  rw [h1, derivWithin.fun_neg]

/-- Within-interval second spatial derivative of a scalar multiple. -/
theorem spatialSecondDerivOn_const_mul (a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    spatialSecondDerivOn a b (fun y ↦ c * f y) x = c * spatialSecondDerivOn a b f x := by
  simp only [spatialSecondDerivOn_apply]
  have h1 : derivWithin (fun y ↦ c * f y) (Set.Icc a b) =
      fun y ↦ c * derivWithin f (Set.Icc a b) y := by ext y; exact derivWithin_const_mul_field c
  rw [h1, derivWithin_const_mul_field]

/-- Within-interval second spatial derivative of a sum of $C^2([a, b])$ functions. -/
theorem spatialSecondDerivOn_add {a b x : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    spatialSecondDerivOn a b (fun y ↦ f y + g y) x =
      spatialSecondDerivOn a b f x + spatialSecondDerivOn a b g x := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hdf : DifferentiableOn ℝ f (Set.Icc a b) := hf.differentiableOn (by norm_num)
  have hdg : DifferentiableOn ℝ g (Set.Icc a b) := hg.differentiableOn (by norm_num)
  have hdf' : DifferentiableOn ℝ (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    (hf.derivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hdg' : DifferentiableOn ℝ (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
    (hg.derivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have heq : Set.EqOn (derivWithin (fun y ↦ f y + g y) (Set.Icc a b))
      (fun y ↦ derivWithin f (Set.Icc a b) y + derivWithin g (Set.Icc a b) y) (Set.Icc a b) :=
    fun y hy ↦ derivWithin_fun_add (hdf y hy) (hdg y hy)
  rw [spatialSecondDerivOn_apply, derivWithin_congr heq (heq hx),
    derivWithin_fun_add (hdf' x hx) (hdg' x hx)]
  rfl

/-- Within-interval second spatial derivative of a difference of $C^2([a, b])$ functions. -/
theorem spatialSecondDerivOn_sub {a b x : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    spatialSecondDerivOn a b (fun y ↦ f y - g y) x =
      spatialSecondDerivOn a b f x - spatialSecondDerivOn a b g x := by
  have hsub : (fun y ↦ f y - g y) = fun y ↦ f y + -g y := by ext y; exact sub_eq_add_neg _ _
  rw [hsub, spatialSecondDerivOn_add hab hf hg.neg hx, spatialSecondDerivOn_neg, sub_eq_add_neg]

/-- Within-interval time derivative of a time-constant function is zero. -/
theorem timeDerivOn_const (t₀ t₁ : ℝ) (c : ℝ → ℝ) (x t : ℝ) :
    timeDerivOn t₀ t₁ (fun y _ ↦ c y) x t = 0 := by simp [derivWithin_fun_const]

/-- Within-interval time derivative of a sum. -/
theorem timeDerivOn_add {t₀ t₁ x t : ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : DifferentiableWithinAt ℝ (z x) (Set.Icc t₀ t₁) t)
    (hw : DifferentiableWithinAt ℝ (w x) (Set.Icc t₀ t₁) t) :
    timeDerivOn t₀ t₁ (fun y s ↦ z y s + w y s) x t =
      timeDerivOn t₀ t₁ z x t + timeDerivOn t₀ t₁ w x t := derivWithin_fun_add hz hw

/-- Within-interval time derivative of a difference. -/
theorem timeDerivOn_sub {t₀ t₁ x t : ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : DifferentiableWithinAt ℝ (z x) (Set.Icc t₀ t₁) t)
    (hw : DifferentiableWithinAt ℝ (w x) (Set.Icc t₀ t₁) t) :
    timeDerivOn t₀ t₁ (fun y s ↦ z y s - w y s) x t =
      timeDerivOn t₀ t₁ z x t - timeDerivOn t₀ t₁ w x t := derivWithin_fun_sub hz hw

/-- Within-interval time derivative of a negation. -/
theorem timeDerivOn_neg (t₀ t₁ : ℝ) (z : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDerivOn t₀ t₁ (fun y s ↦ -z y s) x t = -timeDerivOn t₀ t₁ z x t := derivWithin.fun_neg

/-- Within-interval time derivative of a scalar multiple. -/
theorem timeDerivOn_const_mul (t₀ t₁ c : ℝ) (z : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDerivOn t₀ t₁ (fun y s ↦ c * z y s) x t = c * timeDerivOn t₀ t₁ z x t :=
  derivWithin_const_mul_field c

/-- Half-line time derivative of a time-constant function is zero. -/
theorem timeDerivIci_const (c : ℝ → ℝ) (x t : ℝ) :
    timeDerivIci (fun y _ ↦ c y) x t = 0 := by simp [derivWithin_fun_const]

/-- Half-line time derivative of a sum. -/
theorem timeDerivIci_add {x t : ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : DifferentiableWithinAt ℝ (z x) (Set.Ici 0) t)
    (hw : DifferentiableWithinAt ℝ (w x) (Set.Ici 0) t) :
    timeDerivIci (fun y s ↦ z y s + w y s) x t = timeDerivIci z x t + timeDerivIci w x t :=
  derivWithin_fun_add hz hw

/-- Half-line time derivative of a difference. -/
theorem timeDerivIci_sub {x t : ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : DifferentiableWithinAt ℝ (z x) (Set.Ici 0) t)
    (hw : DifferentiableWithinAt ℝ (w x) (Set.Ici 0) t) :
    timeDerivIci (fun y s ↦ z y s - w y s) x t = timeDerivIci z x t - timeDerivIci w x t :=
  derivWithin_fun_sub hz hw

/-- Half-line time derivative of a negation. -/
theorem timeDerivIci_neg (z : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDerivIci (fun y s ↦ -z y s) x t = -timeDerivIci z x t := derivWithin.fun_neg

/-- Half-line time derivative of a scalar multiple. -/
theorem timeDerivIci_const_mul (c : ℝ) (z : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDerivIci (fun y s ↦ c * z y s) x t = c * timeDerivIci z x t :=
  derivWithin_const_mul_field c

end IntervalDerivatives

/-! ### Spatial $C^{2+\beta}([a, b])$ Hölder functions -/

section SpatialHolder

private lemma abs_sub_le_rpow_of_mem_Icc {β a b x₁ x₂ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hx₁ : x₁ ∈ Set.Icc a b) (hx₂ : x₂ ∈ Set.Icc a b) :
    |x₁ - x₂| ≤ (b - a) ^ (1 - β) * |x₁ - x₂| ^ β := by
  rcases eq_or_lt_of_le (abs_nonneg (x₁ - x₂)) with hd | hd
  · rw [← hd, Real.zero_rpow hβ₀.ne', mul_zero]
  · have hle : |x₁ - x₂| ≤ b - a :=
      abs_sub_le_iff.mpr ⟨by linarith [hx₁.2, hx₂.1], by linarith [hx₂.2, hx₁.1]⟩
    calc
      |x₁ - x₂| = |x₁ - x₂| ^ (1 - β) * |x₁ - x₂| ^ β := by
        rw [← Real.rpow_add hd, sub_add_cancel, Real.rpow_one]
      _ ≤ (b - a) ^ (1 - β) * |x₁ - x₂| ^ β :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hle (by linarith))
          (Real.rpow_nonneg hd.le β)

private lemma exists_holder_of_contDiffOn_one {β a b : ℝ} {g : ℝ → ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hab : a < b) (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    ∃ C > 0, ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b, |g x₁ - g x₂| ≤ C * |x₁ - x₂| ^ β := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hg_diff : DifferentiableOn ℝ g (Set.Icc a b) := hg.differentiableOn one_ne_zero
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn_derivWithin hs le_rfl)
  let L : ℝ := max M 1
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_right M 1)
  refine ⟨L * (b - a) ^ (1 - β), mul_pos hL_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab) _),
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hlip := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ (hg_diff y hy).hasDerivWithinAt)
    (fun y hy ↦ (hM y hy).trans (le_max_left M 1)) hx₂ hx₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  exact hlip.trans ((mul_le_mul_of_nonneg_left
    (abs_sub_le_rpow_of_mem_Icc hβ₀ hβ₁ hx₁ hx₂) hL_pos.le).trans_eq (mul_assoc _ _ _).symm)

/-- Membership of `f : ℝ → ℝ` in the classical Hölder space $C^{2+\beta}([a, b])$ with
`0 < β < 1` and `a < b`: `f` is $C^2$ on `[a, b]` and its within-interval second derivative is
uniformly `β`-Hölder on `[a, b]`. -/
def MemIntervalC2Holder (β a b : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ a < b ∧ ContDiffOn ℝ 2 f (Set.Icc a b) ∧
    ∃ C > 0, ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b,
      |spatialSecondDerivOn a b f x₁ - spatialSecondDerivOn a b f x₂| ≤ C * |x₁ - x₂| ^ β

/-- Definitional unfolding of `MemIntervalC2Holder`. -/
theorem memIntervalC2Holder_def (β a b : ℝ) (f : ℝ → ℝ) :
    MemIntervalC2Holder β a b f =
      (0 < β ∧ β < 1 ∧ a < b ∧ ContDiffOn ℝ 2 f (Set.Icc a b) ∧
        ∃ C > 0, ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b,
          |spatialSecondDerivOn a b f x₁ - spatialSecondDerivOn a b f x₂| ≤
            C * |x₁ - x₂| ^ β) := by rfl

@[grind =]
theorem memIntervalC2Holder_iff {β a b : ℝ} {f : ℝ → ℝ} :
    MemIntervalC2Holder β a b f ↔
      0 < β ∧ β < 1 ∧ a < b ∧ ContDiffOn ℝ 2 f (Set.Icc a b) ∧
        ∃ C > 0, ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b,
          |spatialSecondDerivOn a b f x₁ - spatialSecondDerivOn a b f x₂| ≤
            C * |x₁ - x₂| ^ β := by rfl

namespace MemIntervalC2Holder

/-- Congruence of `MemIntervalC2Holder β a b` under equality on `Set.Icc a b`. -/
theorem congr {β a b : ℝ} {f g : ℝ → ℝ} (hf : MemIntervalC2Holder β a b f)
    (hfg : Set.EqOn f g (Set.Icc a b)) : MemIntervalC2Holder β a b g := by
  obtain ⟨hβ₀, hβ₁, hab, hcd, C, hC, hhold⟩ := hf
  refine ⟨hβ₀, hβ₁, hab, hcd.congr hfg.symm, C, hC, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [← spatialSecondDerivOn_congr hfg hx₁, ← spatialSecondDerivOn_congr hfg hx₂]
  exact hhold x₁ hx₁ x₂ hx₂

/-- Constant functions belong to `MemIntervalC2Holder β a b` whenever `0 < β < 1` and `a < b`. -/
theorem const {β a b : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hab : a < b) (c : ℝ) :
    MemIntervalC2Holder β a b (fun _ ↦ c) := by
  refine ⟨hβ₀, hβ₁, hab, contDiffOn_const, 1, one_pos, fun _ _ _ _ ↦ ?_⟩
  rw [spatialSecondDerivOn_const, spatialSecondDerivOn_const, sub_self, abs_zero, one_mul]
  exact Real.rpow_nonneg (abs_nonneg _) β

/-- Closure of `MemIntervalC2Holder β a b` under negation. -/
theorem neg {β a b : ℝ} {f : ℝ → ℝ} (hf : MemIntervalC2Holder β a b f) :
    MemIntervalC2Holder β a b (fun x ↦ -f x) := by
  obtain ⟨hβ₀, hβ₁, hab, hcd, C, hC, hhold⟩ := hf
  refine ⟨hβ₀, hβ₁, hab, hcd.neg, C, hC, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [spatialSecondDerivOn_neg, spatialSecondDerivOn_neg, neg_sub_neg, abs_sub_comm]
  exact hhold x₁ hx₁ x₂ hx₂

/-- Closure of `MemIntervalC2Holder β a b` under addition. -/
theorem add {β a b : ℝ} {f g : ℝ → ℝ} (hf : MemIntervalC2Holder β a b f)
    (hg : MemIntervalC2Holder β a b g) : MemIntervalC2Holder β a b (fun x ↦ f x + g x) := by
  obtain ⟨hβ₀, hβ₁, hab, hcdf, Cf, hCf, hhf⟩ := hf
  obtain ⟨_, _, _, hcdg, Cg, hCg, hhg⟩ := hg
  refine ⟨hβ₀, hβ₁, hab, hcdf.add hcdg, Cf + Cg, add_pos hCf hCg, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [spatialSecondDerivOn_add hab hcdf hcdg hx₁, spatialSecondDerivOn_add hab hcdf hcdg hx₂]
  have heq : (spatialSecondDerivOn a b f x₁ + spatialSecondDerivOn a b g x₁) -
      (spatialSecondDerivOn a b f x₂ + spatialSecondDerivOn a b g x₂) =
      (spatialSecondDerivOn a b f x₁ - spatialSecondDerivOn a b f x₂) +
        (spatialSecondDerivOn a b g x₁ - spatialSecondDerivOn a b g x₂) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans
    ((add_le_add (hhf x₁ hx₁ x₂ hx₂) (hhg x₁ hx₁ x₂ hx₂)).trans_eq (add_mul _ _ _).symm)

/-- Closure of `MemIntervalC2Holder β a b` under subtraction. -/
theorem sub {β a b : ℝ} {f g : ℝ → ℝ} (hf : MemIntervalC2Holder β a b f)
    (hg : MemIntervalC2Holder β a b g) : MemIntervalC2Holder β a b (fun x ↦ f x - g x) :=
  (hf.add hg.neg).congr fun _ _ ↦ (sub_eq_add_neg _ _).symm

/-- Closure of `MemIntervalC2Holder β a b` under scalar multiplication. -/
theorem const_mul {β a b : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : MemIntervalC2Holder β a b f) :
    MemIntervalC2Holder β a b (fun x ↦ c * f x) := by
  obtain ⟨hβ₀, hβ₁, hab, hcd, C, hC, hhold⟩ := hf
  refine ⟨hβ₀, hβ₁, hab, contDiffOn_const.mul hcd, (|c| + 1) * C,
    mul_pos (by positivity) hC, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [spatialSecondDerivOn_const_mul, spatialSecondDerivOn_const_mul, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hhold x₁ hx₁ x₂ hx₂) (abs_nonneg c)).trans
    ((mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) β))).trans_eq (mul_assoc _ _ _).symm)

/-- Every `f ∈ C^{2+β}([a, b])` is continuous on `[a, b]`. -/
theorem continuousOn {β a b : ℝ} {f : ℝ → ℝ} (hf : MemIntervalC2Holder β a b f) :
    ContinuousOn f (Set.Icc a b) := hf.2.2.2.1.continuousOn

/-- For `f ∈ C^{2+β}([a, b])`, `spatialDerivOn a b f` is continuous on `[a, b]`. -/
theorem continuousOn_spatialDerivOn {β a b : ℝ} {f : ℝ → ℝ}
    (hf : MemIntervalC2Holder β a b f) :
    ContinuousOn (spatialDerivOn a b f) (Set.Icc a b) :=
  hf.2.2.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc hf.2.2.1) (by norm_num)

/-- For `f ∈ C^{2+β}([a, b])`, `spatialSecondDerivOn a b f` is continuous on `[a, b]`. -/
theorem continuousOn_spatialSecondDerivOn {β a b : ℝ} {f : ℝ → ℝ}
    (hf : MemIntervalC2Holder β a b f) :
    ContinuousOn (spatialSecondDerivOn a b f) (Set.Icc a b) := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hf.2.2.1
  exact (hf.2.2.2.1.derivWithin hs (m := 1) (by norm_num)).continuousOn_derivWithin hs le_rfl

end MemIntervalC2Holder

/-- Every $C^3([a, b])$ function belongs to $C^{2+\beta}([a, b])$ for any `0 < β < 1` and
`a < b`. -/
theorem memIntervalC2Holder_of_contDiffOn_three {β a b : ℝ} {f : ℝ → ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hab : a < b) (hf : ContDiffOn ℝ 3 f (Set.Icc a b)) :
    MemIntervalC2Holder β a b f := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hf2 : ContDiffOn ℝ 1 (spatialSecondDerivOn a b f) (Set.Icc a b) :=
    (hf.derivWithin hs (m := 2) (by norm_num)).derivWithin hs (by norm_num)
  exact ⟨hβ₀, hβ₁, hab, hf.of_le (by norm_num), exists_holder_of_contDiffOn_one hβ₀ hβ₁ hab hf2⟩

/-- First-order within-interval chain rule for `Ψ ∘ f` on `Set.Icc a b`. -/
theorem spatialDerivOn_comp_eq {a b : ℝ} {Ψ f : ℝ → ℝ} (hΨ : Differentiable ℝ Ψ)
    (hf : DifferentiableOn ℝ f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    spatialDerivOn a b (Ψ ∘ f) x = deriv Ψ (f x) * spatialDerivOn a b f x := by
  simp only [spatialDerivOn_apply]
  rw [← derivWithin_univ (f := Ψ)]
  exact derivWithin_comp x hΨ.differentiableAt.differentiableWithinAt (hf x hx) (mapsTo_univ f _)

/-- Second-order within-interval chain rule for `Ψ ∘ f` on `Set.Icc a b` when `a < b`,
`Ψ ∈ C^2(ℝ)`, and `f ∈ C^2([a, b])`. -/
theorem spatialSecondDerivOn_comp_eq {a b : ℝ} (hab : a < b) {Ψ f : ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    spatialSecondDerivOn a b (Ψ ∘ f) x =
      deriv (deriv Ψ) (f x) * (spatialDerivOn a b f x) ^ 2 +
        deriv Ψ (f x) * spatialSecondDerivOn a b f x := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hΨ₁ : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hΨ₂ : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
  have hf₁ : DifferentiableOn ℝ f (Set.Icc a b) := hf.differentiableOn (by norm_num)
  have hf₂ : DifferentiableOn ℝ (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    (hf.derivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have heq : Set.EqOn (derivWithin (Ψ ∘ f) (Set.Icc a b))
      (fun y ↦ deriv Ψ (f y) * derivWithin f (Set.Icc a b) y) (Set.Icc a b) :=
    fun y hy ↦ spatialDerivOn_comp_eq hΨ₁ hf₁ hy
  have hcomp_d : DifferentiableWithinAt ℝ (deriv Ψ ∘ f) (Set.Icc a b) x :=
    hΨ₂.differentiableAt.comp_differentiableWithinAt x (hf₁ x hx)
  have hcomp_eq : derivWithin (deriv Ψ ∘ f) (Set.Icc a b) x =
      deriv (deriv Ψ) (f x) * derivWithin f (Set.Icc a b) x := by
    simpa only [spatialDerivOn_apply] using spatialDerivOn_comp_eq hΨ₂ hf₁ hx
  rw [spatialSecondDerivOn_apply, derivWithin_congr heq (heq hx),
    show (fun y ↦ deriv Ψ (f y) * derivWithin f (Set.Icc a b) y) =
      fun y ↦ (deriv Ψ ∘ f) y * derivWithin f (Set.Icc a b) y from rfl,
    derivWithin_fun_mul hcomp_d (hf₂ x hx), hcomp_eq]
  simp only [Function.comp_apply, spatialDerivOn_apply, spatialSecondDerivOn_apply]; ring

/-- Post-composition by a global $C^3(\mathbb{R})$ scalar map preserves
`MemIntervalC2Holder β a b`. -/
theorem MemIntervalC2Holder.comp_contDiff_three {β a b : ℝ} {Ψ f : ℝ → ℝ}
    (hf : MemIntervalC2Holder β a b f) (hΨ : ContDiff ℝ 3 Ψ) :
    MemIntervalC2Holder β a b (Ψ ∘ f) := by
  have hv₂_cont : ContinuousOn (spatialSecondDerivOn a b f) (Set.Icc a b) :=
    hf.continuousOn_spatialSecondDerivOn
  obtain ⟨hβ₀, hβ₁, hab, hcd, Cf, hCf, hhf⟩ := hf
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hΨ₂ : ContDiff ℝ 2 Ψ := hΨ.of_le (by norm_num)
  have hΨ' : ContDiff ℝ 2 (deriv Ψ) := (contDiff_succ_iff_deriv.mp hΨ).2.2
  have hΨ'' : ContDiff ℝ 1 (deriv (deriv Ψ)) := (contDiff_succ_iff_deriv.mp hΨ').2.2
  have hf₁ : ContDiffOn ℝ 1 f (Set.Icc a b) := hcd.of_le (by norm_num)
  have hdf : ContDiffOn ℝ 1 (spatialDerivOn a b f) (Set.Icc a b) :=
    hcd.derivWithin hs (m := 1) (by norm_num)
  let term₁ : ℝ → ℝ := fun x ↦ deriv (deriv Ψ) (f x) * (spatialDerivOn a b f x) ^ 2
  obtain ⟨C₁, hC₁, hh₁⟩ := exists_holder_of_contDiffOn_one hβ₀ hβ₁ hab
    ((hΨ''.comp_contDiffOn hf₁).mul (hdf.pow 2))
  let u₂ : ℝ → ℝ := fun x ↦ deriv Ψ (f x)
  have hu₂_cd : ContDiffOn ℝ 1 u₂ (Set.Icc a b) := (hΨ'.of_le (by norm_num)).comp_contDiffOn hf₁
  obtain ⟨Cu, hCu, hhu⟩ := exists_holder_of_contDiffOn_one hβ₀ hβ₁ hab hu₂_cd
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₂_cd.continuousOn
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv₂_cont
  let Bu : ℝ := max Mu 1
  let Bv : ℝ := max Mv 1
  have hBu : 0 < Bu := lt_of_lt_of_le one_pos (le_max_right Mu 1)
  have : 0 < Bv := lt_of_lt_of_le one_pos (le_max_right Mv 1)
  refine ⟨hβ₀, hβ₁, hab, hΨ₂.comp_contDiffOn hcd, C₁ + Cu * Bv + Bu * Cf,
    by positivity, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [spatialSecondDerivOn_comp_eq hab hΨ₂ hcd hx₁, spatialSecondDerivOn_comp_eq hab hΨ₂ hcd hx₂]
  have hbv₁ : |spatialSecondDerivOn a b f x₁| ≤ Bv := by
    simpa only [Real.norm_eq_abs] using (hMv x₁ hx₁).trans (le_max_left Mv 1)
  have hbu₂ : |u₂ x₂| ≤ Bu := by
    simpa only [Real.norm_eq_abs] using (hMu x₂ hx₂).trans (le_max_left Mu 1)
  have hprod : |u₂ x₁ * spatialSecondDerivOn a b f x₁ - u₂ x₂ * spatialSecondDerivOn a b f x₂| ≤
      (Cu * Bv + Bu * Cf) * |x₁ - x₂| ^ β := by
    have heq : u₂ x₁ * spatialSecondDerivOn a b f x₁ - u₂ x₂ * spatialSecondDerivOn a b f x₂ =
        (u₂ x₁ - u₂ x₂) * spatialSecondDerivOn a b f x₁ +
          u₂ x₂ * (spatialSecondDerivOn a b f x₁ - spatialSecondDerivOn a b f x₂) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul (hhu x₁ hx₁ x₂ hx₂) hbv₁ (abs_nonneg _)
      (mul_nonneg hCu.le (Real.rpow_nonneg (abs_nonneg _) β)))
      (mul_le_mul hbu₂ (hhf x₁ hx₁ x₂ hx₂) (abs_nonneg _) hBu.le)).trans_eq (by ring)
  have heq₂ : (term₁ x₁ + u₂ x₁ * spatialSecondDerivOn a b f x₁) -
      (term₁ x₂ + u₂ x₂ * spatialSecondDerivOn a b f x₂) =
      (term₁ x₁ - term₁ x₂) +
        (u₂ x₁ * spatialSecondDerivOn a b f x₁ - u₂ x₂ * spatialSecondDerivOn a b f x₂) := by ring
  rw [heq₂]
  exact (abs_add_le _ _).trans ((add_le_add (hh₁ x₁ hx₁ x₂ hx₂) hprod).trans_eq (by ring))

/-- Positive benchmark: every affine-shifted cosine `x ↦ c₀ + A * cos (ω * x)` belongs to
`MemIntervalC2Holder β a b` for `0 < β < 1` and `a < b`. -/
theorem memIntervalC2Holder_cos {β a b : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hab : a < b)
    (c₀ A ω : ℝ) : MemIntervalC2Holder β a b (fun x ↦ c₀ + A * Real.cos (ω * x)) := by
  refine memIntervalC2Holder_of_contDiffOn_three hβ₀ hβ₁ hab ?_
  have hcd : ContDiff ℝ 3 (fun x ↦ c₀ + A * Real.cos (ω * x)) := by fun_prop
  exact hcd.contDiffOn

/-- Negative benchmark: `MemIntervalC2Holder β a b f` is empty whenever `β ≤ 0`. -/
theorem not_memIntervalC2Holder_of_beta_le_zero {β a b : ℝ} (hβ : β ≤ 0) (f : ℝ → ℝ) :
    ¬ MemIntervalC2Holder β a b f := fun h ↦ by linarith [h.1]

private lemma hasDerivAt_signedSq_sub (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y - c| * (y - c)) (2 * |x - c|) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id' x).sub_const c
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hloc : (fun y : ℝ ↦ |y - c| * (y - c)) =ᶠ[𝓝 x] fun y ↦ -((y - c) * (y - c)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by
        dsimp only; rw [abs_of_neg (sub_neg.mpr hy), neg_mul]
    refine ((hlin.fun_mul hlin).neg.congr_of_eventuallyEq hloc).congr_deriv ?_
    rw [abs_of_neg (sub_neg.mpr hlt)]; ring
  · rw [sub_self, abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
    refine hcont.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    simp only [Set.mem_compl_singleton_iff] at ht
    simp only [smul_eq_mul, add_sub_cancel_left, sub_self, mul_zero, sub_zero]
    field_simp [ht]
  · have hloc : (fun y : ℝ ↦ |y - c| * (y - c)) =ᶠ[𝓝 x] fun y ↦ (y - c) * (y - c) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y (hy : c < y) ↦ by
        dsimp only; rw [abs_of_pos (sub_pos.mpr hy)]
    refine ((hlin.fun_mul hlin).congr_of_eventuallyEq hloc).congr_deriv ?_
    rw [abs_of_pos (sub_pos.mpr hgt)]; ring

/-- The signed quadratic centered at the midpoint `(a + b) / 2` is globally $C^1(\mathbb{R})$. -/
theorem contDiff_one_signedSq_sub_midpoint (a b : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ ↦ |x - (a + b) / 2| * (x - (a + b) / 2)) := by
  let c : ℝ := (a + b) / 2
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_signedSq_sub c x).differentiableAt, ?_⟩
  have hderiv : deriv (fun x : ℝ ↦ |x - c| * (x - c)) = fun x ↦ 2 * |x - c| := by
    ext x; exact (hasDerivAt_signedSq_sub c x).deriv
  rw [hderiv]; fun_prop

/-- Sharpness benchmark ($C^1 \setminus C^2$): `x ↦ |x - (a + b) / 2| * (x - (a + b) / 2)` never
belongs to `MemIntervalC2Holder β a b`, because its first derivative `2 * |x - (a + b) / 2|` fails
to be differentiable at the interior midpoint `(a + b) / 2 ∈ (a, b)`. -/
theorem not_memIntervalC2Holder_signedSq_sub_midpoint (β a b : ℝ) :
    ¬ MemIntervalC2Holder β a b (fun x : ℝ ↦ |x - (a + b) / 2| * (x - (a + b) / 2)) := by
  intro h
  have hab : a < b := h.2.2.1
  let c : ℝ := (a + b) / 2
  have hc_ioo : c ∈ Set.Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hcd_open : ContDiffOn ℝ 2 (fun x : ℝ ↦ |x - c| * (x - c)) (Set.Ioo a b) :=
    h.2.2.2.1.mono Set.Ioo_subset_Icc_self
  have hcd1 : ContDiffOn ℝ 1 (deriv (fun x : ℝ ↦ |x - c| * (x - c))) (Set.Ioo a b) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hcd_open).2.2
  have hd_deriv : DifferentiableAt ℝ (deriv (fun x : ℝ ↦ |x - c| * (x - c))) c :=
    (hcd1.differentiableOn one_ne_zero c hc_ioo).differentiableAt (Ioo_mem_nhds hc_ioo.1 hc_ioo.2)
  have hderiv_eq : deriv (fun x : ℝ ↦ |x - c| * (x - c)) = fun x ↦ 2 * |x - c| := by
    ext x; exact (hasDerivAt_signedSq_sub c x).deriv
  rw [hderiv_eq] at hd_deriv
  have hL : HasDerivAt (fun x : ℝ ↦ 2 * |x - c|) (deriv (fun x ↦ 2 * |x - c|) c) c :=
    hd_deriv.hasDerivAt
  have hpos : HasDerivWithinAt (fun x : ℝ ↦ 2 * |x - c|) 2 (Set.Ioi c) c := by
    have hd := (((hasDerivWithinAt_id c (Set.Ioi c)).sub_const c).const_mul 2).congr_deriv
      (mul_one 2)
    exact hd.congr (fun x (hx : c < x) ↦ by rw [abs_of_pos (sub_pos.mpr hx)]; rfl) (by simp)
  have hneg : HasDerivWithinAt (fun x : ℝ ↦ 2 * |x - c|) (-2) (Set.Iio c) c := by
    have hd := (((hasDerivWithinAt_id c (Set.Iio c)).sub_const c).const_mul (-2 : ℝ)).congr_deriv
      (mul_one (-2))
    exact hd.congr (fun x (hx : x < c) ↦ by rw [abs_of_neg (sub_neg.mpr hx)]; dsimp; ring) (by simp)
  have hL1 := (uniqueDiffWithinAt_Ioi c).eq hL.hasDerivWithinAt hpos
  have hL2 := (uniqueDiffWithinAt_Iio c).eq hL.hasDerivWithinAt hneg
  have h2 : (2 : ℝ) = -2 := by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) (hL1.symm.trans hL2)
  norm_num at h2

end SpatialHolder

/-! ### Parabolic $\mathscr{H}^{2+\beta, 1+\beta/2}$ and local-in-time spaces -/

section ParabolicHolder

private lemma continuousOn_of_holder_Icc {a b C β : ℝ} {g : ℝ → ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hhold : ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b, |g x₁ - g x₂| ≤ C * |x₁ - x₂| ^ β) :
    ContinuousOn g (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  let δ : ℝ := (ε / (2 * C)) ^ (1 / β)
  refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by positivity)) _, fun x hx hdx ↦ ?_⟩
  rw [Real.dist_eq] at hdx ⊢
  have hrpow : |x - x₀| ^ β ≤ ε / (2 * C) :=
    (Real.rpow_le_rpow (abs_nonneg _) hdx.le hβ.le).trans_eq (by
      dsimp [δ]
      rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)), one_div_mul_cancel hβ.ne',
        Real.rpow_one])
  exact ((hhold x hx x₀ hx₀).trans (mul_le_mul_of_nonneg_left hrpow hC.le)).trans_lt
    ((by field_simp [hC.ne'] : C * (ε / (2 * C)) = ε / 2).trans_lt (half_lt_self hε))

private lemma continuousOn_prod_of_slice_of_holder_snd {a b t₀ t₁ K γ : ℝ} {F : ℝ → ℝ → ℝ}
    (hγ : 0 < γ) (hslice : ∀ s ∈ Set.Icc t₀ t₁, ContinuousOn (fun x ↦ F x s) (Set.Icc a b))
    (hhold : ∀ x ∈ Set.Icc a b, ∀ s₁ ∈ Set.Icc t₀ t₁, ∀ s₂ ∈ Set.Icc t₀ t₁,
      |F x s₁ - F x s₂| ≤ K * |s₁ - s₂| ^ γ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc t₀ t₁) := by
  rw [Metric.continuousOn_iff]
  intro ⟨x₀, s₀⟩ ⟨hx₀, hs₀⟩ ε hε
  obtain ⟨δ₁, hδ₁, hx_cont⟩ := Metric.continuousOn_iff.mp (hslice s₀ hs₀) x₀ hx₀ (ε / 2)
    (half_pos hε)
  let K' : ℝ := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right K 1)
  let δ₂ : ℝ := (ε / (4 * K')) ^ (1 / γ)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _),
    fun ⟨x, s⟩ ⟨hx, hs⟩ hpq ↦ ?_⟩
  rw [Prod.dist_eq] at hpq
  have hdx : dist x x₀ < δ₁ := (le_max_left _ _).trans_lt (hpq.trans_le (min_le_left _ _))
  have hds : |s - s₀| < δ₂ := by
    simpa only [Real.dist_eq] using (le_max_right _ _).trans_lt (hpq.trans_le (min_le_right _ _))
  have hrpow : |s - s₀| ^ γ ≤ ε / (4 * K') :=
    (Real.rpow_le_rpow (abs_nonneg _) hds.le hγ.le).trans_eq (by
      dsimp [δ₂]
      rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)), one_div_mul_cancel hγ.ne',
        Real.rpow_one])
  have hs_bound : |F x s - F x s₀| ≤ ε / 4 :=
    ((hhold x hx s hs s₀ hs₀).trans (mul_le_mul_of_nonneg_right (le_max_left K 1)
      (Real.rpow_nonneg (abs_nonneg _) γ))).trans
      ((mul_le_mul_of_nonneg_left hrpow hK'.le).trans_eq (by field_simp [hK'.ne']))
  have hx_bound : |F x s₀ - F x₀ s₀| < ε / 2 := by
    simpa only [Real.dist_eq] using hx_cont x hx hdx
  rw [Real.dist_eq, show F x s - F x₀ s₀ = (F x s - F x s₀) + (F x s₀ - F x₀ s₀) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hs_bound hx_bound).trans (by linarith))

private lemma taylor_remainder_second_order_bound {β a b L : ℝ} {g : ℝ → ℝ}
    (hβ₀ : 0 < β) (hab : a < b) (hL : 0 ≤ L) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hhold : ∀ y ∈ Set.Icc a b,
      |spatialSecondDerivOn a b g y - spatialSecondDerivOn a b g x| ≤ L * |y - x| ^ β)
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    |g y - g x - spatialDerivOn a b g x * (y - x) -
        (1 / 2) * spatialSecondDerivOn a b g x * (y - x) ^ 2| ≤
      L * |y - x| ^ β * |y - x| ^ 2 := by
  let s : Set ℝ := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hg₁ : DifferentiableOn ℝ g s := hg.differentiableOn (by norm_num)
  have hg₂ : DifferentiableOn ℝ (derivWithin g s) s :=
    (hg.derivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
  let d₁ : ℝ := spatialDerivOn a b g x
  let d₂ : ℝ := spatialSecondDerivOn a b g x
  let r : ℝ → ℝ := fun w ↦ g w - g x - d₁ * (w - x) - (1 / 2) * d₂ * (w - x) ^ 2
  let r₁ : ℝ → ℝ := fun w ↦ derivWithin g s w - d₁ - d₂ * (w - x)
  have hr_deriv : ∀ w ∈ s, HasDerivWithinAt r (r₁ w) s w := fun w hw ↦ by
    have hlin : HasDerivWithinAt (fun u ↦ u - x) 1 s w := (hasDerivWithinAt_id w s).sub_const x
    have hp₂ : HasDerivWithinAt (fun u ↦ (1 / 2) * d₂ * (u - x) ^ 2)
        ((1 / 2) * d₂ * (1 * (w - x) + (w - x) * 1)) s w := by
      simpa only [sq] using (hlin.fun_mul hlin).const_mul ((1 / 2) * d₂)
    exact ((((hg₁ w hw).hasDerivWithinAt.sub_const (g x)).sub (hlin.const_mul d₁)).sub
      hp₂).congr_deriv (by dsimp [r₁]; ring)
  have hr₁_deriv : ∀ w ∈ s, HasDerivWithinAt r₁ (spatialSecondDerivOn a b g w - d₂) s w :=
    fun w hw ↦ (((hg₂ w hw).hasDerivWithinAt.sub_const d₁).sub
      (((hasDerivWithinAt_id w s).sub_const x).const_mul d₂)).congr_deriv
      (by simp [spatialSecondDerivOn_apply, s])
  let I : Set ℝ := Set.uIcc x y
  have hIs : I ⊆ s := Set.uIcc_subset_Icc hx hy
  have hw_dist : ∀ w ∈ I, |w - x| ≤ |y - x| := fun w hw ↦ by
    rcases Set.mem_uIcc.mp hw with ⟨hxw, hwy⟩ | ⟨hyw, hwx⟩
    · exact abs_sub_le_iff.mpr
        ⟨by linarith [le_abs_self (y - x)], by linarith [le_abs_self (y - x)]⟩
    · exact abs_sub_le_iff.mpr
        ⟨by linarith [neg_le_abs (y - x)], by linarith [neg_le_abs (y - x)]⟩
  let M₂ : ℝ := L * |y - x| ^ β
  have hr₁_bound : ∀ w ∈ I, ‖r₁ w‖ ≤ M₂ * ‖y - x‖ := fun w hw ↦ by
    have hstep := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hr₁_deriv u (hIs hu)).mono hIs)
      (fun u hu ↦ by
        rw [Real.norm_eq_abs]
        exact (hhold u (hIs hu)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hw_dist u hu) hβ₀.le) hL))
      left_mem_uIcc hw
    have hr₁_x : r₁ x = 0 := by simp [r₁, d₁, spatialDerivOn_apply, s]
    rw [hr₁_x, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hstep
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hstep.trans (mul_le_mul_of_nonneg_left (hw_dist w hw)
      (mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) β)))
  have hr_step := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw ↦ (hr_deriv w (hIs hw)).mono hIs) hr₁_bound left_mem_uIcc right_mem_uIcc
  have hr_x : r x = 0 := by simp [r]
  rw [hr_x, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hr_step
  exact hr_step.trans_eq (by dsimp [M₂]; ring)

/-- Membership of `z : ℝ → ℝ → ℝ` in the anisotropic parabolic Hölder space
$\mathscr{H}^{2+\beta, 1+\beta/2}([a, b] \times [t_0, t_1])$: spatial slices are $C^2([a, b])$,
temporal trajectories are $C^1([t_0, t_1])$, and both `spatialSecondDerivOn` and `timeDerivOn` are
`β`-Hölder in space and `(β / 2)`-Hölder in time on `[a, b] × [t₀, t₁]`. -/
def MemIntervalParabolicHolder21 (β a b t₀ t₁ : ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ a < b ∧ t₀ < t₁ ∧
    (∀ t ∈ Set.Icc t₀ t₁, ContDiffOn ℝ 2 (fun x ↦ z x t) (Set.Icc a b)) ∧
    (∀ x ∈ Set.Icc a b, ContDiffOn ℝ 1 (z x) (Set.Icc t₀ t₁)) ∧
    ∃ C > 0, ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b,
      ∀ s₁ ∈ Set.Icc t₀ t₁, ∀ s₂ ∈ Set.Icc t₀ t₁,
        |spatialSecondDerivOn a b (fun x ↦ z x s₁) x₁ -
            spatialSecondDerivOn a b (fun x ↦ z x s₁) x₂| ≤ C * |x₁ - x₂| ^ β ∧
        |spatialSecondDerivOn a b (fun x ↦ z x s₁) x₁ -
            spatialSecondDerivOn a b (fun x ↦ z x s₂) x₁| ≤ C * |s₁ - s₂| ^ (β / 2) ∧
        |timeDerivOn t₀ t₁ z x₁ s₁ - timeDerivOn t₀ t₁ z x₂ s₁| ≤ C * |x₁ - x₂| ^ β ∧
        |timeDerivOn t₀ t₁ z x₁ s₁ - timeDerivOn t₀ t₁ z x₁ s₂| ≤ C * |s₁ - s₂| ^ (β / 2)

/-- Definitional unfolding of `MemIntervalParabolicHolder21`. -/
theorem memIntervalParabolicHolder21_def (β a b t₀ t₁ : ℝ) (z : ℝ → ℝ → ℝ) :
    MemIntervalParabolicHolder21 β a b t₀ t₁ z =
      (0 < β ∧ β < 1 ∧ a < b ∧ t₀ < t₁ ∧
        (∀ t ∈ Set.Icc t₀ t₁, ContDiffOn ℝ 2 (fun x ↦ z x t) (Set.Icc a b)) ∧
        (∀ x ∈ Set.Icc a b, ContDiffOn ℝ 1 (z x) (Set.Icc t₀ t₁)) ∧
        ∃ C > 0, ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b,
          ∀ s₁ ∈ Set.Icc t₀ t₁, ∀ s₂ ∈ Set.Icc t₀ t₁,
            |spatialSecondDerivOn a b (fun x ↦ z x s₁) x₁ -
                spatialSecondDerivOn a b (fun x ↦ z x s₁) x₂| ≤ C * |x₁ - x₂| ^ β ∧
            |spatialSecondDerivOn a b (fun x ↦ z x s₁) x₁ -
                spatialSecondDerivOn a b (fun x ↦ z x s₂) x₁| ≤ C * |s₁ - s₂| ^ (β / 2) ∧
            |timeDerivOn t₀ t₁ z x₁ s₁ - timeDerivOn t₀ t₁ z x₂ s₁| ≤ C * |x₁ - x₂| ^ β ∧
            |timeDerivOn t₀ t₁ z x₁ s₁ - timeDerivOn t₀ t₁ z x₁ s₂| ≤
              C * |s₁ - s₂| ^ (β / 2)) := by rfl

@[grind =]
theorem memIntervalParabolicHolder21_iff {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ} :
    MemIntervalParabolicHolder21 β a b t₀ t₁ z ↔
      0 < β ∧ β < 1 ∧ a < b ∧ t₀ < t₁ ∧
        (∀ t ∈ Set.Icc t₀ t₁, ContDiffOn ℝ 2 (fun x ↦ z x t) (Set.Icc a b)) ∧
        (∀ x ∈ Set.Icc a b, ContDiffOn ℝ 1 (z x) (Set.Icc t₀ t₁)) ∧
        ∃ C > 0, ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b,
          ∀ s₁ ∈ Set.Icc t₀ t₁, ∀ s₂ ∈ Set.Icc t₀ t₁,
            |spatialSecondDerivOn a b (fun x ↦ z x s₁) x₁ -
                spatialSecondDerivOn a b (fun x ↦ z x s₁) x₂| ≤ C * |x₁ - x₂| ^ β ∧
            |spatialSecondDerivOn a b (fun x ↦ z x s₁) x₁ -
                spatialSecondDerivOn a b (fun x ↦ z x s₂) x₁| ≤ C * |s₁ - s₂| ^ (β / 2) ∧
            |timeDerivOn t₀ t₁ z x₁ s₁ - timeDerivOn t₀ t₁ z x₂ s₁| ≤ C * |x₁ - x₂| ^ β ∧
            |timeDerivOn t₀ t₁ z x₁ s₁ - timeDerivOn t₀ t₁ z x₁ s₂| ≤
              C * |s₁ - s₂| ^ (β / 2) := by rfl

namespace MemIntervalParabolicHolder21

/-- Congruence of `MemIntervalParabolicHolder21` under equality on
`Set.Icc a b ×ˢ Set.Icc t₀ t₁`. -/
theorem congr {β a b t₀ t₁ : ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z)
    (hzw : Set.EqOn (Function.uncurry z) (Function.uncurry w) (Set.Icc a b ×ˢ Set.Icc t₀ t₁)) :
    MemIntervalParabolicHolder21 β a b t₀ t₁ w := by
  obtain ⟨hβ₀, hβ₁, hab, ht, hzx, hzt, C, hC, hhold⟩ := hz
  have hslice_x : ∀ t ∈ Set.Icc t₀ t₁, Set.EqOn (fun x ↦ z x t) (fun x ↦ w x t) (Set.Icc a b) :=
    fun t ht' x hx ↦ hzw (x := (x, t)) ⟨hx, ht'⟩
  have hslice_t : ∀ x ∈ Set.Icc a b, Set.EqOn (z x) (w x) (Set.Icc t₀ t₁) :=
    fun x hx t ht' ↦ hzw (x := (x, t)) ⟨hx, ht'⟩
  refine ⟨hβ₀, hβ₁, hab, ht, fun t ht' ↦ (hzx t ht').congr (hslice_x t ht').symm,
    fun x hx ↦ (hzt x hx).congr (hslice_t x hx).symm, C, hC, fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [← spatialSecondDerivOn_congr (hslice_x s₁ hs₁) hx₁,
    ← spatialSecondDerivOn_congr (hslice_x s₁ hs₁) hx₂,
    ← spatialSecondDerivOn_congr (hslice_x s₂ hs₂) hx₁,
    ← timeDerivOn_congr (hslice_t x₁ hx₁) hs₁,
    ← timeDerivOn_congr (hslice_t x₂ hx₂) hs₁,
    ← timeDerivOn_congr (hslice_t x₁ hx₁) hs₂]
  exact hhold x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂

/-- Restricting `[t₀, t₁]` to a nondegenerate subinterval `[t₀', t₁'] ⊆ [t₀, t₁]` preserves
`MemIntervalParabolicHolder21`. -/
theorem mono_time {β a b t₀ t₁ t₀' t₁' : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z)
    (ht₀ : t₀ ≤ t₀') (ht₁ : t₁' ≤ t₁) (ht' : t₀' < t₁') :
    MemIntervalParabolicHolder21 β a b t₀' t₁' z := by
  obtain ⟨hβ₀, hβ₁, hab, _, hzx, hzt, C, hC, hhold⟩ := hz
  have hsub : Set.Icc t₀' t₁' ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc ht₀ ht₁
  refine ⟨hβ₀, hβ₁, hab, ht', fun t ht_mem ↦ hzx t (hsub ht_mem),
    fun x hx ↦ (hzt x hx).mono hsub, C, hC, fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hdt₁ : ∀ x ∈ Set.Icc a b, ∀ s ∈ Set.Icc t₀' t₁',
      timeDerivOn t₀' t₁' z x s = timeDerivOn t₀ t₁ z x s := fun x hx s hs ↦
    timeDerivOn_mono ht₀ ht₁ ht' ((hzt x hx).differentiableOn one_ne_zero s (hsub hs)) hs
  rw [hdt₁ x₁ hx₁ s₁ hs₁, hdt₁ x₂ hx₂ s₁ hs₁, hdt₁ x₁ hx₁ s₂ hs₂]
  exact hhold x₁ hx₁ x₂ hx₂ s₁ (hsub hs₁) s₂ (hsub hs₂)

/-- Constant space-time functions belong to `MemIntervalParabolicHolder21`. -/
theorem const {β a b t₀ t₁ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hab : a < b) (ht : t₀ < t₁)
    (c : ℝ) : MemIntervalParabolicHolder21 β a b t₀ t₁ (fun _ _ ↦ c) := by
  refine ⟨hβ₀, hβ₁, hab, ht, fun _ _ ↦ contDiffOn_const, fun _ _ ↦ contDiffOn_const,
    1, one_pos, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
  simp only [spatialSecondDerivOn_const, timeDerivOn_const (c := fun _ ↦ c), sub_self, abs_zero,
    one_mul]
  exact ⟨Real.rpow_nonneg (abs_nonneg _) _, Real.rpow_nonneg (abs_nonneg _) _,
    Real.rpow_nonneg (abs_nonneg _) _, Real.rpow_nonneg (abs_nonneg _) _⟩

/-- Closure of `MemIntervalParabolicHolder21` under negation. -/
theorem neg {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) :
    MemIntervalParabolicHolder21 β a b t₀ t₁ (fun x t ↦ -z x t) := by
  obtain ⟨hβ₀, hβ₁, hab, ht, hzx, hzt, C, hC, hhold⟩ := hz
  refine ⟨hβ₀, hβ₁, hab, ht, fun t ht' ↦ (hzx t ht').neg, fun x hx ↦ (hzt x hx).neg,
    C, hC, fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hhold x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂
  have hn : ∀ u v : ℝ, |-u - -v| = |u - v| := fun u v ↦ by rw [neg_sub_neg, abs_sub_comm]
  simp only [spatialSecondDerivOn_neg, timeDerivOn_neg, hn]
  exact ⟨h1, h2, h3, h4⟩

/-- Closure of `MemIntervalParabolicHolder21` under addition. -/
theorem add {β a b t₀ t₁ : ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z)
    (hw : MemIntervalParabolicHolder21 β a b t₀ t₁ w) :
    MemIntervalParabolicHolder21 β a b t₀ t₁ (fun x t ↦ z x t + w x t) := by
  obtain ⟨hβ₀, hβ₁, hab, ht, hzx, hzt, Cz, hCz, hhz⟩ := hz
  obtain ⟨_, _, _, _, hwx, hwt, Cw, hCw, hhw⟩ := hw
  refine ⟨hβ₀, hβ₁, hab, ht, fun t ht' ↦ (hzx t ht').add (hwx t ht'),
    fun x hx ↦ (hzt x hx).add (hwt x hx), Cz + Cw, add_pos hCz hCw,
    fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hhz x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hhw x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂
  have hdz : ∀ x ∈ Set.Icc a b, ∀ s ∈ Set.Icc t₀ t₁,
      DifferentiableWithinAt ℝ (z x) (Set.Icc t₀ t₁) s :=
    fun x hx s hs ↦ (hzt x hx).differentiableOn one_ne_zero s hs
  have hdw : ∀ x ∈ Set.Icc a b, ∀ s ∈ Set.Icc t₀ t₁,
      DifferentiableWithinAt ℝ (w x) (Set.Icc t₀ t₁) s :=
    fun x hx s hs ↦ (hwt x hx).differentiableOn one_ne_zero s hs
  have htri : ∀ a₁ b₁ a₂ b₂ R : ℝ, |a₁ - a₂| ≤ Cz * R → |b₁ - b₂| ≤ Cw * R →
      |(a₁ + b₁) - (a₂ + b₂)| ≤ (Cz + Cw) * R := fun a₁ b₁ a₂ b₂ R ha hb ↦ by
    rw [show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (add_mul _ _ _).symm)
  rw [spatialSecondDerivOn_add hab (hzx s₁ hs₁) (hwx s₁ hs₁) hx₁,
    spatialSecondDerivOn_add hab (hzx s₁ hs₁) (hwx s₁ hs₁) hx₂,
    spatialSecondDerivOn_add hab (hzx s₂ hs₂) (hwx s₂ hs₂) hx₁,
    timeDerivOn_add (hdz x₁ hx₁ s₁ hs₁) (hdw x₁ hx₁ s₁ hs₁),
    timeDerivOn_add (hdz x₂ hx₂ s₁ hs₁) (hdw x₂ hx₂ s₁ hs₁),
    timeDerivOn_add (hdz x₁ hx₁ s₂ hs₂) (hdw x₁ hx₁ s₂ hs₂)]
  exact ⟨htri _ _ _ _ _ hz1 hw1, htri _ _ _ _ _ hz2 hw2,
    htri _ _ _ _ _ hz3 hw3, htri _ _ _ _ _ hz4 hw4⟩

/-- Closure of `MemIntervalParabolicHolder21` under subtraction. -/
theorem sub {β a b t₀ t₁ : ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z)
    (hw : MemIntervalParabolicHolder21 β a b t₀ t₁ w) :
    MemIntervalParabolicHolder21 β a b t₀ t₁ (fun x t ↦ z x t - w x t) :=
  (hz.add hw.neg).congr fun _ _ ↦ (sub_eq_add_neg _ _).symm

/-- Closure of `MemIntervalParabolicHolder21` under scalar multiplication. -/
theorem const_mul {β a b t₀ t₁ : ℝ} (c : ℝ) {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) :
    MemIntervalParabolicHolder21 β a b t₀ t₁ (fun x t ↦ c * z x t) := by
  obtain ⟨hβ₀, hβ₁, hab, ht, hzx, hzt, C, hC, hhold⟩ := hz
  refine ⟨hβ₀, hβ₁, hab, ht, fun t ht' ↦ contDiffOn_const.mul (hzx t ht'),
    fun x hx ↦ contDiffOn_const.mul (hzt x hx), (|c| + 1) * C, mul_pos (by positivity) hC,
    fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hhold x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂
  have hscale : ∀ u v R : ℝ, 0 ≤ R → |u - v| ≤ C * R → |c * u - c * v| ≤ (|c| + 1) * C * R :=
    fun u v R hR huv ↦ by
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left huv (abs_nonneg c)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC.le hR)).trans_eq
          (mul_assoc _ _ _).symm)
  simp only [spatialSecondDerivOn_const_mul, timeDerivOn_const_mul]
  exact ⟨hscale _ _ _ (Real.rpow_nonneg (abs_nonneg _) _) h1,
    hscale _ _ _ (Real.rpow_nonneg (abs_nonneg _) _) h2,
    hscale _ _ _ (Real.rpow_nonneg (abs_nonneg _) _) h3,
    hscale _ _ _ (Real.rpow_nonneg (abs_nonneg _) _) h4⟩

/-- Every fixed-time spatial slice of `z ∈ MemIntervalParabolicHolder21 β a b t₀ t₁` belongs to
`MemIntervalC2Holder β a b`. -/
theorem slice_memIntervalC2Holder {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    MemIntervalC2Holder β a b (fun x ↦ z x t) := by
  obtain ⟨hβ₀, hβ₁, hab, _, hzx, _, C, hC, hhold⟩ := hz
  exact ⟨hβ₀, hβ₁, hab, hzx t ht, C, hC, fun x₁ hx₁ x₂ hx₂ ↦ (hhold x₁ hx₁ x₂ hx₂ t ht t ht).1⟩

/-- Joint continuity of `(x, t) ↦ timeDerivOn t₀ t₁ z x t` on `[a, b] × [t₀, t₁]`. -/
theorem continuousOn_timeDerivOn {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) :
    ContinuousOn (fun p : ℝ × ℝ ↦ timeDerivOn t₀ t₁ z p.1 p.2) (Set.Icc a b ×ˢ Set.Icc t₀ t₁) := by
  obtain ⟨hβ₀, _, _, _, _, _, C, hC, hhold⟩ := hz
  exact continuousOn_prod_of_slice_of_holder_snd (K := C) (half_pos hβ₀)
    (fun s hs ↦ continuousOn_of_holder_Icc hβ₀ hC
      fun x₁ hx₁ x₂ hx₂ ↦ (hhold x₁ hx₁ x₂ hx₂ s hs s hs).2.2.1)
    (fun x hx s₁ hs₁ s₂ hs₂ ↦ (hhold x hx x hx s₁ hs₁ s₂ hs₂).2.2.2)

/-- Joint continuity of `(x, t) ↦ spatialSecondDerivOn a b (fun y ↦ z y t) x` on
`[a, b] × [t₀, t₁]`. -/
theorem continuousOn_spatialSecondDerivOn {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) :
    ContinuousOn (fun p : ℝ × ℝ ↦ spatialSecondDerivOn a b (fun x ↦ z x p.2) p.1)
      (Set.Icc a b ×ˢ Set.Icc t₀ t₁) := by
  have hslice : ∀ s ∈ Set.Icc t₀ t₁,
      ContinuousOn (spatialSecondDerivOn a b (fun x ↦ z x s)) (Set.Icc a b) :=
    fun s hs ↦ (hz.slice_memIntervalC2Holder hs).continuousOn_spatialSecondDerivOn
  obtain ⟨hβ₀, _, _, _, _, _, C, _, hhold⟩ := hz
  exact continuousOn_prod_of_slice_of_holder_snd (K := C) (half_pos hβ₀) hslice
    fun x hx s₁ hs₁ s₂ hs₂ ↦ (hhold x hx x hx s₁ hs₁ s₂ hs₂).2.1

/-- Joint continuity of `Function.uncurry z` on `[a, b] × [t₀, t₁]`. -/
theorem continuousOn_uncurry {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) :
    ContinuousOn (Function.uncurry z) (Set.Icc a b ×ˢ Set.Icc t₀ t₁) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hz.continuousOn_timeDerivOn
  let L : ℝ := max M 1
  refine continuousOn_prod_of_slice_of_holder_snd (K := L) (γ := 1) one_pos
    (fun s hs ↦ (hz.slice_memIntervalC2Holder hs).continuousOn) fun x hx s₁ hs₁ s₂ hs₂ ↦ ?_
  have hd : DifferentiableOn ℝ (z x) (Set.Icc t₀ t₁) :=
    (hz.2.2.2.2.2.1 x hx).differentiableOn one_ne_zero
  have hlip := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ (hd τ hτ).hasDerivWithinAt)
    (fun τ hτ ↦ (hM (x, τ) ⟨hx, hτ⟩).trans (le_max_left M 1)) hs₂ hs₁
  simpa only [Real.norm_eq_abs, Real.rpow_one] using hlip

/-- **Landau–Kolmogorov–Krylov temporal Hölder regularity**: for every
`z ∈ MemIntervalParabolicHolder21 β a b t₀ t₁`, the first spatial derivative `spatialDerivOn a b`
is uniformly `((1 + β) / 2)`-Hölder continuous in time across `[a, b] × [t₀, t₁]`. -/
theorem exists_spatialDerivOn_holder_time {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ s₁ ∈ Set.Icc t₀ t₁, ∀ s₂ ∈ Set.Icc t₀ t₁,
      |spatialDerivOn a b (fun y ↦ z y s₁) x - spatialDerivOn a b (fun y ↦ z y s₂) x| ≤
        K * |s₁ - s₂| ^ ((1 + β) / 2) := by
  obtain ⟨hβ₀, _, hab, ht, hzx, hzt, C, hC, hhold⟩ := hz
  let T₀ : ℝ := t₁ - t₀
  have hT₀ : 0 < T₀ := sub_pos.mpr ht
  have hT_sqrt : 0 < T₀ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hT₀ _
  let c₀ : ℝ := (b - a) / (4 * T₀ ^ ((1 : ℝ) / 2))
  have hc₀ : 0 < c₀ := div_pos (sub_pos.mpr hab) (by positivity)
  let M : ℝ := (4 + 2 ^ β) * C + 8 * (1 + 2 ^ β) * C * c₀ ^ 2
  let K : ℝ := M * c₀ ^ β / (2 * c₀)
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, fun x hx s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  let δ : ℝ := |s₁ - s₂|
  rcases eq_or_lt_of_le (abs_nonneg (s₁ - s₂)) with hδ0 | hδ
  · rw [sub_eq_zero.mp (abs_eq_zero.mp hδ0.symm), sub_self, abs_zero]
    exact mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)
  · have hδ_le : δ ≤ T₀ := abs_sub_le_iff.mpr
      ⟨by linarith [hs₁.2, hs₂.1], by linarith [hs₂.2, hs₁.1]⟩
    let h : ℝ := c₀ * δ ^ ((1 : ℝ) / 2)
    have hh_pos : 0 < h := mul_pos hc₀ (Real.rpow_pos_of_pos hδ _)
    have hh_le : h ≤ (b - a) / 4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hδ_le (by norm_num)) hc₀.le).trans_eq
        (by dsimp [c₀]; field_simp [hT_sqrt.ne'])
    let σ : ℝ := if x ≤ (a + b) / 2 then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    let y₁ : ℝ := x + σ * h
    let y₂ : ℝ := x + 2 * σ * h
    have hy₁ : y₁ ∈ Set.Icc a b := by
      dsimp [y₁, σ]; split_ifs with hmid <;> constructor <;> linarith [hx.1, hx.2, hh_le]
    have hy₂ : y₂ ∈ Set.Icc a b := by
      dsimp [y₂, σ]; split_ifs with hmid <;> constructor <;> linarith [hx.1, hx.2, hh_le]
    let g : ℝ → ℝ := fun y ↦ z y s₁ - z y s₂
    have hg_cd : ContDiffOn ℝ 2 g (Set.Icc a b) := (hzx s₁ hs₁).sub (hzx s₂ hs₂)
    have hd₁_eq : spatialDerivOn a b g x =
        spatialDerivOn a b (fun y ↦ z y s₁) x - spatialDerivOn a b (fun y ↦ z y s₂) x :=
      spatialDerivOn_sub ((hzx s₁ hs₁).differentiableOn (by norm_num) x hx)
        ((hzx s₂ hs₂).differentiableOn (by norm_num) x hx)
    have hg_hold : ∀ y ∈ Set.Icc a b,
        |spatialSecondDerivOn a b g y - spatialSecondDerivOn a b g x| ≤
          (2 * C) * |y - x| ^ β := fun y hy ↦ by
      rw [spatialSecondDerivOn_sub hab (hzx s₁ hs₁) (hzx s₂ hs₂) hy,
        spatialSecondDerivOn_sub hab (hzx s₁ hs₁) (hzx s₂ hs₂) hx,
        show (spatialSecondDerivOn a b (fun w ↦ z w s₁) y -
              spatialSecondDerivOn a b (fun w ↦ z w s₂) y) -
            (spatialSecondDerivOn a b (fun w ↦ z w s₁) x -
              spatialSecondDerivOn a b (fun w ↦ z w s₂) x) =
            (spatialSecondDerivOn a b (fun w ↦ z w s₁) y -
                spatialSecondDerivOn a b (fun w ↦ z w s₁) x) -
              (spatialSecondDerivOn a b (fun w ↦ z w s₂) y -
                spatialSecondDerivOn a b (fun w ↦ z w s₂) x) by ring]
      exact (abs_sub _ _).trans ((add_le_add (hhold y hy x hx s₁ hs₁ s₁ hs₁).1
        (hhold y hy x hx s₂ hs₂ s₂ hs₂).1).trans_eq (by ring))
    let r : ℝ → ℝ := fun y ↦ g y - g x - spatialDerivOn a b g x * (y - x) -
      (1 / 2) * spatialSecondDerivOn a b g x * (y - x) ^ 2
    have hr₁ := taylor_remainder_second_order_bound hβ₀ hab (by positivity) hg_cd hx hg_hold hy₁
    have hr₂ := taylor_remainder_second_order_bound hβ₀ hab (by positivity) hg_cd hx hg_hold hy₂
    have hg_inc : ∀ y ∈ Set.Icc a b, |g y - g x| ≤ C * |y - x| ^ β * δ := fun y hy ↦ by
      let φ : ℝ → ℝ := fun τ ↦ z y τ - z x τ
      have hφ_d : ∀ τ ∈ Set.Icc t₀ t₁,
          HasDerivWithinAt φ (timeDerivOn t₀ t₁ z y τ - timeDerivOn t₀ t₁ z x τ)
            (Set.Icc t₀ t₁) τ := fun τ hτ ↦
        (((hzt y hy).differentiableOn one_ne_zero τ hτ).hasDerivWithinAt).sub
          (((hzt x hx).differentiableOn one_ne_zero τ hτ).hasDerivWithinAt)
      have hstep := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_d
        (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact (hhold y hy x hx τ hτ τ hτ).2.2.1) hs₂ hs₁
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, show φ s₁ - φ s₂ = g y - g x by dsimp [φ, g]; ring]
        at hstep
    have hy₁_dist : |y₁ - x| = h := by
      rw [show y₁ - x = σ * h by dsimp [y₁]; ring, abs_mul, hσ_abs, one_mul, abs_of_pos hh_pos]
    have hy₂_dist : |y₂ - x| = 2 * h := by
      rw [show y₂ - x = 2 * (σ * h) by dsimp [y₂]; ring, abs_mul, abs_of_pos two_pos, abs_mul,
        hσ_abs, one_mul, abs_of_pos hh_pos]
    have hh_sq : h ^ 2 = c₀ ^ 2 * δ :=
      (show h ^ 2 = c₀ ^ 2 * (δ ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2)) by dsimp [h]; ring).trans
        (by rw [← Real.rpow_add hδ, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one])
    have h2h_rpow : (2 * h) ^ β = 2 ^ β * h ^ β := Real.mul_rpow two_pos.le hh_pos.le
    have hg₁_b : |g y₁ - g x| ≤ C * h ^ β * δ := by simpa only [hy₁_dist] using hg_inc y₁ hy₁
    have hg₂_b : |g y₂ - g x| ≤ C * 2 ^ β * h ^ β * δ := by
      have hb := hg_inc y₂ hy₂; rw [hy₂_dist, h2h_rpow] at hb; linarith
    have hr₁_b : |r y₁| ≤ 2 * C * c₀ ^ 2 * h ^ β * δ := by rw [hy₁_dist, hh_sq] at hr₁; linarith
    have hr₂_b : |r y₂| ≤ 8 * 2 ^ β * C * c₀ ^ 2 * h ^ β * δ := by
      rw [hy₂_dist, h2h_rpow, show (2 * h) ^ 2 = 4 * h ^ 2 by ring, hh_sq] at hr₂; linarith
    have halg : 2 * σ * h * spatialDerivOn a b g x =
        4 * (g y₁ - g x) - (g y₂ - g x) - 4 * r y₁ + r y₂ := by dsimp [r, y₁, y₂]; ring
    have hlhs_abs : |2 * σ * h * spatialDerivOn a b g x| =
        (2 * h) * |spatialDerivOn a b g x| := by
      rw [show 2 * σ * h * spatialDerivOn a b g x = (2 * h) * σ * spatialDerivOn a b g x by ring,
        abs_mul, abs_mul, abs_of_pos (by positivity), hσ_abs, mul_one]
    have hsum_bound : (2 * h) * |spatialDerivOn a b g x| ≤ M * (h ^ β * δ) := by
      rw [← hlhs_abs, halg]
      have ht₁ := abs_add_le (4 * (g y₁ - g x) - (g y₂ - g x) - 4 * r y₁) (r y₂)
      have ht₂ := abs_sub (4 * (g y₁ - g x) - (g y₂ - g x)) (4 * r y₁)
      have ht₃ := abs_sub (4 * (g y₁ - g x)) (g y₂ - g x)
      have ha₁ : |4 * (g y₁ - g x)| = 4 * |g y₁ - g x| := by simp [abs_mul]
      have ha₂ : |4 * r y₁| = 4 * |r y₁| := by simp [abs_mul]
      have hM_eq : 4 * (C * h ^ β * δ) + C * 2 ^ β * h ^ β * δ +
          4 * (2 * C * c₀ ^ 2 * h ^ β * δ) + 8 * 2 ^ β * C * c₀ ^ 2 * h ^ β * δ =
          M * (h ^ β * δ) := by dsimp [M]; ring
      linarith [hM_eq]
    have hrhs_eq : M * (h ^ β * δ) = (2 * h) * (K * δ ^ ((1 + β) / 2)) := by
      have hh_beta : h ^ β = c₀ ^ β * δ ^ (β / 2) := by
        dsimp [h]
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
          show (1 : ℝ) / 2 * β = β / 2 by ring]
      have hδ_left : δ ^ (β / 2) * δ = δ ^ ((2 + β) / 2) := by
        calc
          δ ^ (β / 2) * δ = δ ^ (β / 2) * δ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = δ ^ (β / 2 + 1) := (Real.rpow_add hδ _ _).symm
          _ = δ ^ ((2 + β) / 2) := by congr 1; ring
      have hδ_right : δ ^ ((1 : ℝ) / 2) * δ ^ ((1 + β) / 2) = δ ^ ((2 + β) / 2) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      calc
        M * (h ^ β * δ) = M * c₀ ^ β * (δ ^ (β / 2) * δ) := by rw [hh_beta]; ring
        _ = M * c₀ ^ β * δ ^ ((2 + β) / 2) := by rw [hδ_left]
        _ = (2 * c₀) * K * (δ ^ ((1 : ℝ) / 2) * δ ^ ((1 + β) / 2)) := by
          rw [hδ_right]; dsimp [K]; field_simp [hc₀.ne']
        _ = (2 * h) * (K * δ ^ ((1 + β) / 2)) := by dsimp [h]; ring
    rw [← hd₁_eq]
    exact le_of_mul_le_mul_left (hsum_bound.trans_eq hrhs_eq) (by positivity : 0 < 2 * h)

/-- Joint continuity of `(x, t) ↦ spatialDerivOn a b (fun y ↦ z y t) x` on
`[a, b] × [t₀, t₁]`. -/
theorem continuousOn_spatialDerivOn {β a b t₀ t₁ : ℝ} {z : ℝ → ℝ → ℝ}
    (hz : MemIntervalParabolicHolder21 β a b t₀ t₁ z) :
    ContinuousOn (fun p : ℝ × ℝ ↦ spatialDerivOn a b (fun y ↦ z y p.2) p.1)
      (Set.Icc a b ×ˢ Set.Icc t₀ t₁) := by
  obtain ⟨K, _, hK⟩ := hz.exists_spatialDerivOn_holder_time
  exact continuousOn_prod_of_slice_of_holder_snd (by linarith [hz.1] : 0 < (1 + β) / 2)
    (fun s hs ↦ (hz.slice_memIntervalC2Holder hs).continuousOn_spatialDerivOn) hK

end MemIntervalParabolicHolder21

/-- Local-in-time parabolic Hölder membership
$\mathscr{H}^{2+\beta, 1+\beta/2}_{\mathrm{loc}}([a, b] \times [0, T))$ for `T : ENNReal` with
`0 < T`: `z` belongs to `MemIntervalParabolicHolder21 β a b 0 S` on every compact horizon
`0 < S` satisfying `ENNReal.ofReal S < T`. -/
def MemLocIntervalParabolicHolder21 (β a b : ℝ) (T : ENNReal) (z : ℝ → ℝ → ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ a < b ∧ 0 < T ∧
    ∀ S : ℝ, 0 < S → ENNReal.ofReal S < T → MemIntervalParabolicHolder21 β a b 0 S z

/-- Definitional unfolding of `MemLocIntervalParabolicHolder21`. -/
theorem memLocIntervalParabolicHolder21_def (β a b : ℝ) (T : ENNReal) (z : ℝ → ℝ → ℝ) :
    MemLocIntervalParabolicHolder21 β a b T z =
      (0 < β ∧ β < 1 ∧ a < b ∧ 0 < T ∧
        ∀ S : ℝ, 0 < S → ENNReal.ofReal S < T →
          MemIntervalParabolicHolder21 β a b 0 S z) := by rfl

@[grind =]
theorem memLocIntervalParabolicHolder21_iff {β a b : ℝ} {T : ENNReal} {z : ℝ → ℝ → ℝ} :
    MemLocIntervalParabolicHolder21 β a b T z ↔
      0 < β ∧ β < 1 ∧ a < b ∧ 0 < T ∧
        ∀ S : ℝ, 0 < S → ENNReal.ofReal S < T →
          MemIntervalParabolicHolder21 β a b 0 S z := by rfl

namespace MemLocIntervalParabolicHolder21

/-- Congruence of `MemLocIntervalParabolicHolder21` under equality on
`[a, b] × {t | 0 ≤ t ∧ ENNReal.ofReal t < T}`. -/
theorem congr {β a b : ℝ} {T : ENNReal} {z w : ℝ → ℝ → ℝ}
    (hz : MemLocIntervalParabolicHolder21 β a b T z)
    (hzw : Set.EqOn (Function.uncurry z) (Function.uncurry w)
      (Set.Icc a b ×ˢ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})) :
    MemLocIntervalParabolicHolder21 β a b T w := by
  obtain ⟨hβ₀, hβ₁, hab, hT, hS⟩ := hz
  refine ⟨hβ₀, hβ₁, hab, hT, fun S hS₀ hST ↦ (hS S hS₀ hST).congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_⟩
  exact hzw (x := (x, t)) ⟨hx, ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hST⟩

/-- Closure of `MemLocIntervalParabolicHolder21` under addition. -/
theorem add {β a b : ℝ} {T : ENNReal} {z w : ℝ → ℝ → ℝ}
    (hz : MemLocIntervalParabolicHolder21 β a b T z)
    (hw : MemLocIntervalParabolicHolder21 β a b T w) :
    MemLocIntervalParabolicHolder21 β a b T (fun x t ↦ z x t + w x t) :=
  ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
    fun S hS₀ hST ↦ (hz.2.2.2.2 S hS₀ hST).add (hw.2.2.2.2 S hS₀ hST)⟩

/-- Closure of `MemLocIntervalParabolicHolder21` under negation. -/
theorem neg {β a b : ℝ} {T : ENNReal} {z : ℝ → ℝ → ℝ}
    (hz : MemLocIntervalParabolicHolder21 β a b T z) :
    MemLocIntervalParabolicHolder21 β a b T (fun x t ↦ -z x t) :=
  ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun S hS₀ hST ↦ (hz.2.2.2.2 S hS₀ hST).neg⟩

/-- Closure of `MemLocIntervalParabolicHolder21` under subtraction. -/
theorem sub {β a b : ℝ} {T : ENNReal} {z w : ℝ → ℝ → ℝ}
    (hz : MemLocIntervalParabolicHolder21 β a b T z)
    (hw : MemLocIntervalParabolicHolder21 β a b T w) :
    MemLocIntervalParabolicHolder21 β a b T (fun x t ↦ z x t - w x t) :=
  ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
    fun S hS₀ hST ↦ (hz.2.2.2.2 S hS₀ hST).sub (hw.2.2.2.2 S hS₀ hST)⟩

/-- Closure of `MemLocIntervalParabolicHolder21` under scalar multiplication. -/
theorem const_mul {β a b : ℝ} {T : ENNReal} (c : ℝ) {z : ℝ → ℝ → ℝ}
    (hz : MemLocIntervalParabolicHolder21 β a b T z) :
    MemLocIntervalParabolicHolder21 β a b T (fun x t ↦ c * z x t) :=
  ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun S hS₀ hST ↦ (hz.2.2.2.2 S hS₀ hST).const_mul c⟩

end MemLocIntervalParabolicHolder21

/-- On the infinite horizon `T = ⊤`, `MemLocIntervalParabolicHolder21 β a b ⊤ z` is equivalent to
parabolic Hölder membership on every nondegenerate bounded closed interval `[0, S]` (`0 < S`). -/
theorem memLocIntervalParabolicHolder21_top_iff_bounded {β a b : ℝ} {z : ℝ → ℝ → ℝ} :
    MemLocIntervalParabolicHolder21 β a b ⊤ z ↔
      ∀ S : ℝ, 0 < S → MemIntervalParabolicHolder21 β a b 0 S z := by
  refine ⟨fun hz S hS ↦ hz.2.2.2.2 S hS ENNReal.ofReal_lt_top, fun h ↦ ?_⟩
  have h1 := h 1 one_pos
  exact ⟨h1.1, h1.2.1, h1.2.2.1, ENNReal.zero_lt_top, fun S hS _ ↦ h S hS⟩

end ParabolicHolder

/-! ### Uniformly elliptic $C^3$ diffusivity potentials -/

section EllipticPotentials

/-- A scalar potential `Ψ : ℝ → ℝ` is `μ`-uniformly elliptic if `Ψ ∈ C^3(ℝ)`, `0 < μ`, and
`μ ≤ deriv Ψ r` for every `r : ℝ`. -/
def IsUniformlyEllipticPotential (μ : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 Ψ ∧ 0 < μ ∧ ∀ r : ℝ, μ ≤ deriv Ψ r

/-- Definitional unfolding of `IsUniformlyEllipticPotential`. -/
theorem isUniformlyEllipticPotential_def (μ : ℝ) (Ψ : ℝ → ℝ) :
    IsUniformlyEllipticPotential μ Ψ = (ContDiff ℝ 3 Ψ ∧ 0 < μ ∧ ∀ r : ℝ, μ ≤ deriv Ψ r) := by rfl

@[grind =]
theorem isUniformlyEllipticPotential_iff {μ : ℝ} {Ψ : ℝ → ℝ} :
    IsUniformlyEllipticPotential μ Ψ ↔ ContDiff ℝ 3 Ψ ∧ 0 < μ ∧ ∀ r : ℝ, μ ≤ deriv Ψ r := by rfl

private lemma monotone_sub_linear_of_isUniformlyEllipticPotential {μ : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsUniformlyEllipticPotential μ Ψ) : Monotone (fun r : ℝ ↦ Ψ r - μ * r) := by
  have hd : Differentiable ℝ Ψ := hΨ.1.differentiable (by norm_num)
  refine monotone_of_deriv_nonneg (hd.sub (differentiable_id.const_mul μ)) fun r ↦ ?_
  have hder : deriv (fun x : ℝ ↦ Ψ x - μ * x) r = deriv Ψ r - μ * 1 :=
    ((hd r).hasDerivAt.sub ((hasDerivAt_id' r).const_mul μ)).deriv
  linarith [hΨ.2.2 r]

/-- Every uniformly elliptic potential is strictly increasing on `ℝ`. -/
theorem IsUniformlyEllipticPotential.strictMono {μ : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsUniformlyEllipticPotential μ Ψ) : StrictMono Ψ :=
  strictMono_of_deriv_pos fun r ↦ lt_of_lt_of_le hΨ.2.1 (hΨ.2.2 r)

/-- Quantitative lower Lipschitz (coercivity) bound `μ * |r₁ - r₂| ≤ |Ψ r₁ - Ψ r₂|`. -/
theorem IsUniformlyEllipticPotential.abs_sub_ge {μ : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsUniformlyEllipticPotential μ Ψ) (r₁ r₂ : ℝ) :
    μ * |r₁ - r₂| ≤ |Ψ r₁ - Ψ r₂| := by
  have hmono := monotone_sub_linear_of_isUniformlyEllipticPotential hΨ
  rcases le_total r₂ r₁ with hle | hle
  · have hstep := hmono hle
    have hd : 0 ≤ r₁ - r₂ := sub_nonneg.mpr hle
    have hP : 0 ≤ Ψ r₁ - Ψ r₂ := by linarith [mul_nonneg hΨ.2.1.le hd]
    rw [abs_of_nonneg hd, abs_of_nonneg hP]; linarith
  · have hstep := hmono hle
    have hd : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hle
    have hP : 0 ≤ Ψ r₂ - Ψ r₁ := by linarith [mul_nonneg hΨ.2.1.le hd]
    rw [abs_sub_comm r₁ r₂, abs_sub_comm (Ψ r₁) (Ψ r₂), abs_of_nonneg hd, abs_of_nonneg hP]
    linarith

/-- Every uniformly elliptic potential is a bijection of `ℝ` onto `ℝ`. -/
theorem IsUniformlyEllipticPotential.bijective {μ : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsUniformlyEllipticPotential μ Ψ) : Function.Bijective Ψ := by
  refine ⟨hΨ.strictMono.injective, fun y ↦ ?_⟩
  have hmono := monotone_sub_linear_of_isUniformlyEllipticPotential hΨ
  have hμ : 0 < μ := hΨ.2.1
  let r₀ : ℝ := (y - Ψ 0) / μ
  let a : ℝ := min 0 r₀
  let b : ℝ := max 0 r₀
  have ha₀ : a ≤ 0 := min_le_left 0 r₀
  have hb₀ : 0 ≤ b := le_max_left 0 r₀
  have ha_val : Ψ a ≤ y := by
    have hstep := hmono ha₀
    have hmul : μ * a ≤ y - Ψ 0 :=
      (mul_le_mul_of_nonneg_left (min_le_right 0 r₀) hμ.le).trans_eq (by dsimp [r₀]; field_simp)
    linarith
  have hb_val : y ≤ Ψ b := by
    have hstep := hmono hb₀
    have hmul : y - Ψ 0 ≤ μ * b :=
      (show y - Ψ 0 = μ * r₀ by dsimp [r₀]; field_simp).trans_le
        (mul_le_mul_of_nonneg_left (le_max_right 0 r₀) hμ.le)
    linarith
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (ha₀.trans hb₀) hΨ.1.continuous.continuousOn
    ⟨ha_val, hb_val⟩
  exact ⟨r, hr⟩

/-- Global inverse function `Ψ⁻¹ : ℝ → ℝ` of a scalar diffusivity potential `Ψ`. -/
def potentialInv (Ψ : ℝ → ℝ) (y : ℝ) : ℝ := Function.invFun Ψ y

/-- Unfolding formula for `potentialInv`. -/
theorem potentialInv_def (Ψ : ℝ → ℝ) (y : ℝ) : potentialInv Ψ y = Function.invFun Ψ y := by rfl

/-- Left-inverse identity `potentialInv Ψ (Ψ r) = r` for uniformly elliptic `Ψ`. -/
theorem potentialInv_apply {μ : ℝ} {Ψ : ℝ → ℝ} (hΨ : IsUniformlyEllipticPotential μ Ψ) (r : ℝ) :
    potentialInv Ψ (Ψ r) = r := Function.leftInverse_invFun hΨ.bijective.1 r

/-- Right-inverse identity `Ψ (potentialInv Ψ y) = y` for uniformly elliptic `Ψ`. -/
theorem apply_potentialInv {μ : ℝ} {Ψ : ℝ → ℝ} (hΨ : IsUniformlyEllipticPotential μ Ψ) (y : ℝ) :
    Ψ (potentialInv Ψ y) = y := Function.rightInverse_invFun hΨ.bijective.2 y

/-- The inverse `potentialInv Ψ` of a uniformly elliptic potential is strictly increasing. -/
theorem strictMono_potentialInv {μ : ℝ} {Ψ : ℝ → ℝ} (hΨ : IsUniformlyEllipticPotential μ Ψ) :
    StrictMono (potentialInv Ψ) := by
  intro y₁ y₂ hy
  by_contra! hle
  have hmono : Ψ (potentialInv Ψ y₂) ≤ Ψ (potentialInv Ψ y₁) := hΨ.strictMono.monotone hle
  rw [apply_potentialInv hΨ, apply_potentialInv hΨ] at hmono
  linarith

private lemma continuous_potentialInv {μ : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsUniformlyEllipticPotential μ Ψ) : Continuous (potentialInv Ψ) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  refine ⟨μ * ε, mul_pos hΨ.2.1 hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hcoerc := hΨ.abs_sub_ge (potentialInv Ψ y) (potentialInv Ψ y₀)
  rw [apply_potentialInv hΨ, apply_potentialInv hΨ] at hcoerc
  exact lt_of_mul_lt_mul_left (hcoerc.trans_lt hy) hΨ.2.1.le

/-- Pointwise inverse-function derivative formula for `potentialInv Ψ`. -/
theorem hasDerivAt_potentialInv {μ : ℝ} {Ψ : ℝ → ℝ} (hΨ : IsUniformlyEllipticPotential μ Ψ)
    (y : ℝ) : HasDerivAt (potentialInv Ψ) ((deriv Ψ (potentialInv Ψ y))⁻¹) y := by
  have hd : HasDerivAt Ψ (deriv Ψ (potentialInv Ψ y)) (potentialInv Ψ y) :=
    (hΨ.1.differentiable (by norm_num) (potentialInv Ψ y)).hasDerivAt
  have hne : deriv Ψ (potentialInv Ψ y) ≠ 0 :=
    (lt_of_lt_of_le hΨ.2.1 (hΨ.2.2 (potentialInv Ψ y))).ne'
  exact HasDerivAt.of_local_left_inverse (continuous_potentialInv hΨ).continuousAt hd hne
    (Eventually.of_forall (apply_potentialInv hΨ))

/-- Global $C^3(\mathbb{R})$ regularity of `potentialInv Ψ` for a uniformly elliptic $C^3$
potential `Ψ`. -/
theorem contDiff_potentialInv {μ : ℝ} {Ψ : ℝ → ℝ} (hΨ : IsUniformlyEllipticPotential μ Ψ) :
    ContDiff ℝ 3 (potentialInv Ψ) := by
  have hdiff : Differentiable ℝ (potentialInv Ψ) :=
    fun y ↦ (hasDerivAt_potentialInv hΨ y).differentiableAt
  have hderiv_eq : deriv (potentialInv Ψ) = fun y ↦ (deriv Ψ (potentialInv Ψ y))⁻¹ := by
    ext y; exact (hasDerivAt_potentialInv hΨ y).deriv
  have hΨ' : ContDiff ℝ 2 (deriv Ψ) := (contDiff_succ_iff_deriv.mp hΨ.1).2.2
  have hne : ∀ y : ℝ, deriv Ψ (potentialInv Ψ y) ≠ 0 :=
    fun y ↦ (lt_of_lt_of_le hΨ.2.1 (hΨ.2.2 (potentialInv Ψ y))).ne'
  have hcont : Continuous (potentialInv Ψ) := continuous_potentialInv hΨ
  have hcd1 : ContDiff ℝ 1 (potentialInv Ψ) := by
    rw [contDiff_one_iff_deriv, hderiv_eq]
    exact ⟨hdiff, (hΨ'.continuous.comp hcont).inv₀ hne⟩
  have hcd2 : ContDiff ℝ 2 (potentialInv Ψ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hderiv_eq]
    exact ⟨hdiff, by simp, ((hΨ'.of_le (by norm_num)).comp hcd1).inv hne⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv, hderiv_eq]
  exact ⟨hdiff, by simp, (hΨ'.comp hcd2).inv hne⟩

/-- Pulling back a function `g ∈ C^{2+β}([a, b])` by `potentialInv Ψ` preserves
`MemIntervalC2Holder β a b`. -/
theorem memIntervalC2Holder_potentialInv_comp {μ β a b : ℝ} {Ψ g : ℝ → ℝ}
    (hΨ : IsUniformlyEllipticPotential μ Ψ) (hg : MemIntervalC2Holder β a b g) :
    MemIntervalC2Holder β a b (fun x ↦ potentialInv Ψ (g x)) :=
  hg.comp_contDiff_three (contDiff_potentialInv hΨ)

end EllipticPotentials

end PaperLib.QuasilinearConormal
