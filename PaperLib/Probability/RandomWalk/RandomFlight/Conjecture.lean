module

public import PaperLib.Probability.RandomWalk.RandomFlight.SphericalShell
public import PaperLib.Probability.RandomWalk.RandomFlight.Convolution

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Three-Dimensional Random Flight Densities and García-Pelayo's Wake Conjecture

This module defines the canonical $c$-collision diameter-projected densities, 3D isotropic and
radial collision densities, and the Poisson collision-expansion density for the three-dimensional
random flight with constant speed $v > 0$ and collision rate $\lambda > 0$, together with
García-Pelayo's open wake-asymptotics conjecture (García-Pelayo 2022,
*Fourier series for the three-dimensional random flight*, Section 8, Eq. (34)).

## Main definitions

- `PaperLib.ProbabilityTheory.flightProjectedDensity`: recursive $c$-collision diameter projection
  $\rho_{\mathrm{proj}, c}(x, t)$ obtained by $(c+1)$-fold space-time convolution of centered
  rectangular kernels of widths $2 v \Delta t_k$.
- `PaperLib.ProbabilityTheory.flightIsotropicDensity`, `PaperLib.ProbabilityTheory.flightDensity`:
  3D isotropic and spatial $c$-collision probability densities recovered via the generalized inverse
  Abel transform.
- `PaperLib.ProbabilityTheory.flightTotalScatteredIsotropic`: total scattered isotropic density
  $\rho_I(r, t) = (e^{\lambda t} - 1)^{-1} \sum_{c=1}^{\infty} \frac{(\lambda t)^c}{c!}
  \rho_{I,c}(r, t)$.
- `PaperLib.ProbabilityTheory.GarciaPelayoWakeConjecture`: canonical `Prop` formulation of
  García-Pelayo's wake conjecture asserting that the single-collision logarithmic divergence
  dominates the scattered wake as $r \to (vt)^-$.

## Main results

- `PaperLib.ProbabilityTheory.flightProjectedDensity_nonneg`,
  `PaperLib.ProbabilityTheory.flightProjectedDensity_even`,
  `PaperLib.ProbabilityTheory.support_flightProjectedDensity_subset`: nonnegativity, spatial
  evenness, and compact support in $[-(v t), v t]$ for `flightProjectedDensity`.
- `PaperLib.ProbabilityTheory.garciaPelayoWakeConjecture_iff_radial`: equivalence between the
  isotropic and radial formulations of `PaperLib.ProbabilityTheory.GarciaPelayoWakeConjecture`.
- `PaperLib.ProbabilityTheory.tendsto_wake_ratio_of_tendsto_atTop`: unconditional asymptotic
  dominance lemma showing that any divergent single-collision contribution dominates any convergent
  remainder in the wake ratio as $r \to (vt)^-$.

## References

- Barry D. Hughes, *Random Walks and Random Environments*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198537885.001.0001`.
- Frank Spitzer, *Principles of Random Walk*, Springer-Verlag, New York, 1964,
  DOI `10.1007/978-1-4684-6257-9`.
- Ricardo García-Pelayo, *Exact solutions for isotropic random flights in odd dimensions*,
  Journal of Mathematical Physics, 2012, DOI `10.1063/1.4750223`.
- Wolfgang Stadje, *The exact probability distribution of a two-dimensional random walk*,
  Journal of Statistical Physics, 1987, DOI `10.1007/bf01010341`.
- Enzo Orsingher and Alessandro De Gregorio, *Random Flights in Higher Spaces*, Journal of
  Theoretical Probability, 2007, DOI `10.1007/s10959-007-0093-y`.
- Alexander D. Kolesnik, *Random Motions at Finite Speed in Higher Dimensions*, Journal of
  Statistical Physics, 2008, DOI `10.1007/s10955-008-9532-0`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Recursive Space-Time Projected and 3D Random-Flight Densities -/

/-- The diameter-projected probability density conditional to `c` collisions at position `x : ℝ`
and time `t : ℝ` for a 3D random flight of speed `v : ℝ`. For `c = 0`, it is the centered
rectangular kernel `centeredRectKernel (2 * v * t) x`; for `c + 1` collisions, it is the simplex
time-average `(c + 1) / t ^ (c + 1) * ∫ s in 0..t, s ^ c * (ρ_{proj,c}(·, s) ⊗ rect(2v(t-s)))(x)`.
Guarded to `0` when `t ≤ 0` for `c ≥ 1`. -/
def flightProjectedDensity : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, v, x, t => centeredRectKernel (2 * v * t) x
  | c + 1, v, x, t =>
      if 0 < t then
        ((c + 1 : ℕ) : ℝ) / t ^ (c + 1) *
          ∫ s in (0 : ℝ)..t,
            s ^ c * realConv (fun y ↦ flightProjectedDensity c v y s)
              (centeredRectKernel (2 * v * (t - s))) x
      else 0

/-- Evaluation of `flightProjectedDensity` at `c = 0`. -/
@[simp]
theorem flightProjectedDensity_zero (v x t : ℝ) :
    flightProjectedDensity 0 v x t = centeredRectKernel (2 * v * t) x := by
  rw [flightProjectedDensity]

/-- Evaluation of `flightProjectedDensity` at `c + 1` for `0 < t`. -/
theorem flightProjectedDensity_succ (c : ℕ) (v x : ℝ) {t : ℝ} (ht : 0 < t) :
    flightProjectedDensity (c + 1) v x t =
      ((c + 1 : ℕ) : ℝ) / t ^ (c + 1) *
        ∫ s in (0 : ℝ)..t,
          s ^ c * realConv (fun y ↦ flightProjectedDensity c v y s)
            (centeredRectKernel (2 * v * (t - s))) x := by
  simp [flightProjectedDensity, ht]

/-- Evaluation of `flightProjectedDensity` at `c + 1` for `t ≤ 0`. -/
@[simp]
theorem flightProjectedDensity_succ_of_nonpos (c : ℕ) (v x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    flightProjectedDensity (c + 1) v x t = 0 := by
  simp [flightProjectedDensity, not_lt.mpr ht]

/-- Nonnegativity of `flightProjectedDensity` for all `c : ℕ` and `v x t : ℝ`. -/
theorem flightProjectedDensity_nonneg (c : ℕ) (v x t : ℝ) :
    0 ≤ flightProjectedDensity c v x t := by
  induction c generalizing x t with
  | zero =>
    rw [flightProjectedDensity_zero]
    exact centeredRectKernel_nonneg (2 * v * t) x
  | succ c ih =>
    by_cases ht : 0 < t
    · rw [flightProjectedDensity_succ c v x ht]
      refine mul_nonneg (by positivity) ?_
      refine intervalIntegral.integral_nonneg ht.le fun s hs ↦ ?_
      refine mul_nonneg (pow_nonneg hs.1 c) ?_
      exact realConv_nonneg (fun y ↦ ih y s)
        (fun z ↦ centeredRectKernel_nonneg (2 * v * (t - s)) z) x
    · rw [flightProjectedDensity_succ_of_nonpos c v x (not_lt.mp ht)]

/-- Spatial evenness `flightProjectedDensity c v (-x) t = flightProjectedDensity c v x t`. -/
theorem flightProjectedDensity_even (c : ℕ) (v x t : ℝ) :
    flightProjectedDensity c v (-x) t = flightProjectedDensity c v x t := by
  induction c generalizing x t with
  | zero =>
    simp only [flightProjectedDensity_zero, centeredRectKernel_even]
  | succ c ih =>
    by_cases ht : 0 < t
    · rw [flightProjectedDensity_succ c v (-x) ht, flightProjectedDensity_succ c v x ht]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [realConv_even_of_even (fun y ↦ ih y s)
        (fun z ↦ centeredRectKernel_even (2 * v * (t - s)) z) x]
    · rw [flightProjectedDensity_succ_of_nonpos c v (-x) (not_lt.mp ht),
        flightProjectedDensity_succ_of_nonpos c v x (not_lt.mp ht)]

/-- Compact support of `flightProjectedDensity c v · t` inside `[-(v * t), v * t]` for
`0 ≤ t`. -/
theorem support_flightProjectedDensity_subset (c : ℕ) (v : ℝ) :
    ∀ {t x : ℝ}, 0 ≤ t → x ∉ Set.Icc (-(v * t)) (v * t) →
      flightProjectedDensity c v x t = 0 := by
  induction c with
  | zero =>
    intro t x _ hx
    rw [flightProjectedDensity_zero]
    by_cases hvt : 0 < v * t
    · have hlt_or_gt : x < -(2 * v * t / 2) ∨ 2 * v * t / 2 < x := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        ring_nf at hx ⊢
        exact hx
      rcases hlt_or_gt with hlt | hgt
      · exact centeredRectKernel_of_lt hlt
      · exact centeredRectKernel_of_gt hgt
    · have hle : 2 * v * t ≤ 0 := by nlinarith
      exact centeredRectKernel_of_nonpos hle x
  | succ c ih =>
    intro t x ht hx
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact flightProjectedDensity_succ_of_nonpos c v x le_rfl
    · rw [flightProjectedDensity_succ c v x ht_pos]
      have hzero : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          s ^ c * realConv (fun y ↦ flightProjectedDensity c v y s)
            (centeredRectKernel (2 * v * (t - s))) x = 0 := by
        intro s hs
        rw [Set.uIcc_of_le ht_pos.le] at hs
        have hsub1 : -(v * s) - 2 * v * (t - s) / 2 = -(v * t) := by ring
        have hsub2 : v * s + 2 * v * (t - s) / 2 = v * t := by ring
        have hx' : x ∉ Set.Icc (-(v * s) - 2 * v * (t - s) / 2)
            (v * s + 2 * v * (t - s) / 2) := by
          rwa [hsub1, hsub2]
        have hconv : realConv (fun y ↦ flightProjectedDensity c v y s)
            (centeredRectKernel (2 * v * (t - s))) x = 0 :=
          support_realConv_centeredRectKernel_subset (a := -(v * s)) (b := v * s)
            (w := 2 * v * (t - s)) (fun y hy ↦ ih hs.1 hy) x hx'
        rw [hconv, mul_zero]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero]

/-- The 3D isotropic conditional probability density `ρ_{I,c}(r, t)` after `c` collisions,
recovered from the diameter-projected density `flightProjectedDensity c v · t` via the generalized
inverse Abel transform `-(1 / (2 * π * r)) * ∂_r ρ_{proj,c}(r, t)`. -/
def flightIsotropicDensity (c : ℕ) (v r t : ℝ) : ℝ :=
  -(1 / (2 * Real.pi * r)) * deriv (fun x ↦ flightProjectedDensity c v x t) r

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.flightIsotropicDensity`. -/
theorem flightIsotropicDensity_def (c : ℕ) (v r t : ℝ) :
    flightIsotropicDensity c v r t =
      -(1 / (2 * Real.pi * r)) * deriv (fun x ↦ flightProjectedDensity c v x t) r := by
  rw [flightIsotropicDensity]

/-- Pointwise evaluation lemma for `PaperLib.ProbabilityTheory.flightIsotropicDensity`. -/
theorem flightIsotropicDensity_apply (c : ℕ) (v r t : ℝ) :
    flightIsotropicDensity c v r t =
      -(1 / (2 * Real.pi * r)) * deriv (fun x ↦ flightProjectedDensity c v x t) r := by
  rw [flightIsotropicDensity]

/-- The 3D spatial conditional probability density `ρ_c(rVec, t) = ρ_{I,c}(‖rVec‖, t)` on
`EuclideanSpace ℝ (Fin 3)` after `c` collisions. -/
def flightDensity (c : ℕ) (v : ℝ) (rVec : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  flightIsotropicDensity c v ‖rVec‖ t

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.flightDensity`. -/
theorem flightDensity_def (c : ℕ) (v : ℝ) (rVec : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    flightDensity c v rVec t = flightIsotropicDensity c v ‖rVec‖ t := by
  rw [flightDensity]

/-- Pointwise evaluation lemma for `PaperLib.ProbabilityTheory.flightDensity`. -/
theorem flightDensity_apply (c : ℕ) (v : ℝ) (rVec : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    flightDensity c v rVec t = flightIsotropicDensity c v ‖rVec‖ t := by
  rw [flightDensity]

/-- The total scattered isotropic probability density
`ρ_I(r, t) = (e^{λ t} - 1)⁻¹ ∑_{c=1}^∞ ((λ t)^c / c!) ρ_{I,c}(r, t)` conditional on at least one
collision. -/
def flightTotalScatteredIsotropic (v lam r t : ℝ) : ℝ :=
  (Real.exp (lam * t) - 1)⁻¹ *
    ∑' c : ℕ, ((lam * t) ^ (c + 1) / ((c + 1).factorial : ℝ)) *
      flightIsotropicDensity (c + 1) v r t

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.flightTotalScatteredIsotropic`. -/
theorem flightTotalScatteredIsotropic_def (v lam r t : ℝ) :
    flightTotalScatteredIsotropic v lam r t =
      (Real.exp (lam * t) - 1)⁻¹ *
        ∑' c : ℕ, ((lam * t) ^ (c + 1) / ((c + 1).factorial : ℝ)) *
          flightIsotropicDensity (c + 1) v r t := by
  rw [flightTotalScatteredIsotropic]

/-! ### 2. García-Pelayo's Wake Conjecture and Radial Equivalence -/

/-- **García-Pelayo's wake conjecture** (García-Pelayo 2022, *Fourier series for the
three-dimensional random flight*, Section 8, Eq. (34)): for every speed
`v > 0`, collision rate `λ > 0`, and time `t > 0`, the single-collision logarithmic divergence
dominates the full scattered density in the wake of the ballistic front `r → (v * t)⁻`, i.e.,
`lim_{r → (v * t)⁻} (λ * t * ρ_{I,1}(r, t)) / ((e^{λ t} - 1) * ρ_I(r, t)) = 1`. -/
def GarciaPelayoWakeConjecture : Prop :=
  ∀ v lam t : ℝ, 0 < v → 0 < lam → 0 < t →
    Filter.Tendsto
      (fun r : ℝ ↦
        (lam * t * flightIsotropicDensity 1 v r t) /
          ((Real.exp (lam * t) - 1) * flightTotalScatteredIsotropic v lam r t))
      (nhdsWithin (v * t) (Set.Iio (v * t))) (nhds 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.GarciaPelayoWakeConjecture`. -/
theorem garciaPelayoWakeConjecture_def :
    GarciaPelayoWakeConjecture ↔
      ∀ v lam t : ℝ, 0 < v → 0 < lam → 0 < t →
        Filter.Tendsto
          (fun r : ℝ ↦
            (lam * t * flightIsotropicDensity 1 v r t) /
              ((Real.exp (lam * t) - 1) * flightTotalScatteredIsotropic v lam r t))
          (nhdsWithin (v * t) (Set.Iio (v * t))) (nhds 1) := by
  rw [GarciaPelayoWakeConjecture]

/-- Characterization of `PaperLib.ProbabilityTheory.GarciaPelayoWakeConjecture`. -/
theorem garciaPelayoWakeConjecture_iff :
    GarciaPelayoWakeConjecture ↔
      ∀ v lam t : ℝ, 0 < v → 0 < lam → 0 < t →
        Filter.Tendsto
          (fun r : ℝ ↦
            (lam * t * flightIsotropicDensity 1 v r t) /
              ((Real.exp (lam * t) - 1) * flightTotalScatteredIsotropic v lam r t))
          (nhdsWithin (v * t) (Set.Iio (v * t))) (nhds 1) := by
  rw [GarciaPelayoWakeConjecture]

/-- On `(0, v * t)`, the radial wake ratio equals the isotropic wake ratio because the spherical
surface factor `4 * π * r ^ 2` is strictly positive and cancels identically. -/
theorem radial_wake_ratio_eventuallyEq {v lam t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    (fun r : ℝ ↦
      (lam * t * radialDensity (fun r' t' ↦ flightIsotropicDensity 1 v r' t') r t) /
        ((Real.exp (lam * t) - 1) *
          radialDensity (fun r' t' ↦ flightTotalScatteredIsotropic v lam r' t') r t))
    =ᶠ[nhdsWithin (v * t) (Set.Iio (v * t))]
    (fun r : ℝ ↦
      (lam * t * flightIsotropicDensity 1 v r t) /
        ((Real.exp (lam * t) - 1) * flightTotalScatteredIsotropic v lam r t)) := by
  have hvt : 0 < v * t := mul_pos hv ht
  have hIoo : Set.Ioo (0 : ℝ) (v * t) ∈ nhdsWithin (v * t) (Set.Iio (v * t)) :=
    Ioo_mem_nhdsLT hvt
  filter_upwards [hIoo] with r hr
  have hr0 : r ≠ 0 := hr.1.ne'
  have h4pi : 4 * Real.pi * r ^ 2 ≠ 0 := by positivity
  simp only [radialDensity_apply]
  rw [show lam * t * (4 * Real.pi * r ^ 2 * flightIsotropicDensity 1 v r t) =
      (4 * Real.pi * r ^ 2) * (lam * t * flightIsotropicDensity 1 v r t) by ring,
    show (Real.exp (lam * t) - 1) *
        (4 * Real.pi * r ^ 2 * flightTotalScatteredIsotropic v lam r t) =
      (4 * Real.pi * r ^ 2) *
        ((Real.exp (lam * t) - 1) * flightTotalScatteredIsotropic v lam r t) by ring,
    mul_div_mul_left _ _ h4pi]

/-- **Isotropic–radial equivalence for García-Pelayo's wake conjecture**: the isotropic limit
`lim_{r → (vt)⁻} (λ t ρ_{I,1}(r, t)) / ((e^{λ t} - 1) ρ_I(r, t)) = 1` holds for all
`v, λ, t > 0` if and only if the radial limit
`lim_{r → (vt)⁻} (λ t ρ_{r,1}(r, t)) / ((e^{λ t} - 1) ρ_r(r, t)) = 1` holds for all
`v, λ, t > 0`. -/
theorem garciaPelayoWakeConjecture_iff_radial :
    GarciaPelayoWakeConjecture ↔
      ∀ v lam t : ℝ, 0 < v → 0 < lam → 0 < t →
        Filter.Tendsto
          (fun r : ℝ ↦
            (lam * t * radialDensity (fun r' t' ↦ flightIsotropicDensity 1 v r' t') r t) /
              ((Real.exp (lam * t) - 1) *
                radialDensity (fun r' t' ↦ flightTotalScatteredIsotropic v lam r' t') r t))
          (nhdsWithin (v * t) (Set.Iio (v * t))) (nhds 1) := by
  rw [garciaPelayoWakeConjecture_iff]
  refine ⟨fun h v lam t hv hlam ht ↦ ?_, fun h v lam t hv hlam ht ↦ ?_⟩
  · exact (h v lam t hv hlam ht).congr' (radial_wake_ratio_eventuallyEq hv ht).symm
  · exact (h v lam t hv hlam ht).congr' (radial_wake_ratio_eventuallyEq hv ht)

/-- **Unconditional asymptotic dominance in the wake**: if `f r → +∞` as `r → x₀⁻` and a
higher-collision remainder `g r` has a finite limit `L` as `r → x₀⁻`, then the normalized ratio
`(a * f r) / (a * f r + g r)` converges to `1` for every `a > 0`. -/
theorem tendsto_wake_ratio_of_tendsto_atTop {f g : ℝ → ℝ} {x₀ a L : ℝ} (ha : 0 < a)
    (hf : Filter.Tendsto f (nhdsWithin x₀ (Set.Iio x₀)) Filter.atTop)
    (hg : Filter.Tendsto g (nhdsWithin x₀ (Set.Iio x₀)) (nhds L)) :
    Filter.Tendsto (fun r : ℝ ↦ (a * f r) / (a * f r + g r))
      (nhdsWithin x₀ (Set.Iio x₀)) (nhds 1) := by
  have haf : Filter.Tendsto (fun r : ℝ ↦ a * f r)
      (nhdsWithin x₀ (Set.Iio x₀)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha hf
  have hdiv : Filter.Tendsto (fun r : ℝ ↦ g r / (a * f r))
      (nhdsWithin x₀ (Set.Iio x₀)) (nhds 0) :=
    hg.div_atTop haf
  have hden : Filter.Tendsto (fun r : ℝ ↦ 1 + g r / (a * f r))
      (nhdsWithin x₀ (Set.Iio x₀)) (nhds (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  have hinv : Filter.Tendsto (fun r : ℝ ↦ (1 + g r / (a * f r))⁻¹)
      (nhdsWithin x₀ (Set.Iio x₀)) (nhds (1 + 0)⁻¹) :=
    hden.inv₀ (by norm_num)
  rw [add_zero, inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [haf.eventually_gt_atTop 0] with r hr
  have hr0 : a * f r ≠ 0 := hr.ne'
  have hfr : f r ≠ 0 := fun h ↦ by simp [h] at hr0
  field_simp [hfr, hr0]

end PaperLib.ProbabilityTheory
