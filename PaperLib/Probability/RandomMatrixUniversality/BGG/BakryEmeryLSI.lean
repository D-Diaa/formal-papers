module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Bakry–Émery Logarithmic Sobolev Inequality via Prékopa–Leindler

Establishes the Bakry–Émery logarithmic Sobolev inequality on any open convex domain
`Ω ⊆ (Fin d → ℝ)` for probability measures `μ = (volume.restrict Ω).withDensity (exp (-V))` with
`c`-strongly convex potential `V` (`c > 0`), via the Bobkov–Ledoux inf-convolution proof built
directly on `TauCeti.hasPrekopaLeindler_volume_pi`.

## Main definitions

* `ProbabilityTheory.IsStronglyConvexOn`: `c`-strong convexity on `Ω ⊆ (Fin d → ℝ)` in the
  Euclidean `ℓ²` metric.
* `ProbabilityTheory.sqGradNorm`: squared Euclidean gradient norm
  `∑ k : Fin d, (fderiv ℝ f x (Pi.single k 1)) ^ 2`.

## Main results

* `ProbabilityTheory.bakry_emery_lsi_exp`: exponential log-Sobolev inequality
  `∫ e^u u dμ - (∫ e^u dμ) log (∫ e^u dμ) ≤ (1 / (2 c)) ∫ e^u ‖∇u‖₂² dμ`.
* `ProbabilityTheory.bakry_emery_lsi_bounded`: standard `f²` log-Sobolev inequality for bounded
  Euclidean-Lipschitz functions differentiable on `Ω`.
* `ProbabilityTheory.bakry_emery_lsi_contDiff`: extension to arbitrary globally `C¹` functions
  `f : (Fin d → ℝ) → ℝ` with finite `L²`, entropy, and Fisher information via radial `C¹` cutoffs.
* Strong-convexity constructors for quadratic potentials, `-log(x_q - x_p)` repulsion, and
  boundary-shifted `-log(x_p - y)` potentials used for `ω`-LSI and conditional `σ_y`-LSI.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Strong convexity and Euclidean gradient norm -/

/-- A potential `V : (Fin d → ℝ) → ℝ` is `c`-strongly convex on `Ω` if along every segment in `Ω`,
`V ((1 - θ) • x + θ • y) ≤ (1 - θ) V x + θ V y - (c / 2) θ (1 - θ) ∑_k (x k - y k)²`. -/
def IsStronglyConvexOn {d : ℕ} (Ω : Set (Fin d → ℝ)) (V : (Fin d → ℝ) → ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ θ ∈ Icc (0 : ℝ) 1,
    V ((1 - θ) • x + θ • y) ≤
      (1 - θ) * V x + θ * V y - (c / 2) * θ * (1 - θ) * ∑ k : Fin d, (x k - y k) ^ 2

/-- Definitional expansion of `ProbabilityTheory.IsStronglyConvexOn`. -/
theorem isStronglyConvexOn_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (V : (Fin d → ℝ) → ℝ) (c : ℝ) :
    IsStronglyConvexOn Ω V c =
      (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ θ ∈ Icc (0 : ℝ) 1,
        V ((1 - θ) • x + θ • y) ≤
          (1 - θ) * V x + θ * V y - (c / 2) * θ * (1 - θ) * ∑ k : Fin d, (x k - y k) ^ 2) := (rfl)

/-- Squared Euclidean gradient norm `∑ k, (∂_k f x)²` on `Fin d → ℝ`. -/
def sqGradNorm {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (fderiv ℝ f x (Pi.single k 1)) ^ 2

/-- Definitional expansion of `ProbabilityTheory.sqGradNorm`. -/
theorem sqGradNorm_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    sqGradNorm f x = ∑ k : Fin d, (fderiv ℝ f x (Pi.single k 1)) ^ 2 := (rfl)

/-- `sqGradNorm f x` is always nonnegative. -/
theorem sqGradNorm_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    0 ≤ sqGradNorm f x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `sqGradNorm` of a constant function is zero. -/
@[simp] theorem sqGradNorm_const {d : ℕ} (a : ℝ) (x : Fin d → ℝ) :
    sqGradNorm (fun _ : Fin d → ℝ ↦ a) x = 0 := by
  simp [sqGradNorm_def]

/-- Sum of strongly convex potentials is strongly convex with summed modulus. -/
theorem IsStronglyConvexOn.add {d : ℕ} {Ω : Set (Fin d → ℝ)} {V₁ V₂ : (Fin d → ℝ) → ℝ}
    {c₁ c₂ : ℝ} (h₁ : IsStronglyConvexOn Ω V₁ c₁) (h₂ : IsStronglyConvexOn Ω V₂ c₂) :
    IsStronglyConvexOn Ω (fun x ↦ V₁ x + V₂ x) (c₁ + c₂) := fun x hx y hy θ hθ ↦ by
  linarith [h₁ x hx y hy θ hθ, h₂ x hx y hy θ hθ]

/-- Adding a constant to a potential preserves strong convexity. -/
theorem IsStronglyConvexOn.add_const {d : ℕ} {Ω : Set (Fin d → ℝ)} {V : (Fin d → ℝ) → ℝ}
    {c a : ℝ} (h : IsStronglyConvexOn Ω V c) :
    IsStronglyConvexOn Ω (fun x ↦ V x + a) c := fun x hx y hy θ hθ ↦ by
  linarith [h x hx y hy θ hθ]

/-- Lowering the strong convexity parameter preserves `IsStronglyConvexOn`. -/
theorem IsStronglyConvexOn.mono {d : ℕ} {Ω : Set (Fin d → ℝ)} {V : (Fin d → ℝ) → ℝ}
    {c₁ c₂ : ℝ} (h : IsStronglyConvexOn Ω V c₂) (hc : c₁ ≤ c₂) :
    IsStronglyConvexOn Ω V c₁ := fun x hx y hy θ hθ ↦ by
  have h1 := h x hx y hy θ hθ
  have hnn : 0 ≤ θ * (1 - θ) * ∑ k : Fin d, (x k - y k) ^ 2 :=
    mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith

/-- Finite sums of strongly convex potentials are strongly convex with summed moduli. -/
theorem isStronglyConvexOn_sum {ι : Type*} {d : ℕ} {s : Finset ι} {Ω : Set (Fin d → ℝ)}
    {V : ι → (Fin d → ℝ) → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, IsStronglyConvexOn Ω (V i) (c i)) :
    IsStronglyConvexOn Ω (fun x ↦ ∑ i ∈ s, V i x) (∑ i ∈ s, c i) := by
  intro x hx y hy θ hθ
  calc ∑ i ∈ s, V i ((1 - θ) • x + θ • y)
      ≤ ∑ i ∈ s, ((1 - θ) * V i x + θ * V i y -
          (c i / 2) * θ * (1 - θ) * ∑ k : Fin d, (x k - y k) ^ 2) :=
        Finset.sum_le_sum fun i hi ↦ h i hi x hx y hy θ hθ
    _ = (1 - θ) * (∑ i ∈ s, V i x) + θ * (∑ i ∈ s, V i y) -
        ((∑ i ∈ s, c i) / 2) * θ * (1 - θ) * ∑ k : Fin d, (x k - y k) ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_div]

/-- A shifted quadratic potential `x ↦ a * ∑_k (x k - γ k)²` (`a ≥ 0`) is `(2 * a)`-strongly
convex on every set `Ω`. -/
theorem isStronglyConvexOn_sum_sq_sub {d : ℕ} (Ω : Set (Fin d → ℝ)) (γ : Fin d → ℝ) {a : ℝ} :
    IsStronglyConvexOn Ω (fun x ↦ a * ∑ k : Fin d, (x k - γ k) ^ 2) (2 * a) := by
  intro x _ y _ θ _
  have hident (k : Fin d) :
      ((1 - θ) * x k + θ * y k - γ k) ^ 2 =
        (1 - θ) * (x k - γ k) ^ 2 + θ * (y k - γ k) ^ 2 - θ * (1 - θ) * (x k - y k) ^ 2 := by
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hident, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring_nf; exact le_rfl

/-- Pairwise logarithmic repulsion `x ↦ -log(x q - x p)` is `0`-strongly convex (convex) on any
set `Ω ⊆ {x | x p < x q}`. -/
theorem isStronglyConvexOn_neg_log_sub {d : ℕ} {Ω : Set (Fin d → ℝ)} {p q : Fin d}
    (hΩ : ∀ x ∈ Ω, x p < x q) :
    IsStronglyConvexOn Ω (fun x ↦ -Real.log (x q - x p)) 0 := by
  intro x hx y hy θ hθ
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (sub_pos.mpr (hΩ x hx)) (sub_pos.mpr (hΩ y hy)) (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hconc ⊢
  have heq : (1 - θ) * x q + θ * y q - ((1 - θ) * x p + θ * y p) =
      (1 - θ) * (x q - x p) + θ * (y q - y p) := by ring
  rw [heq]; linarith

/-- One-dimensional strong convexity of `t ↦ -log(t - r)` on `Ioo a b` when `r ≤ a < b`:
modulus is `(b - r)⁻²`. -/
theorem neg_log_sub_strong_convex_Ioo {a b r : ℝ} (hra : r ≤ a) (hab : a < b)
    {s t θ : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    -Real.log (((1 - θ) * s + θ * t) - r) ≤
      (1 - θ) * (-Real.log (s - r)) + θ * (-Real.log (t - r)) -
        ((b - r) ^ 2)⁻¹ / 2 * θ * (1 - θ) * (s - t) ^ 2 := by
  set c : ℝ := ((b - r) ^ 2)⁻¹
  set g : ℝ → ℝ := fun u ↦ -Real.log (u - r) - (c / 2) * u ^ 2
  have hg1 (u : ℝ) (hu : u ∈ Ioo a b) : HasDerivAt g (-(u - r)⁻¹ - c * u) u := by
    have hpos : u - r ≠ 0 := by linarith [hu.1, hra]
    have h1 := ((hasDerivAt_id u).sub_const r).log hpos
    have h2 : HasDerivAt (fun v : ℝ ↦ (c / 2) * v ^ 2) (c * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (c / 2)).congr_deriv (by ring)
    exact (h1.neg.sub h2).congr_deriv (by simp [one_div])
  have hg2 (u : ℝ) (hu : u ∈ Ioo a b) :
      HasDerivAt (fun v ↦ -(v - r)⁻¹ - c * v) (((u - r) ^ 2)⁻¹ - c) u := by
    have hpos : u - r ≠ 0 := by linarith [hu.1, hra]
    have h1 : HasDerivAt (fun v : ℝ ↦ -(v - r)⁻¹) (((u - r) ^ 2)⁻¹) u :=
      ((((hasDerivAt_id u).sub_const r).inv hpos).neg).congr_deriv (by dsimp only [id]; ring)
    have h2 : HasDerivAt (fun v : ℝ ↦ c * v) c u := by simpa using (hasDerivAt_id u).const_mul c
    exact h1.sub h2
  have hderiv_eq : ∀ u ∈ Ioo a b, deriv g u = -(u - r)⁻¹ - c * u :=
    fun u hu ↦ (hg1 u hu).deriv
  have hconv : ConvexOn ℝ (Ioo a b) g := by
    refine convexOn_of_deriv2_nonneg (convex_Ioo a b) ?_ ?_ ?_ ?_
    · exact fun u hu ↦ (hg1 u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hg1 u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Ioo a b := interior_subset hu
      have hloc : deriv g =ᶠ[nhds u] fun v ↦ -(v - r)⁻¹ - c * v :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds hu', hderiv_eq⟩
      exact ((hg2 u hu').congr_of_eventuallyEq hloc).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Ioo a b := interior_subset hu
      have hloc : deriv g =ᶠ[nhds u] fun v ↦ -(v - r)⁻¹ - c * v :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds hu', hderiv_eq⟩
      change 0 ≤ deriv (deriv g) u
      rw [hloc.deriv_eq, (hg2 u hu').deriv]
      have hinv : c ≤ ((u - r) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos (by linarith [hu'.1, hra])) (by nlinarith [hu'.1, hu'.2, hra])
      linarith
  have hseg := hconv.2 hs ht (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  simp only [g, smul_eq_mul] at hseg
  have hsq_id :
      ((1 - θ) * s + θ * t) ^ 2 = (1 - θ) * s ^ 2 + θ * t ^ 2 - θ * (1 - θ) * (s - t) ^ 2 := by
    ring
  linarith

/-- Symmetric one-dimensional strong convexity of `t ↦ -log(r - t)` on `Ioo a b` when `a < b ≤ r`:
modulus is `(r - a)⁻²`. -/
theorem neg_log_const_sub_strong_convex_Ioo {a b r : ℝ} (hab : a < b) (hbr : b ≤ r)
    {s t θ : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    -Real.log (r - ((1 - θ) * s + θ * t)) ≤
      (1 - θ) * (-Real.log (r - s)) + θ * (-Real.log (r - t)) -
        ((r - a) ^ 2)⁻¹ / 2 * θ * (1 - θ) * (s - t) ^ 2 := by
  have h := neg_log_sub_strong_convex_Ioo (a := -b) (b := -a) (r := -r)
    (by linarith) (by linarith) (s := -s) (t := -t)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ hθ
  have h1 : (1 - θ) * -s + θ * -t - -r = r - ((1 - θ) * s + θ * t) := by ring
  have h2 : -s - -r = r - s ∧ -t - -r = r - t ∧ -a - -r = r - a ∧ (-s - -t) ^ 2 = (s - t) ^ 2 :=
    ⟨by ring, by ring, by ring, by ring⟩
  rwa [h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2] at h

/-! ### Coordinate expansion and measurability of `sqGradNorm` -/

private lemma continuousLinearMap_apply_eq_sum_single {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (v : Fin d → ℝ) : L v = ∑ k : Fin d, v k * L (Pi.single k 1) := by
  have hv : v = ∑ k : Fin d, v k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

private lemma abs_continuousLinearMap_le_sqrt_mul {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (v : Fin d → ℝ) :
    |L v| ≤ Real.sqrt (∑ k : Fin d, (L (Pi.single k 1)) ^ 2) *
      Real.sqrt (∑ k : Fin d, (v k) ^ 2) := by
  rw [continuousLinearMap_apply_eq_sum_single L v]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun k ↦ L (Pi.single k 1)) v
  have hrew : (∑ k : Fin d, v k * L (Pi.single k 1)) ^ 2 =
      (∑ k : Fin d, L (Pi.single k 1) * v k) ^ 2 := by
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [← Real.sqrt_sq_eq_abs, hrew, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

private lemma norm_le_sqrt_sum_sq {d : ℕ} (v : Fin d → ℝ) :
    ‖v‖ ≤ Real.sqrt (∑ k : Fin d, (v k) ^ 2) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro k
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ k))

private lemma sqrt_sum_sq_le_sqrt_card_mul_norm {d : ℕ} (v : Fin d → ℝ) :
    Real.sqrt (∑ k : Fin d, (v k) ^ 2) ≤ Real.sqrt d * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k : Fin d, (v k) ^ 2
      ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v k) 2
    _ = (d : ℝ) * ‖v‖ ^ 2 := by simp

private lemma measurable_indicator_sqGradNorm {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {u : (Fin d → ℝ) → ℝ} (hu_meas : Measurable u) (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x) :
    Measurable (Ω.indicator (sqGradNorm u)) := by
  have hpart (k : Fin d) :
      Measurable (Ω.indicator fun x : Fin d → ℝ ↦ fderiv ℝ u x (Pi.single k 1)) := by
    let g : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦
      Ω.indicator (fun y ↦
        ((n + 1 : ℕ) : ℝ) * (u (y + ((n + 1 : ℕ) : ℝ)⁻¹ • Pi.single k 1) - u y)) x
    have hg_meas (n : ℕ) : Measurable (g n) := by
      refine Measurable.indicator ?_ hΩ.measurableSet
      have hshift : Measurable (fun y : Fin d → ℝ ↦ y + ((n + 1 : ℕ) : ℝ)⁻¹ • Pi.single k 1) :=
        measurable_id.add measurable_const
      exact measurable_const.mul ((hu_meas.comp hshift).sub hu_meas)
    refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp only [g, Set.indicator_of_mem hx]
      have hderiv : HasDerivAt (fun t : ℝ ↦ u (x + t • Pi.single k 1))
          (fderiv ℝ u x (Pi.single k 1)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single k 1) (Pi.single k 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add x
        have hfd : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • Pi.single k 1) := by
          simpa using (hu_diff x hx).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hlin
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv)
      have hseq : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦ ?_)
        · exact tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        · simp [Nat.cast_add_one_ne_zero]
      have ht := hslope.comp hseq
      refine ht.congr fun n ↦ ?_
      simp [inv_inv, smul_eq_mul]
    · simp only [g, Set.indicator_of_notMem hx]
      exact tendsto_const_nhds
  have hrew : Ω.indicator (sqGradNorm u) =
      fun x ↦ ∑ k : Fin d, (Ω.indicator (fun y ↦ fderiv ℝ u y (Pi.single k 1)) x) ^ 2 := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [Set.indicator_of_mem hx, sqGradNorm_def]
    · simp [Set.indicator_of_notMem hx]
  rw [hrew]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hpart k).pow_const 2

private lemma sqGradNorm_le_sq_of_lipschitz {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_open : IsOpen Ω)
    {u : (Fin d → ℝ) → ℝ} (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x) {L : ℝ}
    (hu_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |u x - u y| ≤ L * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2))
    {z : Fin d → ℝ} (hz : z ∈ Ω) : sqGradNorm u z ≤ L ^ 2 := by
  set g : Fin d → ℝ := fun k ↦ fderiv ℝ u z (Pi.single k 1)
  have hg_sq : sqGradNorm u z = ∑ k : Fin d, (g k) ^ 2 := rfl
  rw [hg_sq]
  by_cases h0 : ∑ k : Fin d, (g k) ^ 2 = 0
  · rw [h0]; exact sq_nonneg L
  · have hpos : 0 < ∑ k : Fin d, (g k) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
    have hderiv : HasDerivAt (fun t : ℝ ↦ u (z + t • g)) (∑ k : Fin d, (g k) ^ 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ z + t • g) g 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add z
      have hz0 : (fun t : ℝ ↦ z + t • g) 0 = z := by simp
      have hcomp := (hz0 ▸ (hu_diff z hz).hasFDerivAt).comp_hasDerivAt 0 hlin
      refine hcomp.congr_deriv ?_
      simpa [g, sq] using continuousLinearMap_apply_eq_sum_single (fderiv ℝ u z) g
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
        (.of_forall fun n ↦ by simp [Nat.cast_add_one_ne_zero]))
    have hev_mem : ∀ᶠ n : ℕ in atTop, z + (((n + 1 : ℕ) : ℝ)⁻¹) • g ∈ Ω := by
      have ht0 : Tendsto (fun n : ℕ ↦ z + (((n + 1 : ℕ) : ℝ)⁻¹) • g) atTop (nhds z) := by
        simpa using (tendsto_const_nhds (x := z)).add
          ((tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).smul_const g)
      exact ht0.eventually (hΩ_open.mem_nhds hz)
    have hle_slope : ∀ᶠ n : ℕ in atTop,
        slope (fun t : ℝ ↦ u (z + t • g)) 0 (((n + 1 : ℕ) : ℝ)⁻¹) ≤
          L * Real.sqrt (∑ k : Fin d, (g k) ^ 2) := by
      filter_upwards [hev_mem] with n hn
      set tn : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
      have htn : 0 < tn := by positivity
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      have hlip := hu_lip (z + tn • g) hn z hz
      have hsum : ∑ k : Fin d, ((z + tn • g) k - z k) ^ 2 =
          tn ^ 2 * ∑ k : Fin d, (g k) ^ 2 := by
        simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow,
          ← Finset.mul_sum]
      rw [hsum, Real.sqrt_mul (sq_nonneg tn), Real.sqrt_sq htn.le] at hlip
      exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hlip) htn.le).trans_eq
        (by field_simp [htn.ne'])
    have hbd : ∑ k : Fin d, (g k) ^ 2 ≤ L * Real.sqrt (∑ k : Fin d, (g k) ^ 2) := by
      refine le_of_tendsto ht ?_
      filter_upwards [hle_slope] with n hn
      simpa [Function.comp_def, slope_def_field, div_eq_inv_mul] using hn
    have hsqrt_pos : 0 < Real.sqrt (∑ k : Fin d, (g k) ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : ∑ k : Fin d, (g k) ^ 2 = (Real.sqrt (∑ k : Fin d, (g k) ^ 2)) ^ 2 :=
      (Real.sq_sqrt hpos.le).symm
    have hrt : Real.sqrt (∑ k : Fin d, (g k) ^ 2) ≤ L := by nlinarith
    nlinarith

/-! ### Bobkov–Ledoux inf-convolution proof of the exponential LSI -/

private lemma quad_sup_le {a b r : ℝ} (hb : 0 < b) :
    a * r - b * r ^ 2 ≤ a ^ 2 / (4 * b) := by
  have hsq : 0 ≤ (Real.sqrt b * r - a / (2 * Real.sqrt b)) ^ 2 := sq_nonneg _
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hexp : (Real.sqrt b * r - a / (2 * Real.sqrt b)) ^ 2 =
      b * r ^ 2 - a * r + a ^ 2 / (4 * b) := by
    field_simp [hsb_ne, hb.ne']; rw [hsb]; ring
  linarith

private lemma measurable_sSup_quad_infConv {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_ne : Ω.Nonempty)
    {u : (Fin d → ℝ) → ℝ} {M : ℝ} (hu_bd : ∀ x ∈ Ω, |u x| ≤ M) {α : ℝ} (hα : 0 < α) :
    Measurable fun z : Fin d → ℝ ↦
      sSup ((fun x : Fin d → ℝ ↦ u x - α * ∑ k : Fin d, (x k - z k) ^ 2) '' Ω) := by
  set Q : (Fin d → ℝ) → ℝ := fun z ↦
    sSup ((fun x : Fin d → ℝ ↦ u x - α * ∑ k : Fin d, (x k - z k) ^ 2) '' Ω)
  have hlsc : LowerSemicontinuous Q := by
    intro z a ha
    have hbdd : BddAbove ((fun x : Fin d → ℝ ↦ u x - α * ∑ k : Fin d, (x k - z k) ^ 2) '' Ω) :=
      ⟨M, by
        rintro _ ⟨x, hx, rfl⟩
        have hnn : 0 ≤ α * ∑ k : Fin d, (x k - z k) ^ 2 :=
          mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith [(abs_le.mp (hu_bd x hx)).2]⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup (hΩ_ne.image _) ha
    have hcont : Continuous (fun w : Fin d → ℝ ↦ u x - α * ∑ k : Fin d, (x k - w k) ^ 2) := by
      fun_prop
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hax)] with w hw
    have hbdd_w : BddAbove ((fun y : Fin d → ℝ ↦ u y - α * ∑ k : Fin d, (y k - w k) ^ 2) '' Ω) :=
      ⟨M, by
        rintro _ ⟨y, hy, rfl⟩
        have hnn : 0 ≤ α * ∑ k : Fin d, (y k - w k) ^ 2 :=
          mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith [(abs_le.mp (hu_bd y hy)).2]⟩
    exact lt_of_lt_of_le hw (le_csSup hbdd_w ⟨x, hx, rfl⟩)
  exact hlsc.measurable

private lemma exp_sub_le_mul_exp {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have h (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ M) :
      Real.exp y - Real.exp x ≤ Real.exp M * (y - x) := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope Real.exp hlt
        Real.continuous_exp.continuousOn
        (fun t _ ↦ Real.differentiableAt_exp.differentiableWithinAt)
      rw [Real.deriv_exp] at heq
      have hsub : 0 < y - x := sub_pos.mpr hlt
      have hmul : Real.exp y - Real.exp x = Real.exp c * (y - x) := by
        have := congrArg (· * (y - x)) heq
        field_simp [hsub.ne'] at this
        linarith
      rw [hmul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans hy)) hsub.le
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h b a hba ha

/-- **Exponential Bakry–Émery logarithmic Sobolev inequality**: on an open convex set
`Ω ⊆ (Fin d → ℝ)`, if `μ = (volume.restrict Ω).withDensity (exp (-V))` is a probability measure
with `c`-strongly convex measurable potential `V` (`c > 0`), then every bounded Euclidean-Lipschitz
function `u` differentiable on `Ω` satisfies
`∫ e^u u dμ - (∫ e^u dμ) log (∫ e^u dμ) ≤ (1 / (2 c)) ∫ e^u ‖∇u‖₂² dμ`. -/
theorem bakry_emery_lsi_exp {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {V : (Fin d → ℝ) → ℝ} (hV_meas : Measurable V)
    {c : ℝ} (hc : 0 < c) (hV_sc : IsStronglyConvexOn Ω V c)
    {μ : Measure (Fin d → ℝ)}
    (hμ_eq : μ = (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    [IsProbabilityMeasure μ]
    {u : (Fin d → ℝ) → ℝ} (hu_meas : Measurable u) {M L : ℝ} (hM : 0 ≤ M) (_hL : 0 ≤ L)
    (hu_bd : ∀ x ∈ Ω, |u x| ≤ M)
    (hu_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |u x - u y| ≤ L * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2))
    (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x) :
    ∫ x, Real.exp (u x) * u x ∂μ -
      (∫ x, Real.exp (u x) ∂μ) * Real.log (∫ x, Real.exp (u x) ∂μ) ≤
      (1 / (2 * c)) * ∫ x, Real.exp (u x) * sqGradNorm u x ∂μ := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_ne : Ω.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : μ univ = 0 := by simp [hμ_eq, h]
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  have hae_Ω : ∀ᵐ x ∂μ, x ∈ Ω := by
    rw [ae_iff, hμ_eq, show {a | a ∉ Ω} = Ωᶜ from rfl, withDensity_apply _ hΩ_meas.compl,
      Measure.restrict_restrict hΩ_meas.compl]
    simp
  have hμ_set (g : (Fin d → ℝ) → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ x, g x ∂μ = ∫⁻ x, Ω.indicator (fun y ↦ g y * ENNReal.ofReal (Real.exp (-V y))) x := by
    rw [hμ_eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
      lintegral_indicator hΩ_meas]
    exact lintegral_congr fun a ↦ mul_comm _ _
  set I : ℝ := ∫ x, Real.exp (u x) ∂μ
  have hI_int : Integrable (fun x ↦ Real.exp (u x)) μ :=
    Integrable.of_bound (by fun_prop) (Real.exp M) (by
      filter_upwards [hae_Ω] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (abs_le.mp (hu_bd x hx)).2)
  have hI_pos : 0 < I := by
    have hlo : Real.exp (-M) ≤ I := by
      calc Real.exp (-M) = ∫ _x, Real.exp (-M) ∂μ := by simp
        _ ≤ ∫ x, Real.exp (u x) ∂μ := integral_mono_ae (integrable_const _) hI_int (by
            filter_upwards [hae_Ω] with x hx
            exact Real.exp_le_exp.mpr (abs_le.mp (hu_bd x hx)).1)
    exact lt_of_lt_of_le (Real.exp_pos _) hlo
  -- Step 1: Prékopa–Leindler bound for every `θ ∈ (0, 1)`.
  set Q : ℝ → (Fin d → ℝ) → ℝ := fun θ z ↦
    sSup ((fun x : Fin d → ℝ ↦ u x - (c / (2 * θ)) * ∑ k : Fin d, (x k - z k) ^ 2) '' Ω)
  set R : ℝ → (Fin d → ℝ) → ℝ := fun θ z ↦ (1 - θ) * Q θ z
  have hQ_bdd (θ : ℝ) (hθ : 0 < θ) (z : Fin d → ℝ) :
      BddAbove ((fun x : Fin d → ℝ ↦
        u x - (c / (2 * θ)) * ∑ k : Fin d, (x k - z k) ^ 2) '' Ω) :=
    ⟨M, by
      rintro _ ⟨x, hx, rfl⟩
      have hnn : 0 ≤ (c / (2 * θ)) * ∑ k : Fin d, (x k - z k) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [(abs_le.mp (hu_bd x hx)).2]⟩
  have hQ_ge (θ : ℝ) (hθ : 0 < θ) {z : Fin d → ℝ} (hz : z ∈ Ω) : u z ≤ Q θ z := by
    have hmem : u z ∈ (fun x : Fin d → ℝ ↦
        u x - (c / (2 * θ)) * ∑ k : Fin d, (x k - z k) ^ 2) '' Ω :=
      ⟨z, hz, by simp⟩
    exact le_csSup (hQ_bdd θ hθ z) hmem
  have hQ_le_M (θ : ℝ) (hθ : 0 < θ) (z : Fin d → ℝ) : Q θ z ≤ M :=
    csSup_le (hΩ_ne.image _) fun _ ⟨x, hx, hxe⟩ ↦ by
      rw [← hxe]
      have hnn : 0 ≤ (c / (2 * θ)) * ∑ k : Fin d, (x k - z k) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [(abs_le.mp (hu_bd x hx)).2]
  have hQ_sub_le (θ : ℝ) (hθ : 0 < θ) {z : Fin d → ℝ} (hz : z ∈ Ω) :
      Q θ z - u z ≤ θ * L ^ 2 / (2 * c) := by
    have hle : Q θ z ≤ u z + θ * L ^ 2 / (2 * c) := by
      refine csSup_le (hΩ_ne.image _) fun _ ⟨x, hx, hxe⟩ ↦ ?_
      rw [← hxe]; dsimp only
      set r := Real.sqrt (∑ k : Fin d, (x k - z k) ^ 2)
      have hr2 : r ^ 2 = ∑ k : Fin d, (x k - z k) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [← hr2]
      have hlip : u x - u z ≤ L * r := (le_abs_self _).trans (hu_lip x hx z hz)
      have hq := quad_sup_le (a := L) (b := c / (2 * θ)) (r := r) (by positivity)
      have hrhs : L ^ 2 / (4 * (c / (2 * θ))) = θ * L ^ 2 / (2 * c) := by
        field_simp [hc.ne', hθ.ne']; ring
      rw [hrhs] at hq
      linarith
    linarith
  have hQ_meas (θ : ℝ) (hθ : 0 < θ) : Measurable (Q θ) :=
    measurable_sSup_quad_infConv hΩ_ne hu_bd (by positivity)
  have hR_int (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
      Integrable (fun z ↦ Real.exp (R θ z)) μ := by
    refine Integrable.of_bound
      (Measurable.comp Real.continuous_exp.measurable
        (measurable_const.mul (hQ_meas θ hθ0))).aestronglyMeasurable (Real.exp M) ?_
    filter_upwards [hae_Ω] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hRM : R θ z ≤ M := by
      have h1 : Q θ z ≤ M := hQ_le_M θ hθ0 z
      have h2 : (1 - θ) * M ≤ M := by nlinarith
      dsimp only [R]; nlinarith
    exact Real.exp_le_exp.mpr hRM
  have hPL_real (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
      I ^ (1 - θ) ≤ ∫ z, Real.exp (R θ z) ∂μ := by
    let F : (Fin d → ℝ) → ℝ≥0∞ :=
      Ω.indicator fun x ↦ ENNReal.ofReal (Real.exp (u x - V x))
    let G : (Fin d → ℝ) → ℝ≥0∞ :=
      Ω.indicator fun y ↦ ENNReal.ofReal (Real.exp (-V y))
    let H : (Fin d → ℝ) → ℝ≥0∞ :=
      Ω.indicator fun z ↦ ENNReal.ofReal (Real.exp (R θ z - V z))
    have hF_meas : Measurable F :=
      (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (hu_meas.sub hV_meas))).indicator hΩ_meas
    have hG_meas : Measurable G :=
      (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp hV_meas.neg)).indicator hΩ_meas
    have hH_meas : Measurable H :=
      (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (hQ_meas θ hθ0)).sub hV_meas))).indicator hΩ_meas
    have hpw (x y : Fin d → ℝ) :
        (F x).rpow (1 - θ) * (G y).rpow θ ≤ H ((1 - θ) • x + θ • y) := by
      by_cases hx : x ∈ Ω
      · by_cases hy : y ∈ Ω
        · set z := (1 - θ) • x + θ • y
          have hz : z ∈ Ω := hΩ_conv hx hy (sub_nonneg.mpr hθ1.le) hθ0.le (by ring)
          simp only [F, G, H, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
            Set.indicator_of_mem hz]
          change ENNReal.ofReal (Real.exp (u x - V x)) ^ (1 - θ) *
              ENNReal.ofReal (Real.exp (-V y)) ^ θ ≤ _
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ← Real.exp_mul, ← Real.exp_mul,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hxz (k : Fin d) : (x k - z k) ^ 2 = θ ^ 2 * (x k - y k) ^ 2 := by
            simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hQ_lb : u x - (c / (2 * θ)) * ∑ k : Fin d, (x k - z k) ^ 2 ≤ Q θ z :=
            le_csSup (hQ_bdd θ hθ0 z) ⟨x, hx, rfl⟩
          have hsum_xz : (c / (2 * θ)) * ∑ k : Fin d, (x k - z k) ^ 2 =
              (c / 2) * θ * ∑ k : Fin d, (x k - y k) ^ 2 := by
            simp_rw [hxz, ← Finset.mul_sum]; field_simp [hθ0.ne']
          rw [hsum_xz] at hQ_lb
          have hR_lb : (1 - θ) * u x - (c / 2) * θ * (1 - θ) * ∑ k : Fin d, (x k - y k) ^ 2 ≤
              R θ z := by
            have := mul_le_mul_of_nonneg_left hQ_lb (sub_nonneg.mpr hθ1.le)
            dsimp only [R]; linarith
          have hsc := hV_sc x hx y hy θ ⟨hθ0.le, hθ1.le⟩
          linarith
        · simp [G, Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hθ0]
      · simp [F, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ1)]
    have hPL := (Measure.hasPrekopaLeindler_def _ _).mp
      (TauCeti.hasPrekopaLeindler_volume_pi (Fin d) hθ0.le hθ1.le) hF_meas hG_meas hH_meas hpw
    have hG_int : ∫⁻ y, G y = 1 := by
      have := hμ_set (fun _ ↦ 1) measurable_const
      simp only [one_mul, lintegral_const, measure_univ] at this
      exact this.symm
    have hF_int : ∫⁻ x, F x = ENNReal.ofReal I := by
      have h1 := hμ_set (fun x ↦ ENNReal.ofReal (Real.exp (u x))) (by fun_prop)
      have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (u x)) ∂μ = ENNReal.ofReal I := by
        rw [← ofReal_integral_eq_lintegral_ofReal hI_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      rw [← h2, h1]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ω
      · simp only [F, Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, sub_eq_add_neg]
      · simp [F, Set.indicator_of_notMem hx]
    have hH_int : ∫⁻ z, H z = ENNReal.ofReal (∫ z, Real.exp (R θ z) ∂μ) := by
      have h1 := hμ_set (fun z ↦ ENNReal.ofReal (Real.exp (R θ z)))
        (ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul (hQ_meas θ hθ0))))
      have h2 : ∫⁻ z, ENNReal.ofReal (Real.exp (R θ z)) ∂μ =
          ENNReal.ofReal (∫ z, Real.exp (R θ z) ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hR_int θ hθ0 hθ1)
          (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      rw [← h2, h1]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Ω
      · simp only [H, Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, sub_eq_add_neg]
      · simp [H, Set.indicator_of_notMem hz]
    rw [hF_int, hG_int, hH_int] at hPL
    change (ENNReal.ofReal I) ^ (1 - θ) * (1 : ℝ≥0∞) ^ θ ≤ _ at hPL
    rw [ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_pos hI_pos] at hPL
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp hPL
  -- Step 2: Differentiate at `θ → 0⁺` via DCT on `max (h_n z) (G_lim z)`.
  set θseq : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)⁻¹
  have hθ_pos (n : ℕ) : 0 < θseq n := by dsimp only [θseq]; positivity
  have hθ_lt1 (n : ℕ) : θseq n < 1 := by
    dsimp only [θseq]; rw [inv_lt_one_iff₀]; right; linarith
  have hθ_zero : Tendsto θseq atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  set G_lim : (Fin d → ℝ) → ℝ :=
    fun z ↦ Real.exp (u z) * (sqGradNorm u z / (2 * c) - u z)
  set h_seq : ℕ → (Fin d → ℝ) → ℝ :=
    fun n z ↦ (Real.exp (R (θseq n) z) - Real.exp (u z)) / θseq n
  have hgrad_le_L {z : Fin d → ℝ} (hz : z ∈ Ω) : sqGradNorm u z ≤ L ^ 2 :=
    sqGradNorm_le_sq_of_lipschitz hΩ_open hu_diff hu_lip hz
  -- Pointwise limsup bound: for every `z ∈ Ω`, `max (h_seq n z) (G_lim z) → G_lim z`.
  have hpt_tendsto {z : Fin d → ℝ} (hz : z ∈ Ω) :
      Tendsto (fun n ↦ max (h_seq n z) (G_lim z)) atTop (nhds (G_lim z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgrad_nn : 0 ≤ sqGradNorm u z := sqGradNorm_nonneg u z
    set gn : ℝ := Real.sqrt (sqGradNorm u z)
    have hgn_sq : gn ^ 2 = sqGradNorm u z := Real.sq_sqrt hgrad_nn
    -- Choose `η > 0` small enough that `(gn + η)²/(2c) - gn²/(2c) < ε / (2 exp(u z))`.
    set η : ℝ := min 1 (ε * c / (4 * Real.exp (u z) * (gn + 1)))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hquad_err : Real.exp (u z) * (((gn + η) ^ 2 - gn ^ 2) / (2 * c)) ≤ ε / 2 := by
      have h1 : (gn + η) ^ 2 - gn ^ 2 ≤ η * (2 * gn + 1) := by nlinarith
      have h2 : η * (2 * gn + 1) ≤ ε * c / (2 * Real.exp (u z)) := by
        have hη2 : η ≤ ε * c / (4 * Real.exp (u z) * (gn + 1)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hη2 (by positivity : 0 ≤ 2 * gn + 1)
        refine hmul.trans ?_
        have hfrac : (2 * gn + 1) / (4 * (gn + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc ε * c / (4 * Real.exp (u z) * (gn + 1)) * (2 * gn + 1)
            = (ε * c / Real.exp (u z)) * ((2 * gn + 1) / (4 * (gn + 1))) := by
              field_simp [(Real.exp_pos _).ne', (by positivity : (0 : ℝ) < gn + 1).ne']
          _ ≤ (ε * c / Real.exp (u z)) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = ε * c / (2 * Real.exp (u z)) := by ring
      have h3 : ((gn + η) ^ 2 - gn ^ 2) / (2 * c) ≤ ε / (4 * Real.exp (u z)) := by
        rw [div_le_iff₀ (by positivity)]
        calc (gn + η) ^ 2 - gn ^ 2 ≤ ε * c / (2 * Real.exp (u z)) := h1.trans h2
          _ = ε / (4 * Real.exp (u z)) * (2 * c) := by
              field_simp [hc.ne', (Real.exp_pos _).ne']; ring
      calc Real.exp (u z) * (((gn + η) ^ 2 - gn ^ 2) / (2 * c))
          ≤ Real.exp (u z) * (ε / (4 * Real.exp (u z))) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = ε / 4 := by field_simp [(Real.exp_pos _).ne']
        _ ≤ ε / 2 := by linarith
    -- Use `HasFDerivAt` of `u` at `z` to get `δ > 0`.
    have hfderiv := (hu_diff z hz).hasFDerivAt
    have hlittle := Asymptotics.isLittleO_iff.mp hfderiv.isLittleO hη_pos
    rw [Metric.eventually_nhds_iff] at hlittle
    obtain ⟨δ, hδ_pos, hδ_bd⟩ := hlittle
    set A : ℝ := (gn + η) ^ 2 / (2 * c) - u z
    have hQ_small : ∀ᶠ n : ℕ in atTop, R (θseq n) z - u z ≤ θseq n * A := by
      have hsmall : ∀ᶠ n : ℕ in atTop, θseq n ≤ c * δ ^ 2 / (4 * M + 1) :=
        hθ_zero.eventually (Iic_mem_nhds (by positivity))
      filter_upwards [hsmall] with n hn
      have hθ := hθ_pos n
      have hQ_ub : Q (θseq n) z - u z ≤ θseq n * (gn + η) ^ 2 / (2 * c) := by
        have hle : Q (θseq n) z ≤ u z + θseq n * (gn + η) ^ 2 / (2 * c) := by
          refine csSup_le (hΩ_ne.image _) fun _ ⟨x, hx, hxe⟩ ↦ ?_
          rw [← hxe]; dsimp only
          set r := Real.sqrt (∑ k : Fin d, (x k - z k) ^ 2)
          have hr2 : r ^ 2 = ∑ k : Fin d, (x k - z k) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          rw [← hr2]
          by_cases hxr : r < δ
          · have hdist : dist x z < δ := lt_of_le_of_lt
              (by simpa [dist_eq_norm] using norm_le_sqrt_sum_sq (x - z)) hxr
            have ho := hδ_bd hdist
            have hlin := abs_continuousLinearMap_le_sqrt_mul (fderiv ℝ u z) (x - z)
            have hrem : u x - u z ≤ (gn + η) * r := by
              have h1 : |u x - u z - fderiv ℝ u z (x - z)| ≤ η * ‖x - z‖ := by
                simpa [Real.norm_eq_abs] using ho
              have h2 : ‖x - z‖ ≤ r := norm_le_sqrt_sum_sq (x - z)
              have h3 : fderiv ℝ u z (x - z) ≤ gn * r := (le_abs_self _).trans hlin
              have h4 : u x - u z - fderiv ℝ u z (x - z) ≤ η * r :=
                ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_left h2 hη_pos.le)
              linarith
            have hq := quad_sup_le (a := gn + η) (b := c / (2 * θseq n)) (r := r) (by positivity)
            have hrhs : (gn + η) ^ 2 / (4 * (c / (2 * θseq n))) =
                θseq n * (gn + η) ^ 2 / (2 * c) := by
              field_simp [hc.ne', hθ.ne']; ring
            rw [hrhs] at hq
            linarith
          · have hδ_le : δ ≤ r := not_lt.mp hxr
            have h2M : u x - u z ≤ 2 * M := by
              linarith [(abs_le.mp (hu_bd x hx)).2, (abs_le.mp (hu_bd z hz)).1]
            have hquad_big : 2 * M ≤ (c / (2 * θseq n)) * r ^ 2 := by
              have hδ2 : δ ^ 2 ≤ r ^ 2 := by nlinarith
              have h1 : (4 * M + 1) * θseq n ≤ c * δ ^ 2 := by
                rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M + 1), mul_comm] at hn
              have h2 : 2 * M * (2 * θseq n) ≤ c * r ^ 2 := by nlinarith
              rwa [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * θseq n)]
            have hnn : 0 ≤ θseq n * (gn + η) ^ 2 / (2 * c) := by positivity
            linarith
        linarith
      have hQ_ge_u : u z ≤ Q (θseq n) z := hQ_ge (θseq n) hθ hz
      have hR_eq : R (θseq n) z - u z = (Q (θseq n) z - u z) - θseq n * Q (θseq n) z := by
        dsimp only [R]; ring
      rw [hR_eq]
      have : θseq n * A = θseq n * (gn + η) ^ 2 / (2 * c) - θseq n * u z := by dsimp only [A]; ring
      nlinarith
    have hdiff_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (u z + t * A)) (Real.exp (u z) * A) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ u z + t * A) A 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const A).const_add (u z)
      simpa [mul_comm] using h1.exp
    have hslope_exp := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff_exp).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero
        (.of_forall fun n ↦ (hθ_pos n).ne'))
    have hexp_ev : ∀ᶠ n : ℕ in atTop,
        (Real.exp (u z + θseq n * A) - Real.exp (u z)) / θseq n <
          Real.exp (u z) * A + ε / 2 := by
      have h1 := hslope_exp.eventually (Iio_mem_nhds (by linarith : Real.exp (u z) * A <
        Real.exp (u z) * A + ε / 2))
      filter_upwards [h1] with n hn
      simpa [Function.comp_def, slope_def_field, div_eq_inv_mul] using hn
    have hcomb : ∀ᶠ n : ℕ in atTop, dist (max (h_seq n z) (G_lim z)) (G_lim z) < ε := by
      filter_upwards [hQ_small, hexp_ev] with n hq hex
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
      have hh_le : h_seq n z ≤ (Real.exp (u z + θseq n * A) - Real.exp (u z)) / θseq n := by
        dsimp only [h_seq]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _) (hθ_pos n).le
      have hG_diff : Real.exp (u z) * A - G_lim z =
          Real.exp (u z) * (((gn + η) ^ 2 - gn ^ 2) / (2 * c)) := by
        dsimp only [A, G_lim]; rw [← hgn_sq]; ring
      have hlt : h_seq n z - G_lim z < ε := by linarith
      rw [sub_lt_iff_lt_add]
      exact max_lt (by linarith) (by linarith)
    exact Filter.eventually_atTop.mp hcomb
  -- Uniform domination bound for DCT
  set C_dom : ℝ := Real.exp M * (L ^ 2 / (2 * c) + M)
  have hCdom_nn : 0 ≤ C_dom := by positivity
  have hG_dom (z : Fin d → ℝ) (hz : z ∈ Ω) : |G_lim z| ≤ C_dom := by
    dsimp only [G_lim, C_dom]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (u z) ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp (hu_bd z hz)).2
    have h2 : |sqGradNorm u z / (2 * c) - u z| ≤ L ^ 2 / (2 * c) + M := by
      refine (abs_sub _ _).trans (add_le_add ?_ (hu_bd z hz))
      rw [abs_of_nonneg (div_nonneg (sqGradNorm_nonneg u z) (by positivity))]
      exact div_le_div_of_nonneg_right (hgrad_le_L hz) (by positivity)
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos M).le
  have hh_dom (n : ℕ) (z : Fin d → ℝ) (hz : z ∈ Ω) : |h_seq n z| ≤ C_dom := by
    have hθ0 := hθ_pos n; have hθ1 := hθ_lt1 n
    dsimp only [h_seq, C_dom]
    rw [abs_div, abs_of_pos hθ0, div_le_iff₀ hθ0]
    have hRM : R (θseq n) z ≤ M := by
      have h1 := hQ_le_M (θseq n) hθ0 z
      dsimp only [R]; nlinarith
    have huM : u z ≤ M := (abs_le.mp (hu_bd z hz)).2
    have h1 := exp_sub_le_mul_exp hRM huM
    have h2 : |R (θseq n) z - u z| ≤ θseq n * (L ^ 2 / (2 * c) + M) := by
      have hrew : R (θseq n) z - u z =
          (Q (θseq n) z - u z) - θseq n * Q (θseq n) z := by dsimp only [R]; ring
      rw [hrew]
      have ha : |Q (θseq n) z - u z| ≤ θseq n * L ^ 2 / (2 * c) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hQ_ge (θseq n) hθ0 hz))]
        exact hQ_sub_le (θseq n) hθ0 hz
      have hb : |Q (θseq n) z| ≤ M :=
        abs_le.mpr ⟨(abs_le.mp (hu_bd z hz)).1.trans (hQ_ge (θseq n) hθ0 hz),
          hQ_le_M (θseq n) hθ0 z⟩
      have hc' : |θseq n * Q (θseq n) z| ≤ θseq n * M := by
        rw [abs_mul, abs_of_pos hθ0]; exact mul_le_mul_of_nonneg_left hb hθ0.le
      have htri := (abs_sub _ _).trans (add_le_add ha hc')
      have heq : θseq n * L ^ 2 / (2 * c) + θseq n * M = θseq n * (L ^ 2 / (2 * c) + M) := by ring
      linarith
    calc |Real.exp (R (θseq n) z) - Real.exp (u z)|
        ≤ Real.exp M * |R (θseq n) z - u z| := h1
      _ ≤ Real.exp M * (θseq n * (L ^ 2 / (2 * c) + M)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos M).le
      _ = Real.exp M * (L ^ 2 / (2 * c) + M) * θseq n := by ring
  have hsq_aesm : AEStronglyMeasurable (sqGradNorm u) μ := by
    refine (measurable_indicator_sqGradNorm hΩ_open hu_meas hu_diff).aestronglyMeasurable.congr ?_
    filter_upwards [hae_Ω] with x hx
    simp [Set.indicator_of_mem hx]
  have hsq_div_aesm : AEStronglyMeasurable (fun z ↦ sqGradNorm u z / (2 * c)) μ := by
    simpa [div_eq_mul_inv] using hsq_aesm.mul_const (2 * c)⁻¹
  have hG_aesm : AEStronglyMeasurable G_lim μ :=
    (Real.continuous_exp.measurable.comp hu_meas).aestronglyMeasurable.mul
      (hsq_div_aesm.sub hu_meas.aestronglyMeasurable)
  have hmax_aesm (n : ℕ) : AEStronglyMeasurable (fun z ↦ max (h_seq n z) (G_lim z)) μ := by
    have hh_meas : Measurable (h_seq n) :=
      ((Real.continuous_exp.measurable.comp
          (measurable_const.mul (hQ_meas (θseq n) (hθ_pos n)))).sub
        (Real.continuous_exp.measurable.comp hu_meas)).div_const (θseq n)
    exact hh_meas.aestronglyMeasurable.sup hG_aesm
  have hDCT : Tendsto (fun n ↦ ∫ z, max (h_seq n z) (G_lim z) ∂μ) atTop
      (nhds (∫ z, G_lim z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_dom) hmax_aesm (integrable_const _)
      (fun n ↦ ?_) ?_
    · filter_upwards [hae_Ω] with z hz
      rw [Real.norm_eq_abs, abs_le]
      have h1 := abs_le.mp (hh_dom n z hz)
      have h2 := abs_le.mp (hG_dom z hz)
      exact ⟨h2.1.trans (le_max_right _ _), max_le h1.2 h2.2⟩
    · filter_upwards [hae_Ω] with z hz
      exact hpt_tendsto hz
  -- LHS limit: `(I^(1 - θ_n) - I) / θ_n → -I * log I`
  have hLHS_tendsto : Tendsto (fun n ↦ (I ^ (1 - θseq n) - I) / θseq n) atTop
      (nhds (-I * Real.log I)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ I ^ (1 - t)) (-I * Real.log I) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by norm_num)
      have h2 := HasDerivAt.const_rpow hI_pos h1
      exact h2.congr_deriv (by simp; ring)
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero
        (.of_forall fun n ↦ (hθ_pos n).ne'))
    refine hslope.congr fun n ↦ ?_
    simp [div_eq_inv_mul]
  have hstep (n : ℕ) :
      (I ^ (1 - θseq n) - I) / θseq n ≤ ∫ z, max (h_seq n z) (G_lim z) ∂μ := by
    have hθ0 := hθ_pos n; have hθ1 := hθ_lt1 n
    have h1 := hPL_real (θseq n) hθ0 hθ1
    have h2 : (I ^ (1 - θseq n) - I) / θseq n ≤ ∫ z, h_seq n z ∂μ := by
      have hsub : (∫ z, Real.exp (R (θseq n) z) ∂μ) - I =
          ∫ z, (Real.exp (R (θseq n) z) - Real.exp (u z)) ∂μ :=
        (integral_sub (hR_int (θseq n) hθ0 hθ1) hI_int).symm
      rw [div_le_iff₀ hθ0]
      have hmul : (∫ z, h_seq n z ∂μ) * θseq n =
          ∫ z, (Real.exp (R (θseq n) z) - Real.exp (u z)) ∂μ := by
        simp only [h_seq, integral_div, div_mul_cancel₀ _ hθ0.ne']
      linarith
    have hint_h : Integrable (h_seq n) μ :=
      ((hR_int (θseq n) hθ0 hθ1).sub hI_int).div_const (θseq n)
    have hint_max : Integrable (fun z ↦ max (h_seq n z) (G_lim z)) μ :=
      Integrable.of_bound (hmax_aesm n) C_dom (by
        filter_upwards [hae_Ω] with z hz
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(abs_le.mp (hG_dom z hz)).1.trans (le_max_right _ _),
          max_le (abs_le.mp (hh_dom n z hz)).2 (abs_le.mp (hG_dom z hz)).2⟩)
    exact h2.trans (integral_mono hint_h hint_max fun z ↦ le_max_left _ _)
  have hlim_le : -I * Real.log I ≤ ∫ z, G_lim z ∂μ :=
    le_of_tendsto_of_tendsto hLHS_tendsto hDCT (.of_forall hstep)
  have hint_eu : Integrable (fun z ↦ Real.exp (u z) * u z) μ :=
    Integrable.of_bound (by fun_prop) (Real.exp M * M) (by
      filter_upwards [hae_Ω] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hu_bd z hz)).2) (hu_bd z hz)
        (abs_nonneg _) (Real.exp_pos M).le)
  have hint_egrad : Integrable (fun z ↦ Real.exp (u z) * (sqGradNorm u z / (2 * c))) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp hu_meas).aestronglyMeasurable.mul hsq_div_aesm)
      (Real.exp M * (L ^ 2 / (2 * c))) (by
        filter_upwards [hae_Ω] with z hz
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (sqGradNorm_nonneg u z) (by positivity)))]
        exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hu_bd z hz)).2)
          (div_le_div_of_nonneg_right (hgrad_le_L hz) (by positivity))
          (div_nonneg (sqGradNorm_nonneg u z) (by positivity)) (Real.exp_pos M).le)
  have hG_split : ∫ z, G_lim z ∂μ =
      (1 / (2 * c)) * (∫ z, Real.exp (u z) * sqGradNorm u z ∂μ) -
      ∫ z, Real.exp (u z) * u z ∂μ := by
    have hrew : G_lim = fun z ↦ Real.exp (u z) * (sqGradNorm u z / (2 * c)) -
        Real.exp (u z) * u z := funext fun z ↦ by dsimp only [G_lim]; ring
    rw [hrew, integral_sub hint_egrad hint_eu]
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by ring)
  rw [hG_split] at hlim_le
  linarith

/-! ### Standard `f²` Bakry–Émery LSI for bounded Lipschitz and `C¹` functions -/

private lemma abs_mul_log_le_of_nonneg_le {t M : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) :
    |t * Real.log t| ≤ max 1 (M * |Real.log M|) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    by_cases h1 : t ≤ 1
    · have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0 h1
      have hneg : 0 ≤ -Real.log t := by linarith
      have hbound : t * (-Real.log t) ≤ 1 := by
        have hinv : Real.log t⁻¹ ≤ t⁻¹ :=
          (Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)).trans (by linarith)
        rw [Real.log_inv] at hinv
        have := mul_le_mul_of_nonneg_left hinv ht_pos.le
        rwa [mul_inv_cancel₀ ht_pos.ne'] at this
      rw [abs_mul, abs_of_pos ht_pos, abs_of_nonpos hlog]
      exact hbound.trans (le_max_left _ _)
    · have ht1 : 1 < t := not_le.mp h1
      have hM1 : 1 ≤ M := ht1.le.trans htM
      have hlog_pos : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hlogM_pos : 0 ≤ Real.log M := Real.log_nonneg hM1
      rw [abs_of_nonneg (mul_nonneg ht_pos.le hlog_pos), abs_of_nonneg hlogM_pos]
      exact (mul_le_mul htM (Real.log_le_log ht_pos htM) hlog_pos (by linarith)).trans
        (le_max_right _ _)

/-- **Bakry–Émery logarithmic Sobolev inequality for bounded Lipschitz functions**:
`∫ f² log(f²) dμ - (∫ f² dμ) log(∫ f² dμ) ≤ (2 / c) ∫ ‖∇f‖₂² dμ`. -/
theorem bakry_emery_lsi_bounded {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {V : (Fin d → ℝ) → ℝ} (hV_meas : Measurable V)
    {c : ℝ} (hc : 0 < c) (hV_sc : IsStronglyConvexOn Ω V c)
    {μ : Measure (Fin d → ℝ)}
    (hμ_eq : μ = (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf_bd : ∀ x ∈ Ω, |f x| ≤ M)
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2))
    (hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x) :
    ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ -
      (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) ≤
      (2 / c) * ∫ x, sqGradNorm f x ∂μ := by
  have hae_Ω : ∀ᵐ x ∂μ, x ∈ Ω := by
    rw [ae_iff, hμ_eq, show {a | a ∉ Ω} = Ωᶜ from rfl,
      withDensity_apply _ hΩ_open.measurableSet.compl,
      Measure.restrict_restrict hΩ_open.measurableSet.compl]
    simp
  set ε : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_le1 (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith)
  have hε_zero : Tendsto ε atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq_aesm : AEStronglyMeasurable (sqGradNorm f) μ := by
    refine (measurable_indicator_sqGradNorm hΩ_open hf_meas hf_diff).aestronglyMeasurable.congr ?_
    filter_upwards [hae_Ω] with x hx; simp [Set.indicator_of_mem hx]
  have hf2_int : Integrable (fun x ↦ f x ^ 2) μ :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hae_Ω] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd x hx) 2)
  have hstep (n : ℕ) :
      ∫ x, (f x ^ 2 + ε n) * Real.log (f x ^ 2 + ε n) ∂μ -
        ((∫ x, f x ^ 2 ∂μ) + ε n) * Real.log ((∫ x, f x ^ 2 ∂μ) + ε n) ≤
        (2 / c) * ∫ x, sqGradNorm f x ∂μ := by
    set u : (Fin d → ℝ) → ℝ := fun x ↦ Real.log (f x ^ 2 + ε n)
    have hu_meas : Measurable u :=
      Real.measurable_log.comp ((hf_meas.pow_const 2).add measurable_const)
    set Mu : ℝ := max |Real.log (ε n)| |Real.log (M ^ 2 + ε n)|
    have hMu_nn : 0 ≤ Mu := le_trans (abs_nonneg _) (le_max_left _ _)
    have hu_bd (x : Fin d → ℝ) (hx : x ∈ Ω) : |u x| ≤ Mu := by
      have h1 : ε n ≤ f x ^ 2 + ε n := by linarith [sq_nonneg (f x)]
      have h2 : f x ^ 2 + ε n ≤ M ^ 2 + ε n := by
        have := pow_le_pow_left₀ (abs_nonneg (f x)) (hf_bd x hx) 2
        rw [sq_abs] at this; linarith
      have hlo : Real.log (ε n) ≤ u x := Real.log_le_log (hε_pos n) h1
      have hhi : u x ≤ Real.log (M ^ 2 + ε n) := Real.log_le_log (by positivity) h2
      rw [abs_le]
      exact ⟨by
          linarith [neg_abs_le (Real.log (ε n)),
            le_max_left |Real.log (ε n)| |Real.log (M ^ 2 + ε n)|],
        by
          linarith [le_abs_self (Real.log (M ^ 2 + ε n)),
            le_max_right |Real.log (ε n)| |Real.log (M ^ 2 + ε n)|]⟩
    set Lu : ℝ := 2 * M * L / ε n
    have hu_lip (x : Fin d → ℝ) (hx : x ∈ Ω) (y : Fin d → ℝ) (hy : y ∈ Ω) :
        |u x - u y| ≤ Lu * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2) := by
      set a := f x ^ 2 + ε n; set b := f y ^ 2 + ε n
      have ha : ε n ≤ a := by linarith [sq_nonneg (f x)]
      have hb : ε n ≤ b := by linarith [sq_nonneg (f y)]
      have hlog_lip : |Real.log a - Real.log b| ≤ |a - b| / ε n := by
        have h1 (p q : ℝ) (hp : ε n ≤ p) (hpq : p ≤ q) :
            Real.log q - Real.log p ≤ (q - p) / ε n := by
          have hp_pos : 0 < p := lt_of_lt_of_le (hε_pos n) hp
          rw [← Real.log_div (lt_of_lt_of_le hp_pos hpq).ne' hp_pos.ne']
          calc Real.log (q / p)
              ≤ q / p - 1 :=
                Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hp_pos hpq) hp_pos)
            _ = (q - p) / p := by field_simp [hp_pos.ne']
            _ ≤ (q - p) / ε n := div_le_div_of_nonneg_left (sub_nonneg.mpr hpq) (hε_pos n) hp
        rcases le_total a b with hab | hba
        · have hlog_le := Real.log_le_log (lt_of_lt_of_le (hε_pos n) ha) hab
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlog_le),
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
          exact h1 a b ha hab
        · have hlog_le := Real.log_le_log (lt_of_lt_of_le (hε_pos n) hb) hba
          rw [abs_of_nonneg (sub_nonneg.mpr hlog_le),
            abs_of_nonneg (sub_nonneg.mpr hba)]
          exact h1 b a hb hba
      have hdiff : |a - b| ≤ 2 * M * |f x - f y| := by
        have : a - b = (f x + f y) * (f x - f y) := by dsimp only [a, b]; ring
        rw [this, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_add_le _ _).trans (by linarith [hf_bd x hx, hf_bd y hy])) (abs_nonneg _)
      calc |u x - u y| ≤ |a - b| / ε n := hlog_lip
        _ ≤ 2 * M * |f x - f y| / ε n := div_le_div_of_nonneg_right hdiff (hε_pos n).le
        _ ≤ 2 * M * (L * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2)) / ε n := by
            gcongr; exact hf_lip x hx y hy
        _ = Lu * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2) := by dsimp only [Lu]; ring
    have hu_fderiv (x : Fin d → ℝ) (hx : x ∈ Ω) :
        HasFDerivAt u ((2 * f x / (f x ^ 2 + ε n)) • fderiv ℝ f x) x := by
      have hpos : f x ^ 2 + ε n ≠ 0 := (by positivity : 0 < f x ^ 2 + ε n).ne'
      have hsq : HasFDerivAt (fun y ↦ f y ^ 2 + ε n) ((2 * f x) • fderiv ℝ f x) x := by
        have h1 := ((hf_diff x hx).hasFDerivAt.pow 2).add_const (ε n)
        refine h1.congr_fderiv ?_
        ext v; simp [mul_comm, mul_assoc]
      have hlog := hsq.log hpos
      refine hlog.congr_fderiv ?_
      ext v; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    have hu_diff (x : Fin d → ℝ) (hx : x ∈ Ω) : DifferentiableAt ℝ u x :=
      (hu_fderiv x hx).differentiableAt
    have hlsi := bakry_emery_lsi_exp hΩ_open hΩ_conv hV_meas hc hV_sc hμ_eq hu_meas hMu_nn
      (by positivity) hu_bd hu_lip hu_diff
    have hexp_u (x : Fin d → ℝ) : Real.exp (u x) = f x ^ 2 + ε n :=
      Real.exp_log (by positivity)
    have hint_eu : ∫ x, Real.exp (u x) ∂μ = (∫ x, f x ^ 2 ∂μ) + ε n := by
      simp_rw [hexp_u]
      rw [integral_add hf2_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hgrad_u (x : Fin d → ℝ) (hx : x ∈ Ω) :
        Real.exp (u x) * sqGradNorm u x ≤ 4 * sqGradNorm f x := by
      rw [hexp_u x, sqGradNorm_def, (hu_fderiv x hx).fderiv]
      simp only [smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [← sqGradNorm_def]
      have hfac : (f x ^ 2 + ε n) * (2 * f x / (f x ^ 2 + ε n)) ^ 2 ≤ 4 := by
        have hpos : 0 < f x ^ 2 + ε n := by positivity
        have heq : (f x ^ 2 + ε n) * (2 * f x / (f x ^ 2 + ε n)) ^ 2 =
            4 * (f x ^ 2 / (f x ^ 2 + ε n)) := by field_simp [hpos.ne']; ring
        rw [heq]
        have hle1 : f x ^ 2 / (f x ^ 2 + ε n) ≤ 1 :=
          (div_le_one hpos).mpr (by linarith [hε_pos n])
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfac (sqGradNorm_nonneg f x)
    have hsq_int : Integrable (sqGradNorm f) μ := by
      have hle_L2 : ∀ x ∈ Ω, sqGradNorm f x ≤ L ^ 2 := fun x hx ↦
        sqGradNorm_le_sq_of_lipschitz hΩ_open hf_diff hf_lip hx
      exact Integrable.of_bound hsq_aesm (L ^ 2) (by
        filter_upwards [hae_Ω] with x hx
        rw [Real.norm_of_nonneg (sqGradNorm_nonneg f x)]
        exact hle_L2 x hx)
    have hint_ug : Integrable (fun x ↦ Real.exp (u x) * sqGradNorm u x) μ := by
      have hu_sq_aesm : AEStronglyMeasurable (sqGradNorm u) μ := by
        refine (measurable_indicator_sqGradNorm hΩ_open hu_meas hu_diff).aestronglyMeasurable.congr
          ?_
        filter_upwards [hae_Ω] with x hx; simp [Set.indicator_of_mem hx]
      refine (hsq_int.const_mul 4).mono'
        ((Real.continuous_exp.measurable.comp hu_meas).aestronglyMeasurable.mul hu_sq_aesm) ?_
      filter_upwards [hae_Ω] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sqGradNorm_nonneg u x))]
      exact hgrad_u x hx
    have hrhs : (1 / (2 * c)) * ∫ x, Real.exp (u x) * sqGradNorm u x ∂μ ≤
        (2 / c) * ∫ x, sqGradNorm f x ∂μ := by
      have hint_le : ∫ x, Real.exp (u x) * sqGradNorm u x ∂μ ≤
          ∫ x, 4 * sqGradNorm f x ∂μ :=
        integral_mono_ae hint_ug (hsq_int.const_mul 4) (by
          filter_upwards [hae_Ω] with x hx; exact hgrad_u x hx)
      rw [integral_const_mul] at hint_le
      have h1 := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (2 * c))
      refine h1.trans_eq ?_; ring
    have hlsi' := hlsi.trans hrhs
    rw [hint_eu] at hlsi'
    simp_rw [hexp_u] at hlsi'
    exact hlsi'
  -- Pass `n → ∞` (`ε n → 0⁺`) via DCT and continuity of `t ↦ t * log t`.
  have hcont_tlog : Continuous (fun t : ℝ ↦ t * Real.log t) := Real.continuous_mul_log
  have hDCT : Tendsto (fun n ↦ ∫ x, (f x ^ 2 + ε n) * Real.log (f x ^ 2 + ε n) ∂μ) atTop
      (nhds (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ max 1 ((M ^ 2 + 1) * |Real.log (M ^ 2 + 1)|))
      (fun n ↦ (Measurable.comp hcont_tlog.measurable
        ((hf_meas.pow_const 2).add measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) (.of_forall fun x ↦ ?_)
    · filter_upwards [hae_Ω] with x hx
      rw [Real.norm_eq_abs]
      have hfx2 : f x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd x hx) 2
      exact abs_mul_log_le_of_nonneg_le (by positivity) (by linarith [hε_le1 n])
    · simpa only [Function.comp_def, add_zero] using (hcont_tlog.continuousAt.tendsto).comp
        ((tendsto_const_nhds (x := f x ^ 2)).add hε_zero)
  have hRHS_lim : Tendsto (fun n ↦ ((∫ x, f x ^ 2 ∂μ) + ε n) *
        Real.log ((∫ x, f x ^ 2 ∂μ) + ε n)) atTop
      (nhds ((∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ))) := by
    simpa only [Function.comp_def, add_zero] using (hcont_tlog.continuousAt.tendsto).comp
      ((tendsto_const_nhds (x := ∫ x, f x ^ 2 ∂μ)).add hε_zero)
  exact le_of_tendsto (hDCT.sub hRHS_lim) (.of_forall hstep)

/-! ### Explicit radial `C¹` cutoff and extension to arbitrary `C¹` functions -/

private def cubicCutoff (s : ℝ) : ℝ :=
  if s ≤ 1 then 1 else if 2 ≤ s then 0 else 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3

private lemma cubicCutoff_nonneg (s : ℝ) : 0 ≤ cubicCutoff s := by
  dsimp only [cubicCutoff]; split_ifs with h1 h2
  · norm_num
  · exact le_rfl
  · have : 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3 = (2 - s) ^ 2 * (1 + 2 * (s - 1)) := by ring
    rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)

private lemma cubicCutoff_le_one (s : ℝ) : cubicCutoff s ≤ 1 := by
  dsimp only [cubicCutoff]; split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · nlinarith [sq_nonneg (s - 1)]

private lemma hasDerivAt_cubicCutoff (s : ℝ) :
    HasDerivAt cubicCutoff
      (if s ≤ 1 then 0 else if 2 ≤ s then 0 else -6 * (s - 1) * (2 - s)) s := by
  set p : ℝ → ℝ := fun t ↦ 1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3
  have hp (t : ℝ) : HasDerivAt p (-6 * (t - 1) * (2 - t)) t := by
    have h1 := ((hasDerivAt_id t).sub_const 1).pow 2
    have h2 := ((hasDerivAt_id t).sub_const 1).pow 3
    have h3 := ((hasDerivAt_const t (1 : ℝ)).sub (h1.const_mul 3)).add (h2.const_mul 2)
    exact h3.congr_deriv (by dsimp only [id]; ring)
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · simp only [hs1.le, ↓reduceIte]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs1] with t ht; simp [cubicCutoff, ht.le]
  · simp only [le_rfl, ↓reduceIte]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const 1 (Iic 1) (1 : ℝ)).congr (fun t ht ↦ ?_)
        (by simp [cubicCutoff])
      simp [cubicCutoff, show t ≤ 1 from ht]
    · have hp1 : HasDerivWithinAt p 0 (Ici 1) 1 := by
        simpa using (hp 1).hasDerivWithinAt (s := Ici 1)
      refine hp1.congr_of_eventuallyEq ?_ (by simp [cubicCutoff, p])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with t ht2 ht1
      have ht1' : 1 ≤ t := ht1
      by_cases hteq : t = 1
      · subst hteq; simp [cubicCutoff, p]
      · have hnot1 : ¬t ≤ 1 := fun h ↦ hteq (le_antisymm h ht1')
        simp [cubicCutoff, p, hnot1, not_le.mpr ht2]
  · rcases lt_trichotomy s 2 with hs2 | rfl | hs2
    · simp only [not_le.mpr hs1, not_le.mpr hs2, ↓reduceIte]
      refine (hp s).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hs1, hs2⟩] with t ⟨ht1, ht2⟩
      simp [cubicCutoff, p, not_le.mpr ht1, not_le.mpr ht2]
    · simp only [show ¬(2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte]
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (2 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have hp2 : HasDerivWithinAt p 0 (Iic 2) 2 := by
          simpa using (hp 2).hasDerivWithinAt (s := Iic 2)
        refine hp2.congr_of_eventuallyEq ?_ (by simp [cubicCutoff, p]; ring)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with t ht1 ht2
        have ht2' : t ≤ 2 := ht2
        by_cases hteq : t = 2
        · subst hteq; simp [cubicCutoff, p]; ring
        · simp [cubicCutoff, p, not_le.mpr ht1, not_le.mpr (lt_of_le_of_ne ht2' hteq)]
      · refine (hasDerivWithinAt_const 2 (Ici 2) (0 : ℝ)).congr (fun t ht ↦ ?_)
          (by simp [cubicCutoff])
        have ht2 : 2 ≤ t := ht
        simp [cubicCutoff, show ¬t ≤ 1 by linarith, ht2]
    · simp only [show ¬s ≤ 1 by linarith, hs2.le, ↓reduceIte]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs2] with t ht
      have ht2 : 2 < t := ht
      simp [cubicCutoff, show ¬t ≤ 1 by linarith, ht2.le]

private lemma abs_deriv_cubicCutoff_le (s : ℝ) : |deriv cubicCutoff s| ≤ 2 := by
  rw [(hasDerivAt_cubicCutoff s).deriv]
  split_ifs with h1 h2
  · simp
  · simp
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith [sq_nonneg (s - 3 / 2)]

private lemma abs_sq_mul_log_sq_le_of_mul_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |(a * b) ^ 2 * Real.log ((a * b) ^ 2)| ≤ 1 + |b ^ 2 * Real.log (b ^ 2)| := by
  have h1 : (a * b) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg b) (by nlinarith)
  by_cases hle : (a * b) ^ 2 ≤ 1
  · have h := abs_mul_log_le_of_nonneg_le (sq_nonneg (a * b)) hle
    simp only [Real.log_one, abs_zero, mul_zero, max_eq_left zero_le_one] at h
    linarith [abs_nonneg (b ^ 2 * Real.log (b ^ 2))]
  · have hgt : 1 < (a * b) ^ 2 := not_le.mp hle
    have hb2 : 1 < b ^ 2 := lt_of_lt_of_le hgt h1
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg hgt.le)),
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg hb2.le))]
    have hmul := mul_le_mul h1 (Real.log_le_log (by linarith) h1) (Real.log_nonneg hgt.le)
      (sq_nonneg b)
    linarith

/-- **Bakry–Émery logarithmic Sobolev inequality for arbitrary `C¹` functions**: on an open convex
domain `Ω ⊆ (Fin d → ℝ)`, if `μ = (volume.restrict Ω).withDensity (exp (-V))` is a probability
measure with `c`-strongly convex measurable potential `V` (`c > 0`), then every globally `C¹`
function `f : (Fin d → ℝ) → ℝ` with finite `L²`, entropy, and Fisher information satisfies
`∫ f² log(f²) dμ - (∫ f² dμ) log(∫ f² dμ) ≤ (2 / c) ∫ ‖∇f‖₂² dμ`. -/
theorem bakry_emery_lsi_contDiff {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {V : (Fin d → ℝ) → ℝ} (hV_meas : Measurable V)
    {c : ℝ} (hc : 0 < c) (hV_sc : IsStronglyConvexOn Ω V c)
    {μ : Measure (Fin d → ℝ)}
    (hμ_eq : μ = (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hf2_int : Integrable (fun x ↦ f x ^ 2) μ)
    (hfent_int : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hgrad_int : Integrable (sqGradNorm f) μ) :
    ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ -
      (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) ≤
      (2 / c) * ∫ x, sqGradNorm f x ∂μ := by
  have hf_diff (x : Fin d → ℝ) : DifferentiableAt ℝ f x := hf_c1.differentiable_one x
  have hf_cont : Continuous f := hf_c1.continuous
  have hf'_cont : Continuous (fderiv ℝ f) := hf_c1.continuous_fderiv one_ne_zero
  set χ : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦
    cubicCutoff ((∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2))
  have hχ_fderiv (n : ℕ) (x : Fin d → ℝ) :
      HasFDerivAt (χ n)
        ((deriv cubicCutoff ((∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2)) *
            (2 / ((n + 1 : ℝ) ^ 2))) •
          (∑ k : Fin d, x k • ContinuousLinearMap.proj (R := ℝ) k)) x := by
    set R2 : ℝ := (n + 1 : ℝ) ^ 2
    have hsq_fd : HasFDerivAt (fun y : Fin d → ℝ ↦ (∑ k : Fin d, (y k) ^ 2) / R2)
        ((2 / R2) • (∑ k : Fin d, x k • ContinuousLinearMap.proj (R := ℝ) k)) x := by
      have h1 : HasFDerivAt (fun y : Fin d → ℝ ↦ ∑ k : Fin d, (y k) ^ 2)
          (∑ k : Fin d, (2 * x k) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) x := by
        have hk (k : Fin d) : HasFDerivAt (fun y : Fin d → ℝ ↦ (y k) ^ 2)
            ((2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) x := by
          have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt
            (x := x)).pow 2
          refine this.congr_fderiv ?_
          ext v; simp [mul_comm]
        exact HasFDerivAt.fun_sum fun k _ ↦ hk k
      have hdiv : (fun y : Fin d → ℝ ↦ (∑ k : Fin d, (y k) ^ 2) / R2) =
          fun y : Fin d → ℝ ↦ (∑ k : Fin d, (y k) ^ 2) * R2⁻¹ :=
        funext fun _ ↦ div_eq_mul_inv _ _
      rw [hdiv]
      refine (h1.mul_const R2⁻¹).congr_fderiv ?_
      ext v
      simp only [smul_apply, sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, div_eq_mul_inv]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hcut := hasDerivAt_cubicCutoff ((∑ k : Fin d, (x k) ^ 2) / R2)
    rw [← hcut.deriv] at hcut
    refine (hcut.comp_hasFDerivAt x hsq_fd).congr_fderiv ?_
    ext v; simp [mul_assoc]
  have hχ_grad_le (n : ℕ) (x : Fin d → ℝ) :
      sqGradNorm (χ n) x ≤ 32 / ((n + 1 : ℝ) ^ 2) := by
    rw [sqGradNorm_def, (hχ_fderiv n x).fderiv]
    set s : ℝ := (∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2)
    set R : ℝ := (n + 1 : ℝ)
    have hR_pos : 0 < R := by positivity
    have hsimp (k : Fin d) :
        (((deriv cubicCutoff s * (2 / R ^ 2)) •
          (∑ j : Fin d, x j • ContinuousLinearMap.proj (R := ℝ) j)) (Pi.single k 1)) ^ 2 =
        (deriv cubicCutoff s * (2 / R ^ 2)) ^ 2 * (x k) ^ 2 := by
      simp only [smul_apply, sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_pow]
    simp_rw [hsimp, ← Finset.mul_sum]
    by_cases hs : 2 ≤ s
    · have h0 : deriv cubicCutoff s = 0 := by
        rw [(hasDerivAt_cubicCutoff s).deriv]
        have hnot1 : ¬s ≤ 1 := by linarith
        simp [hnot1, hs]
      rw [h0, zero_mul, zero_pow two_ne_zero, zero_mul]; positivity
    · have hs2 : ∑ k : Fin d, (x k) ^ 2 ≤ 2 * R ^ 2 := by
        have hlt : s < 2 := not_le.mp hs
        exact ((div_lt_iff₀ (sq_pos_of_pos hR_pos)).mp hlt).le
      have hd2 : (deriv cubicCutoff s) ^ 2 ≤ 4 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (abs_deriv_cubicCutoff_le s) 2).trans_eq (by norm_num)
      calc (deriv cubicCutoff s * (2 / R ^ 2)) ^ 2 * ∑ k : Fin d, (x k) ^ 2
          ≤ (4 * (4 / R ^ 4)) * (2 * R ^ 2) := by
            rw [mul_pow, show (2 / R ^ 2) ^ 2 = 4 / R ^ 4 by rw [div_pow, ← pow_mul]; norm_num]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hd2 (by positivity)) hs2
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = 32 / R ^ 2 := by field_simp [hR_pos.ne']; ring
  -- Apply `bakry_emery_lsi_bounded` to `g_n = χ_n * f` for each `n` and `ε > 0`.
  have hLSI_eps (η : ℝ) (hη : 0 < η) :
      ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ -
        (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) ≤
        (2 / c) * (1 + η) * ∫ x, sqGradNorm f x ∂μ := by
    have hstep (n : ℕ) :
        ∫ x, (χ n x * f x) ^ 2 * Real.log ((χ n x * f x) ^ 2) ∂μ -
          (∫ x, (χ n x * f x) ^ 2 ∂μ) * Real.log (∫ x, (χ n x * f x) ^ 2 ∂μ) ≤
          (2 / c) * ((1 + η) * (∫ x, sqGradNorm f x ∂μ) +
            (1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2)) * ∫ x, f x ^ 2 ∂μ) := by
      set g : (Fin d → ℝ) → ℝ := fun x ↦ χ n x * f x
      have hg_fderiv (x : Fin d → ℝ) :
          HasFDerivAt g (χ n x • fderiv ℝ f x + f x • fderiv ℝ (χ n) x) x := by
        have h1 := ((hχ_fderiv n x).mul (hf_diff x).hasFDerivAt)
        refine h1.congr_fderiv ?_
        rw [(hχ_fderiv n x).fderiv]
      have hg_diff (x : Fin d → ℝ) : DifferentiableAt ℝ g x := (hg_fderiv x).differentiableAt
      have hg_cont : Continuous g :=
        (continuous_iff_continuousAt.mpr fun x ↦ (hχ_fderiv n x).continuousAt).mul hf_cont
      -- `g` vanishes outside the compact ball `K = closedBall 0 (√2 * (n + 1))`.
      set R_ball : ℝ := Real.sqrt 2 * (n + 1 : ℝ)
      have hK_comp : IsCompact (Metric.closedBall (0 : Fin d → ℝ) R_ball) :=
        isCompact_closedBall 0 R_ball
      have hg_zero_out {x : Fin d → ℝ} (hx : x ∉ Metric.closedBall (0 : Fin d → ℝ) R_ball) :
          χ n x = 0 ∧ fderiv ℝ (χ n) x = 0 := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hsum_gt : 2 * (n + 1 : ℝ) ^ 2 < ∑ k : Fin d, (x k) ^ 2 := by
          have h1 : R_ball < Real.sqrt (∑ k : Fin d, (x k) ^ 2) :=
            lt_of_lt_of_le hx (norm_le_sqrt_sum_sq x)
          have h2 : R_ball ^ 2 < (Real.sqrt (∑ k : Fin d, (x k) ^ 2)) ^ 2 :=
            pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
          have hR2 : R_ball ^ 2 = 2 * (n + 1 : ℝ) ^ 2 := by
            dsimp only [R_ball]; rw [mul_pow, Real.sq_sqrt zero_le_two]
          linarith
        have hs_gt : 2 < (∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2) :=
          (lt_div_iff₀ (by positivity)).mpr hsum_gt
        have hnot1 : ¬(∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2) ≤ 1 := by linarith
        refine ⟨?_, ?_⟩
        · dsimp only [χ, cubicCutoff]
          simp only [hnot1, hs_gt.le, ↓reduceIte]
        · rw [(hχ_fderiv n x).fderiv, (hasDerivAt_cubicCutoff _).deriv]
          simp [hnot1, hs_gt.le]
      -- Boundedness of `g` and `‖fderiv ℝ g x‖` on `Fin d → ℝ`
      obtain ⟨M_g, hMg_bd⟩ : ∃ M_g ≥ 0, ∀ x : Fin d → ℝ, |g x| ≤ M_g := by
        by_cases hne : (Metric.closedBall (0 : Fin d → ℝ) R_ball).Nonempty
        · obtain ⟨x0, _, hx0⟩ := hK_comp.exists_isMaxOn hne hg_cont.abs.continuousOn
          refine ⟨|g x0|, abs_nonneg _, fun x ↦ ?_⟩
          by_cases hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) R_ball
          · exact hx0 hx
          · rw [show g x = 0 by simp [g, (hg_zero_out hx).1], abs_zero]; exact abs_nonneg _
        · refine ⟨0, le_rfl, fun x ↦ ?_⟩
          have hx : x ∉ Metric.closedBall (0 : Fin d → ℝ) R_ball := fun h ↦ hne ⟨x, h⟩
          rw [show g x = 0 by simp [g, (hg_zero_out hx).1], abs_zero]
      have hMg_nn := hMg_bd.1; have hMg := hMg_bd.2
      have hgrad_g_bound (x : Fin d → ℝ) :
          sqGradNorm g x ≤
            (1 + η) * sqGradNorm f x + (1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2)) * f x ^ 2 := by
        rw [sqGradNorm_def, (hg_fderiv x).fderiv]
        have hpt (k : Fin d) :
            ((χ n x • fderiv ℝ f x + f x • fderiv ℝ (χ n) x) (Pi.single k 1)) ^ 2 ≤
              (1 + η) * (fderiv ℝ f x (Pi.single k 1)) ^ 2 +
              (1 + η⁻¹) * f x ^ 2 * (fderiv ℝ (χ n) x (Pi.single k 1)) ^ 2 := by
          simp only [add_apply, smul_apply, smul_eq_mul]
          set a := χ n x * fderiv ℝ f x (Pi.single k 1)
          set b := f x * fderiv ℝ (χ n) x (Pi.single k 1)
          have hYoung : (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
            have h0 : 0 ≤ (Real.sqrt η * a - (Real.sqrt η)⁻¹ * b) ^ 2 := sq_nonneg _
            have hsq := Real.sq_sqrt hη.le
            have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
            have hexp : (Real.sqrt η * a - (Real.sqrt η)⁻¹ * b) ^ 2 =
                η * a ^ 2 - 2 * a * b + η⁻¹ * b ^ 2 := by
              field_simp [hne, hη.ne']; rw [hsq]; ring
            linarith
          have ha2 : a ^ 2 ≤ (fderiv ℝ f x (Pi.single k 1)) ^ 2 := by
            dsimp only [a]; rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _)
              (by nlinarith [cubicCutoff_nonneg ((∑ j : Fin d, (x j) ^ 2) / ((n + 1 : ℝ) ^ 2)),
                cubicCutoff_le_one ((∑ j : Fin d, (x j) ^ 2) / ((n + 1 : ℝ) ^ 2))])
          have hb2 : b ^ 2 = f x ^ 2 * (fderiv ℝ (χ n) x (Pi.single k 1)) ^ 2 := by
            dsimp only [b]; rw [mul_pow]
          nlinarith
        calc ∑ k : Fin d, ((χ n x • fderiv ℝ f x + f x • fderiv ℝ (χ n) x) (Pi.single k 1)) ^ 2
            ≤ ∑ k : Fin d, ((1 + η) * (fderiv ℝ f x (Pi.single k 1)) ^ 2 +
                (1 + η⁻¹) * f x ^ 2 * (fderiv ℝ (χ n) x (Pi.single k 1)) ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ hpt k
          _ = (1 + η) * sqGradNorm f x + (1 + η⁻¹) * f x ^ 2 * sqGradNorm (χ n) x := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← sqGradNorm_def, ← sqGradNorm_def]
          _ ≤ (1 + η) * sqGradNorm f x +
                (1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2)) * f x ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_left (hχ_grad_le n x)
                (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + η⁻¹) (sq_nonneg (f x)))
              linarith
      -- Global `ℓ²`-Lipschitz bound for `g` from boundedness of `sqGradNorm g` on `closedBall`.
      have hsqg_cont : Continuous (sqGradNorm g) := by
        have hfd_eq : fderiv ℝ g = fun x ↦ χ n x • fderiv ℝ f x + f x • fderiv ℝ (χ n) x :=
          funext fun x ↦ (hg_fderiv x).fderiv
        have hχ_cont : Continuous (χ n) :=
          continuous_iff_continuousAt.mpr fun x ↦ (hχ_fderiv n x).continuousAt
        have hχ'_cont : Continuous (fderiv ℝ (χ n)) := by
          have heq : fderiv ℝ (χ n) = fun x ↦
              (deriv cubicCutoff ((∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2)) *
                (2 / ((n + 1 : ℝ) ^ 2))) •
                (∑ k : Fin d, x k • ContinuousLinearMap.proj (R := ℝ) k) :=
            funext fun x ↦ (hχ_fderiv n x).fderiv
          rw [heq]
          have hdcut_cont : Continuous (deriv cubicCutoff) := by
            have heq' : deriv cubicCutoff = fun s ↦
                if s ≤ 1 then 0 else if 2 ≤ s then 0 else -6 * (s - 1) * (2 - s) :=
              funext fun s ↦ (hasDerivAt_cubicCutoff s).deriv
            rw [heq']
            refine Continuous.if_le continuous_const
              (Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id
                fun s hs ↦ by rw [← hs]; ring)
              continuous_id continuous_const fun s hs ↦ by
                rw [hs]; simp only [show ¬(2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]; ring
          exact ((hdcut_cont.comp (by fun_prop)).mul continuous_const).smul (by fun_prop)
        have hfd_cont : Continuous (fderiv ℝ g) := by
          rw [hfd_eq]; exact (hχ_cont.smul hf'_cont).add (hf_cont.smul hχ'_cont)
        rw [show sqGradNorm g = fun x ↦ ∑ k : Fin d, (fderiv ℝ g x (Pi.single k 1)) ^ 2 from rfl]
        fun_prop
      obtain ⟨L_g, hLg_nn, hLg_bd⟩ : ∃ L_g ≥ 0, ∀ x : Fin d → ℝ, sqGradNorm g x ≤ L_g ^ 2 := by
        by_cases hne : (Metric.closedBall (0 : Fin d → ℝ) R_ball).Nonempty
        · obtain ⟨x0, _, hx0⟩ := hK_comp.exists_isMaxOn hne hsqg_cont.continuousOn
          refine ⟨Real.sqrt (sqGradNorm g x0), Real.sqrt_nonneg _, fun x ↦ ?_⟩
          rw [Real.sq_sqrt (sqGradNorm_nonneg g x0)]
          by_cases hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) R_ball
          · exact hx0 hx
          · have h0 : fderiv ℝ g x = 0 := by
              rw [(hg_fderiv x).fderiv, (hg_zero_out hx).1, (hg_zero_out hx).2]; simp
            rw [sqGradNorm_def, h0]; simp [sqGradNorm_nonneg]
        · refine ⟨0, le_rfl, fun x ↦ ?_⟩
          have hx : x ∉ Metric.closedBall (0 : Fin d → ℝ) R_ball := fun h ↦ hne ⟨x, h⟩
          have h0 : fderiv ℝ g x = 0 := by
            rw [(hg_fderiv x).fderiv, (hg_zero_out hx).1, (hg_zero_out hx).2]; simp
          rw [sqGradNorm_def, h0]; simp
      have hg_lip (x y : Fin d → ℝ) :
          |g x - g y| ≤ L_g * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2) := by
        set φ : ℝ → ℝ := fun t ↦ g (y + t • (x - y))
        have hφ_deriv (t : ℝ) : HasDerivAt φ (fderiv ℝ g (y + t • (x - y)) (x - y)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
            simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
          exact (hg_diff _).hasFDerivAt.comp_hasDerivAt t hlin
        obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope φ zero_lt_one
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt)
        rw [(hφ_deriv t).deriv] at ht
        have hrew : φ 1 - φ 0 = g x - g y := by simp [φ]
        rw [hrew, sub_zero, div_one] at ht
        rw [← ht]
        calc |fderiv ℝ g (y + t • (x - y)) (x - y)|
            ≤ Real.sqrt (sqGradNorm g (y + t • (x - y))) *
                Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2) :=
              abs_continuousLinearMap_le_sqrt_mul _ (x - y)
          _ ≤ L_g * Real.sqrt (∑ k : Fin d, (x k - y k) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              rw [← Real.sqrt_sq hLg_nn]
              exact Real.sqrt_le_sqrt (hLg_bd _)
      have hlsi_g := bakry_emery_lsi_bounded hΩ_open hΩ_conv hV_meas hc hV_sc hμ_eq
        hg_cont.measurable hMg_nn hLg_nn (fun x _ ↦ hMg x) (fun x _ y _ ↦ hg_lip x y)
        (fun x _ ↦ hg_diff x)
      have hint_sqg : Integrable (sqGradNorm g) μ :=
        Integrable.of_bound hsqg_cont.aestronglyMeasurable (L_g ^ 2) (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sqGradNorm_nonneg g x)]; exact hLg_bd x)
      have hint_rhs := (hgrad_int.const_mul (1 + η)).add
        (hf2_int.const_mul ((1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2))))
      have hint_le : ∫ x, sqGradNorm g x ∂μ ≤
          (1 + η) * (∫ x, sqGradNorm f x ∂μ) +
            (1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2)) * ∫ x, f x ^ 2 ∂μ := by
        calc ∫ x, sqGradNorm g x ∂μ
            ≤ ∫ x, ((1 + η) * sqGradNorm f x +
                (1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2)) * f x ^ 2) ∂μ :=
              integral_mono hint_sqg hint_rhs hgrad_g_bound
          _ = (1 + η) * (∫ x, sqGradNorm f x ∂μ) +
                (1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2)) * ∫ x, f x ^ 2 ∂μ := by
              rw [integral_add (hgrad_int.const_mul _) (hf2_int.const_mul _),
                integral_const_mul, integral_const_mul]
      exact hlsi_g.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    -- Take `n → ∞` via DCT
    have hχ_tendsto (x : Fin d → ℝ) : Tendsto (fun n ↦ χ n x) atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2))
          atTop (nhds 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop two_ne_zero).comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h0.eventually (Iic_mem_nhds zero_lt_one)] with n hn
      simp [χ, cubicCutoff, show (∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2) ≤ 1 from hn]
    have hχ_meas (n : ℕ) : Measurable (χ n) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hχ_fderiv n x).continuousAt).measurable
    have hDCT_sq : Tendsto (fun n ↦ ∫ x, (χ n x * f x) ^ 2 ∂μ) atTop
        (nhds (∫ x, f x ^ 2 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
        (fun n ↦ ((hχ_meas n).mul hf_cont.measurable).pow_const 2 |>.aestronglyMeasurable)
        hf2_int (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by nlinarith [cubicCutoff_nonneg ((∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2)),
            cubicCutoff_le_one ((∑ k : Fin d, (x k) ^ 2) / ((n + 1 : ℝ) ^ 2))])
      · simpa using ((hχ_tendsto x).mul_const (f x)).pow 2
    have hDCT_ent : Tendsto (fun n ↦ ∫ x, (χ n x * f x) ^ 2 * Real.log ((χ n x * f x) ^ 2) ∂μ)
        atTop (nhds (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ 1 + |f x ^ 2 * Real.log (f x ^ 2)|)
        (fun n ↦ (Real.continuous_mul_log.measurable.comp
          (((hχ_meas n).mul hf_cont.measurable).pow_const 2)).aestronglyMeasurable)
        ((integrable_const 1).add hfent_int.abs)
        (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs]
        exact abs_sq_mul_log_sq_le_of_mul_unit (cubicCutoff_nonneg _) (cubicCutoff_le_one _)
      · simpa only [Function.comp_def, one_mul] using
          (Real.continuous_mul_log.continuousAt.tendsto).comp
            (((hχ_tendsto x).mul_const (f x)).pow 2)
    have hLHS_lim := hDCT_ent.sub ((Real.continuous_mul_log.continuousAt.tendsto).comp hDCT_sq)
    have hRHS_lim : Tendsto (fun n : ℕ ↦ (2 / c) * ((1 + η) * (∫ x, sqGradNorm f x ∂μ) +
          (1 + η⁻¹) * (32 / ((n + 1 : ℝ) ^ 2)) * ∫ x, f x ^ 2 ∂μ)) atTop
        (nhds ((2 / c) * (1 + η) * ∫ x, sqGradNorm f x ∂μ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 32 / ((n + 1 : ℝ) ^ 2)) atTop (nhds 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop two_ne_zero).comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [div_eq_mul_inv] using hinv.const_mul 32
      have h1 := (((h0.const_mul (1 + η⁻¹)).mul_const (∫ x, f x ^ 2 ∂μ)).const_add
        ((1 + η) * ∫ x, sqGradNorm f x ∂μ)).const_mul (2 / c)
      simpa [mul_assoc] using h1
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (.of_forall hstep)
  -- Let `η = 1 / (n + 1) → 0⁺`.
  have hRHS0 : Tendsto (fun n : ℕ ↦ (2 / c) * (1 + ((n + 1 : ℝ)⁻¹)) * ∫ x, sqGradNorm f x ∂μ)
      atTop (nhds ((2 / c) * ∫ x, sqGradNorm f x ∂μ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using
      (((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul (2 / c)).mul_const
        (∫ x, sqGradNorm f x ∂μ)
  exact ge_of_tendsto hRHS0 (.of_forall fun n ↦ hLSI_eps ((n + 1 : ℝ)⁻¹) (by positivity))

end ProbabilityTheory
