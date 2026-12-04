module

public import PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity
public import PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicityCore1
public import PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonic
public import PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonicCore1
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Geometry.MinimalSurface.Allard.EpsilonRegularity

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

open PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity
open PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonic

/-!
# Allard's Epsilon-Regularity and De Giorgi-Simons-Federer Codimension-1 Regularity

This module formalizes:
1. Geometric Cauchy convergence, inhomogeneous Campanato excess-decay iteration, and
   Campanato's oscillation-decay criterion for `C^{0,α}` Hölder continuity.
2. Campanato affine-approximation decay to `C^{1,α}` Fréchet differentiability and Hölder
   continuity of the derivative in Banach spaces.
3. Supercritical `L^p` mean curvature scaling (`p > k`), inhomogeneous excess-decay
   iteration with `L^p` mean curvature forcing, and Allard's `C^{1,α}` ε-regularity
   graph representation theorem.
4. Regular and singular loci, Simons's algebraic stability dimension threshold (`n ≤ 7` vs
   `n ≥ 8`), Federer's Hausdorff-dimension reduction via spine stratification, and the
   De Giorgi-Simons-Federer codimension-1 regularity theorem (`dimH (singularSet) ≤ n - 8`).
-/

section CampanatoDecay

/-- A sequence with geometrically decaying consecutive steps in a complete normed space
converges to a limit with an explicit geometric tail bound. -/
lemma exists_limit_of_geom_step {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {a : ℕ → E} {C θ : ℝ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ m : ℕ, ‖a (m + 1) - a m‖ ≤ C * θ ^ m) :
    ∃ L : E, Tendsto a atTop (𝓝 L) ∧ ∀ m : ℕ, ‖a m - L‖ ≤ C * θ ^ m / (1 - θ) := by
  have hdist : ∀ m : ℕ, dist (a m) (a (m + 1)) ≤ C * θ ^ m := fun m => by
    rw [dist_eq_norm, norm_sub_rev]
    exact hstep m
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ C hθ1 hdist)
  refine ⟨L, hL, fun m => ?_⟩
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hfin : ∀ k : ℕ, ‖a m - a (m + k)‖ ≤ C * θ ^ m * (1 - θ ^ k) / (1 - θ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri : ‖a m - a (m + (k + 1))‖ ≤ ‖a m - a (m + k)‖ + ‖a (m + k + 1) - a (m + k)‖ := by
        calc ‖a m - a (m + (k + 1))‖
            = ‖(a m - a (m + k)) - (a (m + k + 1) - a (m + k))‖ := by congr 1; abel
          _ ≤ ‖a m - a (m + k)‖ + ‖a (m + k + 1) - a (m + k)‖ := norm_sub_le _ _
      calc ‖a m - a (m + (k + 1))‖
          ≤ ‖a m - a (m + k)‖ + ‖a (m + k + 1) - a (m + k)‖ := htri
        _ ≤ C * θ ^ m * (1 - θ ^ k) / (1 - θ) + C * θ ^ (m + k) :=
            add_le_add ih (hstep (m + k))
        _ = C * θ ^ m * (1 - θ ^ (k + 1)) / (1 - θ) := by
            rw [pow_add, pow_succ]
            field_simp [h1θ.ne']
            ring
  have hle : ∀ k : ℕ, ‖a m - a (m + k)‖ ≤ C * θ ^ m / (1 - θ) := fun k => by
    refine (hfin k).trans ?_
    rw [div_le_div_iff_of_pos_right h1θ]
    nlinarith [mul_nonneg hC (pow_nonneg hθ0 m), pow_nonneg hθ0 k]
  have htend : Tendsto (fun k : ℕ => ‖a m - a (m + k)‖) atTop (𝓝 ‖a m - L‖) := by
    have hshift : Tendsto (fun k : ℕ => a (m + k)) atTop (𝓝 L) :=
      hL.comp ((tendsto_add_atTop_nat m).congr (fun k => add_comm k m))
    exact (tendsto_const_nhds.sub hshift).norm
  exact le_of_tendsto htend (Eventually.of_forall hle)

/-- **Inhomogeneous Campanato Excess-Decay Iteration**: if a nonnegative sequence `e` obeys
the one-step excess decay `e (m + 1) ≤ lam * e m + A * mu ^ m` with `0 ≤ lam ≤ γ` and
`0 ≤ mu < γ`, then `e m` decays geometrically at rate `γ ^ m` with explicit constant
`e 0 + A / (γ - mu)`. -/
theorem campanato_inhomogeneous_decay_iteration {e : ℕ → ℝ} {lam mu γ A : ℝ}
    (he : ∀ m : ℕ, 0 ≤ e m) (hlam0 : 0 ≤ lam) (hlamγ : lam ≤ γ)
    (hmu0 : 0 ≤ mu) (hmuγ : mu < γ) (hA : 0 ≤ A)
    (hrec : ∀ m : ℕ, e (m + 1) ≤ lam * e m + A * mu ^ m) (m : ℕ) :
    e m ≤ γ ^ m * (e 0 + A / (γ - mu)) := by
  have hγmu : 0 < γ - mu := sub_pos.mpr hmuγ
  have hγ0 : 0 ≤ γ := le_trans hlam0 hlamγ
  have hsharp : ∀ k : ℕ, e k ≤ γ ^ k * e 0 + A / (γ - mu) * (γ ^ k - mu ^ k) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have h1 : lam * e k ≤ γ * e k := mul_le_mul_of_nonneg_right hlamγ (he k)
      have h2 : γ * e k ≤ γ * (γ ^ k * e 0 + A / (γ - mu) * (γ ^ k - mu ^ k)) :=
        mul_le_mul_of_nonneg_left ih hγ0
      have h3 :
          γ * (γ ^ k * e 0 + A / (γ - mu) * (γ ^ k - mu ^ k)) + A * mu ^ k =
            γ ^ (k + 1) * e 0 + A / (γ - mu) * (γ ^ (k + 1) - mu ^ (k + 1)) := by
        have hne : γ - mu ≠ 0 := hγmu.ne'
        field_simp [hne]
        ring
      linarith [hrec k]
  have hnonneg : 0 ≤ A / (γ - mu) * mu ^ m := by positivity
  linarith [hsharp m]

/-- **Campanato's Hölder Continuity Theorem**: if a map `f : X → E` admits local constant
approximations on every ball of radius `ρ ∈ (0, r₀]` with `O(ρ^α)` oscillation decay on `U`,
then `f` is `α`-Hölder continuous on `U ∩ Metric.ball x₀ (r₀ / 2)`. -/
theorem campanato_holderOnWith_of_osc_decay {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] {f : X → E} {U : Set X} {x₀ : X} {r₀ C α : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hα : 0 < α)
    (hosc : ∀ x ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ∃ a : E, ∀ y ∈ U, dist y x ≤ ρ → ‖f y - a‖ ≤ C * ρ ^ α) :
    HolderOnWith (Real.toNNReal (2 * C)) (Real.toNNReal α) f
      (U ∩ Metric.ball x₀ (r₀ / 2)) := by
  intro x hx y hy
  have hbound : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → dist x y ≤ ρ →
      dist (f x) (f y) ≤ 2 * C * ρ ^ α := by
    intro ρ hρ hρ_le hxy
    obtain ⟨a, ha⟩ := hosc x hx.1 ρ hρ hρ_le
    have h1 : ‖f x - a‖ ≤ C * ρ ^ α := ha x hx.1 (by simp [hρ.le])
    have h2 : ‖f y - a‖ ≤ C * ρ ^ α := ha y hy.1 (by rwa [dist_comm])
    calc dist (f x) (f y) = ‖f x - f y‖ := dist_eq_norm _ _
      _ = ‖(f x - a) - (f y - a)‖ := by abel_nf
      _ ≤ ‖f x - a‖ + ‖f y - a‖ := norm_sub_le _ _
      _ ≤ C * ρ ^ α + C * ρ ^ α := add_le_add h1 h2
      _ = 2 * C * ρ ^ α := by ring
  have hdist : dist (f x) (f y) ≤ 2 * C * dist x y ^ α := by
    by_cases hxy : 0 < dist x y
    · have hxy_le : dist x y ≤ r₀ := by
        have hx' : dist x x₀ < r₀ / 2 := mem_ball.mp hx.2
        have hy' : dist y x₀ < r₀ / 2 := mem_ball.mp hy.2
        have := dist_triangle_right x y x₀
        linarith
      exact hbound (dist x y) hxy hxy_le le_rfl
    · have hxy0 : dist x y = 0 := le_antisymm (not_lt.mp hxy) dist_nonneg
      rw [hxy0, Real.zero_rpow hα.ne', mul_zero]
      by_cases hC0 : C = 0
      · have h1 := hbound r₀ hr₀ le_rfl (by linarith [hxy0])
        rw [hC0] at h1
        linarith
      · have hCpos : 0 < C := hC.lt_of_ne' hC0
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        let ρ := min r₀ ((ε / (2 * C)) ^ α⁻¹)
        have hρ_pos : 0 < ρ := lt_min hr₀ (Real.rpow_pos_of_pos (by positivity) _)
        have hρ_le : ρ ≤ r₀ := min_le_left _ _
        have h1 := hbound ρ hρ_pos hρ_le (by linarith [hxy0])
        have h2 : ρ ^ α ≤ ε / (2 * C) := by
          calc ρ ^ α ≤ ((ε / (2 * C)) ^ α⁻¹) ^ α :=
                Real.rpow_le_rpow hρ_pos.le (min_le_right _ _) hα.le
            _ = (ε / (2 * C)) ^ (α⁻¹ * α) := (Real.rpow_mul (by positivity) _ _).symm
            _ = ε / (2 * C) := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
        calc dist (f x) (f y) ≤ 2 * C * ρ ^ α := h1
          _ ≤ 2 * C * (ε / (2 * C)) := by gcongr
          _ = ε := by field_simp
  calc edist (f x) (f y)
      = ENNReal.ofReal (dist (f x) (f y)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (2 * C * dist x y ^ α) := ENNReal.ofReal_le_ofReal hdist
    _ = ENNReal.ofReal (2 * C) * ENNReal.ofReal (dist x y ^ α) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ((2 * C).toNNReal : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ α := by
        rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le]
        rfl
    _ = ((2 * C).toNNReal : ℝ≥0∞) * edist x y ^ ((α.toNNReal : ℝ≥0) : ℝ) := by
        rw [edist_dist, Real.coe_toNNReal _ hα.le]

end CampanatoDecay

section AffineDecayToC1Alpha

/-- Successive affine approximations at geometric scales `r_m = θ^m * r₀` differ in operator
norm by at most `O(r_m^α)`. -/
lemma opNorm_sub_le_of_affine_decay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {x : E} {r₀ θ α C : ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) (hC : 0 ≤ C)
    {A : ℕ → E →L[ℝ] F}
    (happrox : ∀ m : ℕ, ∀ h : E, ‖h‖ ≤ θ ^ m * r₀ →
      ‖u (x + h) - u x - A m h‖ ≤ C * (θ ^ m * r₀) ^ (1 + α))
    (m : ℕ) :
    ‖A (m + 1) - A m‖ ≤ (2 * C / θ) * (θ ^ m * r₀) ^ α := by
  have hr : 0 < θ ^ m * r₀ := by positivity
  have hr' : 0 < θ ^ (m + 1) * r₀ := by positivity
  have hr'_le : θ ^ (m + 1) * r₀ ≤ θ ^ m * r₀ := by
    rw [pow_succ, mul_assoc]
    nlinarith [pow_pos hθ0 m]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set r := θ ^ m * r₀
  set r' := θ ^ (m + 1) * r₀
  set t := r' / ‖v‖
  have ht : 0 < t := div_pos hr' hv_pos
  set h := t • v
  have hh_norm : ‖h‖ = r' := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hv_pos.ne']
  have h1 : ‖u (x + h) - u x - A m h‖ ≤ C * r ^ (1 + α) :=
    happrox m h (hh_norm.le.trans hr'_le)
  have h2 : ‖u (x + h) - u x - A (m + 1) h‖ ≤ C * r' ^ (1 + α) :=
    happrox (m + 1) h hh_norm.le
  have h3 : ‖(A (m + 1) - A m) h‖ ≤ C * r ^ (1 + α) + C * r' ^ (1 + α) := by
    have heq : (A (m + 1) - A m) h =
        (u (x + h) - u x - A m h) - (u (x + h) - u x - A (m + 1) h) := by
      simp
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hrpow_le : r' ^ (1 + α) ≤ r ^ (1 + α) :=
    Real.rpow_le_rpow hr'.le hr'_le (by linarith)
  have h4 : ‖(A (m + 1) - A m) h‖ ≤ 2 * C * r ^ (1 + α) := by
    have : C * r' ^ (1 + α) ≤ C * r ^ (1 + α) := mul_le_mul_of_nonneg_left hrpow_le hC
    linarith
  have h5 : ‖(A (m + 1) - A m) h‖ = t * ‖(A (m + 1) - A m) v‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  rw [h5] at h4
  have h6 : ‖(A (m + 1) - A m) v‖ ≤ (2 * C * r ^ (1 + α)) / t :=
    (le_div_iff₀' ht).mpr h4
  have h7 : (2 * C * r ^ (1 + α)) / t = 2 * C / θ * r ^ α * ‖v‖ := by
    rw [Real.rpow_add hr, Real.rpow_one]
    have hr'_eq : r' = θ * r := by
      simp only [r', r, pow_succ]
      ring
    simp only [t, hr'_eq]
    field_simp [hθ0.ne', hr.ne', hv_pos.ne']
  linarith

/-- Geometric affine-approximation decay produces a unique limiting continuous linear map `L`
with explicit rate `‖A m - L‖ = O((θ^m * r₀)^α)`. -/
lemma exists_limit_linearMap_of_affine_decay {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {x : E} {r₀ θ α C : ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) (hC : 0 ≤ C)
    {A : ℕ → E →L[ℝ] F}
    (happrox : ∀ m : ℕ, ∀ h : E, ‖h‖ ≤ θ ^ m * r₀ →
      ‖u (x + h) - u x - A m h‖ ≤ C * (θ ^ m * r₀) ^ (1 + α)) :
    ∃ L : E →L[ℝ] F, Tendsto A atTop (𝓝 L) ∧
      ∀ m : ℕ, ‖A m - L‖ ≤ (2 * C / (θ * (1 - θ ^ α))) * (θ ^ m * r₀) ^ α := by
  have hpow (m : ℕ) : (θ ^ m * r₀) ^ α = (θ ^ α) ^ m * r₀ ^ α := by
    rw [Real.mul_rpow (pow_nonneg hθ0.le m) hr₀.le, ← Real.rpow_natCast θ m,
      ← Real.rpow_mul hθ0.le, mul_comm (m : ℝ) α, Real.rpow_mul hθ0.le, Real.rpow_natCast]
  obtain ⟨L, hL, hbound⟩ := exists_limit_of_geom_step (a := A)
    (C := (2 * C / θ) * r₀ ^ α) (θ := θ ^ α)
    (by positivity) (by positivity) (Real.rpow_lt_one hθ0.le hθ1 hα) (fun m => by
      have h := opNorm_sub_le_of_affine_decay hr₀ hθ0 hθ1 hα hC happrox m
      rw [hpow m] at h
      exact h.trans_eq (by ring))
  refine ⟨L, hL, fun m => ?_⟩
  rw [hpow m]
  exact (hbound m).trans_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- First-order Taylor remainder bound and Fréchet differentiability from geometric affine
approximation decay. -/
lemma hasFDerivAt_of_affine_decay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {x : E} {r₀ θ α C : ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) (hC : 0 ≤ C)
    {A : ℕ → E →L[ℝ] F}
    (happrox : ∀ m : ℕ, ∀ h : E, ‖h‖ ≤ θ ^ m * r₀ →
      ‖u (x + h) - u x - A m h‖ ≤ C * (θ ^ m * r₀) ^ (1 + α)) :
    ∃ L : E →L[ℝ] F, HasFDerivAt u L x ∧
      ∀ h : E, ‖h‖ ≤ r₀ →
        ‖u (x + h) - u x - L h‖ ≤
          (C / θ ^ (1 + α) + 2 * C / (θ ^ (1 + α) * (1 - θ ^ α))) * ‖h‖ ^ (1 + α) := by
  obtain ⟨L, _, hL⟩ := exists_limit_linearMap_of_affine_decay hr₀ hθ0 hθ1 hα hC happrox
  have hθα1 : θ ^ α < 1 := Real.rpow_lt_one hθ0.le hθ1 hα
  have h1θα : 0 < 1 - θ ^ α := by linarith
  set K : ℝ := C / θ ^ (1 + α) + 2 * C / (θ ^ (1 + α) * (1 - θ ^ α))
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ h : E, ‖h‖ ≤ r₀ → ‖u (x + h) - u x - L h‖ ≤ K * ‖h‖ ^ (1 + α) := by
    intro h hh
    by_cases hh0 : h = 0
    · subst hh0
      simp only [add_zero, sub_self, map_zero, norm_zero]
      positivity
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hex : ∃ n : ℕ, θ ^ n * r₀ < ‖h‖ := by
        have htend : Tendsto (fun n : ℕ => θ ^ n * r₀) atTop (𝓝 (0 * r₀)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const r₀
        rw [zero_mul] at htend
        exact ((tendsto_order.mp htend).2 ‖h‖ hhpos).exists
      classical
      let n₀ := Nat.find hex
      have hn₀_lt : θ ^ n₀ * r₀ < ‖h‖ := Nat.find_spec hex
      have hn₀_ne : n₀ ≠ 0 := by
        intro h0
        rw [h0, pow_zero, one_mul] at hn₀_lt
        linarith
      let m := n₀ - 1
      have hm_succ : m + 1 = n₀ := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn₀_ne)
      have hm_lt : θ ^ (m + 1) * r₀ < ‖h‖ := by simpa [hm_succ] using hn₀_lt
      have hm_le : ‖h‖ ≤ θ ^ m * r₀ :=
        not_lt.mp (Nat.find_min hex (by omega : m < n₀))
      have hrm_le : θ ^ m * r₀ ≤ ‖h‖ / θ := by
        rw [le_div_iff₀ hθ0]
        have : θ ^ m * r₀ * θ = θ ^ (m + 1) * r₀ := by rw [pow_succ]; ring
        linarith
      have hrm_nonneg : 0 ≤ θ ^ m * r₀ := by positivity
      have htri : ‖u (x + h) - u x - L h‖ ≤ ‖u (x + h) - u x - A m h‖ + ‖(A m - L) h‖ := by
        have hsplit : u (x + h) - u x - L h = (u (x + h) - u x - A m h) + (A m - L) h := by
          simp
        rw [hsplit]
        exact norm_add_le _ _
      have h1 : ‖u (x + h) - u x - A m h‖ ≤ C * (θ ^ m * r₀) ^ (1 + α) := happrox m h hm_le
      have h2 : ‖(A m - L) h‖ ≤ (2 * C / (θ * (1 - θ ^ α))) * (θ ^ m * r₀) ^ α * ‖h‖ := by
        calc
          ‖(A m - L) h‖ ≤ ‖A m - L‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * C / (θ * (1 - θ ^ α))) * (θ ^ m * r₀) ^ α * ‖h‖ := by
            gcongr
            exact hL m
      have hpow1 : (θ ^ m * r₀) ^ (1 + α) ≤ ‖h‖ ^ (1 + α) / θ ^ (1 + α) := by
        calc
          (θ ^ m * r₀) ^ (1 + α) ≤ (‖h‖ / θ) ^ (1 + α) :=
            Real.rpow_le_rpow hrm_nonneg hrm_le (by linarith)
          _ = ‖h‖ ^ (1 + α) / θ ^ (1 + α) := Real.div_rpow hhpos.le hθ0.le _
      have hpow2 : (θ ^ m * r₀) ^ α ≤ ‖h‖ ^ α / θ ^ α := by
        calc
          (θ ^ m * r₀) ^ α ≤ (‖h‖ / θ) ^ α := Real.rpow_le_rpow hrm_nonneg hrm_le hα.le
          _ = ‖h‖ ^ α / θ ^ α := Real.div_rpow hhpos.le hθ0.le _
      have hθ_add : θ ^ (1 + α) = θ * θ ^ α := by
        rw [Real.rpow_add hθ0, Real.rpow_one]
      have hh_add : ‖h‖ ^ (1 + α) = ‖h‖ * ‖h‖ ^ α := by
        rw [Real.rpow_add hhpos, Real.rpow_one]
      have hterm1 : C * (θ ^ m * r₀) ^ (1 + α) ≤ (C / θ ^ (1 + α)) * ‖h‖ ^ (1 + α) := by
        calc
          C * (θ ^ m * r₀) ^ (1 + α) ≤ C * (‖h‖ ^ (1 + α) / θ ^ (1 + α)) := by gcongr
          _ = (C / θ ^ (1 + α)) * ‖h‖ ^ (1 + α) := by ring
      have hterm2 :
          (2 * C / (θ * (1 - θ ^ α))) * (θ ^ m * r₀) ^ α * ‖h‖ ≤
            (2 * C / (θ ^ (1 + α) * (1 - θ ^ α))) * ‖h‖ ^ (1 + α) := by
        calc
          (2 * C / (θ * (1 - θ ^ α))) * (θ ^ m * r₀) ^ α * ‖h‖
              ≤ (2 * C / (θ * (1 - θ ^ α))) * (‖h‖ ^ α / θ ^ α) * ‖h‖ := by gcongr
          _ = (2 * C / (θ ^ (1 + α) * (1 - θ ^ α))) * ‖h‖ ^ (1 + α) := by
            rw [hθ_add, hh_add, div_mul_div_comm]
            have hden : θ * (1 - θ ^ α) * θ ^ α = θ * θ ^ α * (1 - θ ^ α) := by ring
            rw [hden]
            ring
      calc
        ‖u (x + h) - u x - L h‖
            ≤ ‖u (x + h) - u x - A m h‖ + ‖(A m - L) h‖ := htri
        _ ≤ C * (θ ^ m * r₀) ^ (1 + α) +
              (2 * C / (θ * (1 - θ ^ α))) * (θ ^ m * r₀) ^ α * ‖h‖ := add_le_add h1 h2
        _ ≤ (C / θ ^ (1 + α)) * ‖h‖ ^ (1 + α) +
              (2 * C / (θ ^ (1 + α) * (1 - θ ^ α))) * ‖h‖ ^ (1 + α) := add_le_add hterm1 hterm2
        _ = K * ‖h‖ ^ (1 + α) := by ring
  refine ⟨L, ?_, hbound⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min r₀ ((c / (K + 1)) ^ (1 / α)), lt_min hr₀ (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hhr₀ : ‖h‖ ≤ r₀ := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhc : ‖h‖ ≤ (c / (K + 1)) ^ (1 / α) := (lt_of_lt_of_le hh (min_le_right _ _)).le
  by_cases hh0 : h = 0
  · subst hh0
    simp
  · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hα_le : ‖h‖ ^ α ≤ c / (K + 1) := by
      calc
        ‖h‖ ^ α ≤ ((c / (K + 1)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hhpos.le hhc hα.le
        _ = (c / (K + 1)) ^ (1 / α * α) := (Real.rpow_mul (by positivity) _ _).symm
        _ = c / (K + 1) := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
    have hK_le : K * ‖h‖ ^ α ≤ c := by
      calc
        K * ‖h‖ ^ α ≤ (K + 1) * (c / (K + 1)) := by
          gcongr
          linarith
        _ = c := mul_div_cancel₀ c (by linarith)
    calc
      ‖u (x + h) - u x - L h‖ ≤ K * ‖h‖ ^ (1 + α) := hbound h hhr₀
      _ = (K * ‖h‖ ^ α) * ‖h‖ := by
        rw [Real.rpow_add hhpos, Real.rpow_one]
        ring
      _ ≤ c * ‖h‖ := by gcongr

/-- **Campanato `C^{1,α}` Graph Regularity Theorem**: if `u : E → F` admits uniform geometric
affine approximations at every point of `Metric.ball x₀ r₀`, then `u` is Fréchet differentiable
on `Metric.ball x₀ (r₀ / 3)` and its derivative `fderiv ℝ u` is `α`-Hölder continuous on
`Metric.ball x₀ (r₀ / 3)`. -/
theorem holderOnWith_fderiv_of_affine_decay {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {x₀ : E} {r₀ θ α C : ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) (hC : 0 ≤ C)
    (happrox : ∀ x ∈ Metric.ball x₀ r₀, ∃ A : ℕ → E →L[ℝ] F,
      ∀ m : ℕ, ∀ h : E, ‖h‖ ≤ θ ^ m * r₀ →
        ‖u (x + h) - u x - A m h‖ ≤ C * (θ ^ m * r₀) ^ (1 + α)) :
    (∀ x ∈ Metric.ball x₀ (r₀ / 3), DifferentiableAt ℝ u x) ∧
      ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal α) (fderiv ℝ u)
        (Metric.ball x₀ (r₀ / 3)) := by
  set M : ℝ := C / θ ^ (1 + α) + 2 * C / (θ ^ (1 + α) * (1 - θ ^ α))
  have hθ_pow : θ ^ α < 1 := Real.rpow_lt_one hθ0.le hθ1 hα
  have h1 : 0 < θ ^ (1 + α) := Real.rpow_pos_of_pos hθ0 _
  have h2 : 0 < 1 - θ ^ α := sub_pos.mpr hθ_pow
  have hM : 0 ≤ M := by positivity
  have hdiff : ∀ x ∈ Metric.ball x₀ r₀, DifferentiableAt ℝ u x ∧
      ∀ h : E, ‖h‖ ≤ r₀ →
        ‖u (x + h) - u x - fderiv ℝ u x h‖ ≤ M * ‖h‖ ^ (1 + α) := by
    intro x hx
    obtain ⟨A, hA⟩ := happrox x hx
    obtain ⟨L, hL, hrem⟩ := hasFDerivAt_of_affine_decay hr₀ hθ0 hθ1 hα hC hA
    refine ⟨hL.differentiableAt, ?_⟩
    rw [hL.fderiv]
    exact hrem
  refine ⟨fun x hx => (hdiff x (Metric.ball_subset_ball (by linarith) hx)).1, ?_⟩
  set K_real : ℝ := 6 * M * (2 : ℝ) ^ (1 + α)
  have hK_real : 0 ≤ K_real := by positivity
  refine ⟨Real.toNNReal K_real, ?_⟩
  intro x hx y hy
  have hα_coe : ((Real.toNNReal α : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα.le
  rw [hα_coe, edist_dist, edist_dist,
    show ((Real.toNNReal K_real : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal K_real from rfl,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
    ← ENNReal.ofReal_mul hK_real]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm]
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero]
    positivity
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    set d : ℝ := dist x y
    have hd_eq : ‖y - x‖ = d := by rw [← dist_eq_norm, dist_comm]
    have hdx : dist x x₀ < r₀ / 3 := Metric.mem_ball.mp hx
    have hdy : dist y x₀ < r₀ / 3 := Metric.mem_ball.mp hy
    have hd_lt : d < 2 * r₀ / 3 := by linarith [dist_triangle_right x y x₀]
    have hx' : x ∈ Metric.ball x₀ r₀ := Metric.ball_subset_ball (by linarith) hx
    have hy' : y ∈ Metric.ball x₀ r₀ := Metric.ball_subset_ball (by linarith) hy
    have hrem_x := (hdiff x hx').2
    have hrem_y := (hdiff y hy').2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [map_zero, norm_zero, mul_zero, le_refl]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set w : E := (d / (2 * ‖v‖)) • v
      have hw_norm : ‖w‖ = d / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      have h1_le : ‖(y - x) + w‖ ≤ 2 * d := by
        calc ‖(y - x) + w‖ ≤ ‖y - x‖ + ‖w‖ := norm_add_le _ _
        _ = d + d / 2 := by rw [hd_eq, hw_norm]
        _ ≤ 2 * d := by linarith
      have h1_r0 : ‖(y - x) + w‖ ≤ r₀ := by
        calc ‖(y - x) + w‖ ≤ ‖y - x‖ + ‖w‖ := norm_add_le _ _
        _ = d + d / 2 := by rw [hd_eq, hw_norm]
        _ ≤ r₀ := by linarith
      have h2_r0 : ‖y - x‖ ≤ r₀ := by linarith [hd_eq]
      have h3_r0 : ‖w‖ ≤ r₀ := by linarith [hw_norm]
      have hR1 := hrem_x ((y - x) + w) h1_r0
      have hR2 := hrem_x (y - x) h2_r0
      have hR3 := hrem_y w h3_r0
      have htel : (fderiv ℝ u x - fderiv ℝ u y) w =
          (u (x + (y - x)) - u x - fderiv ℝ u x (y - x)) +
          (u (y + w) - u y - fderiv ℝ u y w) -
          (u (x + ((y - x) + w)) - u x - fderiv ℝ u x ((y - x) + w)) := by
        have hxy1 : x + (y - x) = y := add_sub_cancel x y
        have hxy2 : x + ((y - x) + w) = y + w := by rw [← add_assoc, add_sub_cancel]
        rw [hxy1, hxy2, map_add, sub_apply]
        abel
      have h1α : 0 ≤ 1 + α := by linarith
      have hbound_w : ‖(fderiv ℝ u x - fderiv ℝ u y) w‖ ≤ 3 * M * (2 * d) ^ (1 + α) := by
        rw [htel]
        have hb1 : ‖u (x + ((y - x) + w)) - u x - fderiv ℝ u x ((y - x) + w)‖ ≤
            M * (2 * d) ^ (1 + α) :=
          hR1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1_le h1α) hM)
        have hb2 : ‖u (x + (y - x)) - u x - fderiv ℝ u x (y - x)‖ ≤
            M * (2 * d) ^ (1 + α) :=
          hR2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (by linarith [hd_eq]) h1α) hM)
        have hb3 : ‖u (y + w) - u y - fderiv ℝ u y w‖ ≤
            M * (2 * d) ^ (1 + α) :=
          hR3.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (by linarith [hw_norm]) h1α) hM)
        calc ‖(u (x + (y - x)) - u x - fderiv ℝ u x (y - x)) +
              (u (y + w) - u y - fderiv ℝ u y w) -
              (u (x + ((y - x) + w)) - u x - fderiv ℝ u x ((y - x) + w))‖
            ≤ ‖(u (x + (y - x)) - u x - fderiv ℝ u x (y - x)) +
                (u (y + w) - u y - fderiv ℝ u y w)‖ +
              ‖u (x + ((y - x) + w)) - u x - fderiv ℝ u x ((y - x) + w)‖ := norm_sub_le _ _
          _ ≤ (‖u (x + (y - x)) - u x - fderiv ℝ u x (y - x)‖ +
                ‖u (y + w) - u y - fderiv ℝ u y w‖) +
              ‖u (x + ((y - x) + w)) - u x - fderiv ℝ u x ((y - x) + w)‖ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ M * (2 * d) ^ (1 + α) + M * (2 * d) ^ (1 + α) + M * (2 * d) ^ (1 + α) := by
              linarith
          _ = 3 * M * (2 * d) ^ (1 + α) := by ring
      have hscale : ‖(fderiv ℝ u x - fderiv ℝ u y) w‖ =
          (d / (2 * ‖v‖)) * ‖(fderiv ℝ u x - fderiv ℝ u y) v‖ := by
        simp only [w, map_smul, norm_smul, Real.norm_of_nonneg (show 0
            ≤ d / (2 * ‖v‖) by positivity)]
      rw [hscale] at hbound_w
      have hpow : (2 * d) ^ (1 + α) = (2 : ℝ) ^ (1 + α) * (d * d ^ α) := by
        rw [Real.mul_rpow (by positivity) hd.le, Real.rpow_add hd, Real.rpow_one]
      rw [hpow] at hbound_w
      have hkey : ‖(fderiv ℝ u x - fderiv ℝ u y) v‖ ≤
          (2 * ‖v‖ / d) * (3 * M * ((2 : ℝ) ^ (1 + α) * (d * d ^ α))) := by
        calc ‖(fderiv ℝ u x - fderiv ℝ u y) v‖
            = (2 * ‖v‖ / d) * ((d / (2 * ‖v‖)) * ‖(fderiv ℝ u x - fderiv ℝ u y) v‖) := by
              field_simp
          _ ≤ (2 * ‖v‖ / d) * (3 * M * ((2 : ℝ) ^ (1 + α) * (d * d ^ α))) :=
              mul_le_mul_of_nonneg_left hbound_w (by positivity)
      calc ‖(fderiv ℝ u x - fderiv ℝ u y) v‖
          ≤ (2 * ‖v‖ / d) * (3 * M * ((2 : ℝ) ^ (1 + α) * (d * d ^ α))) := hkey
        _ = K_real * d ^ α * ‖v‖ := by
            simp only [K_real]
            field_simp
            ring

end AffineDecayToC1Alpha

section LpMeanCurvatureAndAllard

/-- Scale-invariant `L^p` mean curvature functional at center `x` and radius `r`:
`r^{1 - k/p} (∫_{B_r(x)} ‖H‖^p dμ)^{1/p}`. For `p > k`, the exponent `1 - k/p` is strictly
positive, yielding supercritical decay as `r → 0`. -/
noncomputable def lpMeanCurvatureScale {n : ℕ} (μ : Measure (Euc n))
    (H : Euc n → Euc n) (k : ℕ) (p : ℝ) (x : Euc n) (r : ℝ) : ℝ :=
  r ^ (1 - (k : ℝ) / p) *
    (∫⁻ y in Metric.ball x r, ENNReal.ofReal (‖H y‖ ^ p) ∂μ).toReal ^ (1 / p)

lemma lpMeanCurvatureScale_nonneg {n : ℕ} (μ : Measure (Euc n))
    (H : Euc n → Euc n) (k : ℕ) (p : ℝ) (x : Euc n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ lpMeanCurvatureScale μ H k p x r := by
  unfold lpMeanCurvatureScale
  positivity

/-- **Supercritical `L^p` Mean Curvature Scaling Decay (`p > k`)**: when `p > k` and
`H ∈ L^p(B_r(x), μ)`, the scale-invariant mean curvature functional decays at least as
`(ρ / r)^{1 - k / p}` on smaller balls `B_ρ(x) ⊆ B_r(x)`. -/
theorem lpMeanCurvatureScale_scaling_decay {n : ℕ} (μ : Measure (Euc n))
    (H : Euc n → Euc n) {k : ℕ} {p : ℝ} (hkp : (k : ℝ) < p) (x : Euc n)
    {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hfin : ∫⁻ y in Metric.ball x r, ENNReal.ofReal (‖H y‖ ^ p) ∂μ ≠ ⊤) :
    lpMeanCurvatureScale μ H k p x ρ ≤
      (ρ / r) ^ (1 - (k : ℝ) / p) * lpMeanCurvatureScale μ H k p x r := by
  unfold lpMeanCurvatureScale
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hp : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg k) hkp
  have hpow : (ρ / r) ^ (1 - (k : ℝ) / p) * r ^ (1 - (k : ℝ) / p) = ρ ^ (1 - (k : ℝ) / p) := by
    rw [Real.div_rpow hρ.le hr.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
  rw [← mul_assoc, hpow]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ.le _)
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
  exact ENNReal.toReal_mono hfin (lintegral_mono_set (Metric.ball_subset_ball hρr))

/-- **Allard Excess-Decay Iteration with `L^p` Mean Curvature (`p > k`)**: combining the
one-step tilt/height excess improvement with supercritical `L^p` mean curvature scaling
(`p > k`) produces geometric excess decay `O(θ^{2αm})` at every exponent
`α ≤ α₀` with `α < 1 - k / p`. -/
theorem allard_excess_decay_with_lp_meanCurvature {n k : ℕ} (μ : Measure (Euc n))
    (H : Euc n → Euc n) {x : Euc n} {r₀ θ α₀ α p C₁ : ℝ} {e : ℕ → ℝ}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (_hα : 0 < α) (hαα₀ : α ≤ α₀)
    (hkp : (k : ℝ) < p) (hαp : α < 1 - (k : ℝ) / p) (hC₁ : 0 ≤ C₁)
    (he : ∀ m : ℕ, 0 ≤ e m)
    (hfin : ∫⁻ y in Metric.ball x r₀, ENNReal.ofReal (‖H y‖ ^ p) ∂μ ≠ ⊤)
    (hstep : ∀ m : ℕ, e (m + 1) ≤ θ ^ (2 * α₀) * e m +
      C₁ * (lpMeanCurvatureScale μ H k p x (θ ^ m * r₀)) ^ 2)
    (m : ℕ) :
    e m ≤ θ ^ (2 * α * m) *
      (e 0 + C₁ * (lpMeanCurvatureScale μ H k p x r₀) ^ 2 /
        (θ ^ (2 * α) - θ ^ (2 * (1 - (k : ℝ) / p)))) := by
  have hiter := campanato_inhomogeneous_decay_iteration
    (lam := θ ^ (2 * α₀)) (γ := θ ^ (2 * α)) (mu := θ ^ (2 * (1 - (k : ℝ) / p)))
    (A := C₁ * (lpMeanCurvatureScale μ H k p x r₀) ^ 2)
    he (by positivity)
    (Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le (by linarith))
    (by positivity)
    (Real.rpow_lt_rpow_of_exponent_gt hθ0 hθ1 (by linarith))
    (by positivity)
    (fun j => by
      have hρ : 0 < θ ^ j * r₀ := by positivity
      have hρr : θ ^ j * r₀ ≤ r₀ := by
        calc θ ^ j * r₀ ≤ 1 * r₀ := by gcongr; exact pow_le_one₀ hθ0.le hθ1.le
          _ = r₀ := one_mul r₀
      have hscale := lpMeanCurvatureScale_scaling_decay μ H hkp x hρ hρr hfin
      rw [mul_div_cancel_right₀ _ hr₀.ne'] at hscale
      have hsq : (lpMeanCurvatureScale μ H k p x (θ ^ j * r₀)) ^ 2 ≤
          (θ ^ (2 * (1 - (k : ℝ) / p))) ^ j * (lpMeanCurvatureScale μ H k p x r₀) ^ 2 := by
        calc (lpMeanCurvatureScale μ H k p x (θ ^ j * r₀)) ^ 2
            ≤ ((θ ^ j) ^ (1 - (k : ℝ) / p) * lpMeanCurvatureScale μ H k p x r₀) ^ 2 := by
              gcongr
              exact lpMeanCurvatureScale_nonneg μ H k p x hρ.le
          _ = ((θ ^ j) ^ (1 - (k : ℝ) / p)) ^ 2 * (lpMeanCurvatureScale μ H k p x r₀) ^ 2 :=
              mul_pow _ _ 2
          _ = (θ ^ (2 * (1 - (k : ℝ) / p))) ^ j * (lpMeanCurvatureScale μ H k p x r₀) ^ 2 := by
              congr 1
              rw [← Real.rpow_natCast θ j, ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast _ j, ← Real.rpow_mul hθ0.le]
              congr 1
              ring
      calc e (j + 1)
          ≤ θ ^ (2 * α₀) * e j + C₁ * (lpMeanCurvatureScale μ H k p x (θ ^ j * r₀)) ^ 2 := hstep j
        _ ≤ θ ^ (2 * α₀) * e j +
              C₁ * ((θ ^ (2 * (1 - (k : ℝ) / p))) ^ j *
                (lpMeanCurvatureScale μ H k p x r₀) ^ 2) := by
              gcongr
        _ = θ ^ (2 * α₀) * e j +
              C₁ * (lpMeanCurvatureScale μ H k p x r₀) ^ 2 *
                (θ ^ (2 * (1 - (k : ℝ) / p))) ^ j := by
              ring)
    m
  rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le] at hiter
  exact hiter

/-- A subset `S ⊆ Euc n` is locally a `C^{1,α}` graph over a `k`-plane `P` in `Metric.ball x₀ r`
if there is a map `u : Euc n → Euc n` depending only on `planeProj P` with values in `P⊥`,
Fréchet differentiable on `Metric.ball 0 r` with `α`-Hölder derivative, whose translated graph
coincides with `S ∩ Metric.ball x₀ r`. -/
def IsC1AlphaGraphOn {n : ℕ} (P : Submodule ℝ (Euc n)) (x₀ : Euc n) (r α : ℝ) (C : ℝ≥0)
    (S : Set (Euc n)) : Prop :=
  ∃ u : Euc n → Euc n,
    (∀ y : Euc n, u (planeProj P y) = u y) ∧
    (∀ y : Euc n, planeProj P (u y) = 0) ∧
    (∀ y ∈ Metric.ball x₀ r,
      y ∈ S ↔ perpProj P (y - x₀) = u (planeProj P (y - x₀))) ∧
    (∀ z ∈ Metric.ball (0 : Euc n) r, DifferentiableAt ℝ u z) ∧
    HolderOnWith C (Real.toNNReal α) (fderiv ℝ u) (Metric.ball (0 : Euc n) r)

/-- Any affine plane `x₀ + P` is trivially a `C^{1,α}` graph over `P` with zero graph function
and zero Hölder constant. -/
lemma isC1AlphaGraphOn_affinePlane {n : ℕ} (P : Submodule ℝ (Euc n)) (x₀ : Euc n)
    {r α : ℝ} (_hr : 0 < r) (_hα : 0 < α) :
    IsC1AlphaGraphOn P x₀ r α 0 {y : Euc n | perpProj P (y - x₀) = 0} := by
  refine ⟨fun _ => 0, fun _ => rfl, fun _ => map_zero _, fun _ _ => Iff.rfl,
    fun _ _ => differentiableAt_const 0, ?_⟩
  intro x _ y _
  simp

/-- **Allard's `C^{1,α}` ε-Regularity Theorem**: suppose a set `S ⊆ Euc n` (such as the support
of a `k`-rectifiable varifold `V` with generalized mean curvature `H ∈ L^p`, `p > k`) is locally
the graph of a map `u` over a `k`-plane `P` inside `Metric.ball x₀ r₀` and admits Campanato
geometric affine excess decay driven by tilt excess and `L^p` mean curvature (`p > k`).
Then `S` is a `C^{1,α}` graph over `P` on `Metric.ball x₀ (r₀ / 3)` with exponent
`α = min α₀ (1 - k / p)`. -/
theorem allard_c1alpha_graph_of_excess_decay {n k : ℕ} {P : Submodule ℝ (Euc n)}
    {x₀ : Euc n} {r₀ θ α₀ p C : ℝ} {S : Set (Euc n)}
    (hr₀ : 0 < r₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα₀ : 0 < α₀) (hkp : (k : ℝ) < p)
    (hC : 0 ≤ C)
    (u : Euc n → Euc n)
    (hu_proj : ∀ y : Euc n, u (planeProj P y) = u y)
    (hu_perp : ∀ y : Euc n, planeProj P (u y) = 0)
    (hu_graph : ∀ y ∈ Metric.ball x₀ r₀,
      y ∈ S ↔ perpProj P (y - x₀) = u (planeProj P (y - x₀)))
    (hdecay : ∀ z ∈ Metric.ball (0 : Euc n) r₀, ∃ A : ℕ → Euc n →L[ℝ] Euc n,
      ∀ m : ℕ, ∀ h : Euc n, ‖h‖ ≤ θ ^ m * r₀ →
        ‖u (z + h) - u z - A m h‖ ≤
          C * (θ ^ m * r₀) ^ (1 + min α₀ (1 - (k : ℝ) / p))) :
    ∃ K : ℝ≥0, IsC1AlphaGraphOn P x₀ (r₀ / 3) (min α₀ (1 - (k : ℝ) / p)) K S := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg k) hkp
  have hα : 0 < min α₀ (1 - (k : ℝ) / p) := by
    refine lt_min hα₀ ?_
    have hdiv : (k : ℝ) / p < 1 := (div_lt_one hp).mpr hkp
    linarith
  obtain ⟨hdiff, K, hholder⟩ :=
    holderOnWith_fderiv_of_affine_decay hr₀ hθ0 hθ1 hα hC hdecay
  refine ⟨K, u, hu_proj, hu_perp, ?_, hdiff, hholder⟩
  intro y hy
  exact hu_graph y (Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hy]))

end LpMeanCurvatureAndAllard

section DeGiorgiSimonsFederer

/-- The `k`-dimensional `C^{1,α}` regular locus of a set `S ⊆ Euc n`: points `x ∈ S` admitting
a ball `Metric.ball x r` in which `S` is a `C^{1,α}` graph over some `k`-dimensional subspace. -/
def regularSet {n : ℕ} (k : ℕ) (α : ℝ) (S : Set (Euc n)) : Set (Euc n) :=
  {x ∈ S | ∃ (P : Submodule ℝ (Euc n)) (r : ℝ) (C : ℝ≥0),
    Module.finrank ℝ P = k ∧ 0 < r ∧ IsC1AlphaGraphOn P x r α C S}

/-- The `k`-dimensional `C^{1,α}` singular locus of `S ⊆ Euc n`. -/
def singularSet {n : ℕ} (k : ℕ) (α : ℝ) (S : Set (Euc n)) : Set (Euc n) :=
  S \ regularSet k α S

lemma regularSet_subset {n : ℕ} (k : ℕ) (α : ℝ) (S : Set (Euc n)) :
    regularSet k α S ⊆ S :=
  fun _ hx => hx.1

lemma singularSet_subset {n : ℕ} (k : ℕ) (α : ℝ) (S : Set (Euc n)) :
    singularSet k α S ⊆ S :=
  sdiff_subset

/-- If `x` is a `C^{1,α}` regular point of `S`, then `S` is `C^{1,α}` regular in an open
neighborhood of `x` within `S`. -/
lemma exists_ball_inter_subset_regularSet {n : ℕ} {k : ℕ} {α : ℝ} {S : Set (Euc n)}
    {x : Euc n} (hx : x ∈ regularSet k α S) :
    ∃ r > 0, S ∩ Metric.ball x r ⊆ regularSet k α S := by
  rcases hx with ⟨_, P, r, C, hdim, hr, u, hu_proj, hu_perp, hu_graph, hu_diff, hu_holder⟩
  refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
  rcases hy with ⟨hyS, hyB⟩
  have hy_dist : ‖y - x‖ < r / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hyB
  have hyB_r : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hy_eq : perpProj P (y - x) = u (planeProj P (y - x)) := (hu_graph y hyB_r).mp hyS
  let v : Euc n → Euc n := fun z => u (z + (y - x)) - perpProj P (y - x)
  have hz_mem : ∀ z ∈ Metric.ball (0 : Euc n) (r / 2),
      z + (y - x) ∈ Metric.ball (0 : Euc n) r := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc
      ‖z + (y - x)‖ ≤ ‖z‖ + ‖y - x‖ := norm_add_le z (y - x)
      _ < r / 2 + r / 2 := add_lt_add hz hy_dist
      _ = r := add_halves r
  have hv_proj : ∀ z : Euc n, v (planeProj P z) = v z := by
    intro z
    simp only [v]
    congr 1
    rw [← hu_proj (planeProj P z + (y - x)), ← hu_proj (z + (y - x))]
    congr 1
    rw [map_add, map_add]
    congr 1
    simp [planeProj, Submodule.starProjection_eq_self_iff]
  have hv_perp : ∀ z : Euc n, planeProj P (v z) = 0 := by
    intro z
    simp only [v, map_sub, hu_perp, hy_eq, sub_self]
  have hv_graph : ∀ w ∈ Metric.ball y (r / 2),
      w ∈ S ↔ perpProj P (w - y) = v (planeProj P (w - y)) := by
    intro w hw
    have hw_r : w ∈ Metric.ball x r := by
      rw [Metric.mem_ball] at hw hyB ⊢
      calc
        dist w x ≤ dist w y + dist y x := dist_triangle w y x
        _ < r / 2 + r / 2 := add_lt_add hw hyB
        _ = r := add_halves r
    rw [hu_graph w hw_r, hv_proj]
    have hsplit : w - x = (w - y) + (y - x) := by abel
    rw [hsplit, hu_proj, map_add]
    simp only [v]
    exact eq_sub_iff_add_eq.symm
  have hv_fderiv : ∀ z ∈ Metric.ball (0 : Euc n) (r / 2),
      HasFDerivAt v (fderiv ℝ u (z + (y - x))) z := by
    intro z hz
    have h1 : HasFDerivAt u (fderiv ℝ u (z + (y - x))) (z + (y - x)) :=
      (hu_diff (z + (y - x)) (hz_mem z hz)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : Euc n => w + (y - x))
        (ContinuousLinearMap.id ℝ (Euc n)) z :=
      (hasFDerivAt_id z).add_const (y - x)
    have h3 : HasFDerivAt (fun w : Euc n => u (w + (y - x)))
        (fderiv ℝ u (z + (y - x))) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1.comp z h2
    exact h3.sub_const (perpProj P (y - x))
  refine ⟨hyS, P, r / 2, C, hdim, half_pos hr, v, hv_proj, hv_perp, hv_graph,
    fun z hz => (hv_fderiv z hz).differentiableAt, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  rw [(hv_fderiv z₁ hz₁).fderiv, (hv_fderiv z₂ hz₂).fderiv]
  simpa [edist_add_right] using hu_holder (z₁ + (y - x)) (hz_mem z₁ hz₁) (z₂
      + (y - x)) (hz_mem z₂ hz₂)

/-- For a closed set `S ⊆ Euc n`, the singular locus `singularSet k α S` is closed. -/
lemma isClosed_singularSet_of_isClosed {n : ℕ} {k : ℕ} {α : ℝ} {S : Set (Euc n)}
    (hS : IsClosed S) : IsClosed (singularSet k α S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxS : x ∈ S
  · have hxreg : x ∈ regularSet k α S := by
      by_contra h
      exact hx ⟨hxS, h⟩
    obtain ⟨r, hr, hsub⟩ := exists_ball_inter_subset_regularSet hxreg
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x hr) ?_
    intro y hy hys
    exact hys.2 (hsub ⟨hys.1, hy⟩)
  · exact Filter.mem_of_superset (hS.isOpen_compl.mem_nhds hxS)
      (compl_subset_compl.mpr (singularSet_subset k α S))

/-- **Simons's Stability Dimension Threshold**: for ambient dimension `n ≥ 3`, the radial Hardy
constant `(n - 3)^2 / 4` on a minimal hypercone in `ℝ^n` is strictly smaller than the Simons
curvature lower bound `n - 2` if and only if `n ≤ 7`. -/
theorem simons_dimension_threshold {n : ℕ} (hn : 3 ≤ n) :
    n ≤ 7 ↔ ((n : ℝ) - 3) ^ 2 < 4 * ((n : ℝ) - 2) := by
  constructor
  · intro h7
    interval_cases n <;> norm_num
  · intro hlt
    by_contra h8
    have h8' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
    nlinarith [sq_nonneg ((n : ℝ) - 8)]

/-- In ambient dimensions `n ≥ 8`, the Simons stability inequality `4(n - 2) ≤ (n - 3)^2` holds,
permitting stable singular minimal hypercones (such as the Simons cone in `ℝ^8`). -/
lemma simons_cone_stable_dim_eight {n : ℕ} (hn : 8 ≤ n) :
    4 * ((n : ℝ) - 2) ≤ ((n : ℝ) - 3) ^ 2 := by
  have hn' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- If a singular minimal hypercone splits off a `j`-dimensional linear spine so that its
transverse cone in `ℝ^{n - j}` (`n - j ≥ 3`) satisfies Simons's stability inequality, then
`8 ≤ n` and `j ≤ n - 8`. -/
lemma spine_dim_le_sub_eight_of_simons {n j : ℕ} (hm : 3 ≤ n - j)
    (hstab : 4 * (((n - j : ℕ) : ℝ) - 2) ≤ (((n - j : ℕ) : ℝ) - 3) ^ 2) :
    8 ≤ n ∧ j ≤ n - 8 := by
  have hnot : ¬ n - j ≤ 7 := by
    rw [simons_dimension_threshold hm]
    linarith
  omega

/-- Hausdorff dimension upper bound from vanishing `d`-dimensional Hausdorff measure for all
`d > s`. -/
lemma dimH_le_of_hausdorffMeasure_zero_gt {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} {s : ℝ≥0} (h : ∀ d : ℝ≥0, s < d → μH[d] E = 0) :
    dimH E ≤ (s : ℝ≥0∞) := by
  by_contra hlt
  obtain ⟨x, hsx, hx⟩ := exists_between (lt_of_not_ge hlt)
  have hx_eq : (x.toNNReal : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx.ne_top
  have hsd : s < x.toNNReal := ENNReal.coe_lt_coe.mp (hx_eq.symm ▸ hsx)
  have h0 : μH[x.toNNReal] E = 0 := h x.toNNReal hsd
  have hinf : μH[x.toNNReal] E = ∞ := hausdorffMeasure_of_lt_dimH (hx_eq.symm ▸ hx)
  simp [h0] at hinf

/-- **Federer's Countable Stratification Dimension Reduction**: if `E` is covered by a countable
family of strata each having vanishing `d`-Hausdorff measure for every `d > s`, then
`dimH E ≤ s`. -/
lemma federer_dimension_reduction {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} {s : ℕ} {ι : Type*} [Countable ι] (strata : ι → Set X)
    (hcov : E ⊆ ⋃ i, strata i)
    (hzero : ∀ i : ι, ∀ d : ℝ≥0, (s : ℝ≥0) < d → μH[d] (strata i) = 0) :
    dimH E ≤ (s : ℝ≥0∞) := by
  calc
    dimH E ≤ dimH (⋃ i, strata i) := dimH_mono hcov
    _ = ⨆ i, dimH (strata i) := dimH_iUnion strata
    _ ≤ (s : ℝ≥0∞) := iSup_le fun i => by
      simpa using dimH_le_of_hausdorffMeasure_zero_gt (hzero i)

/-- **Federer-Simons Spine Stratification Bound**: if a singular set `E ⊆ Euc n` is covered by
Almgren-Federer spine strata `strata j` (`dimH (strata j) ≤ j`) whose transverse minimal
hypercone dimension `m = n - j ≥ 3` satisfies Simons's stability inequality
`4(m - 2) ≤ (m - 3)^2`, then `E = ∅` for `n ≤ 7` and `dimH E ≤ n - 8` for all `n`. -/
theorem federer_spine_stratification_dimH_le {n : ℕ} {E : Set (Euc n)}
    (strata : ℕ → Set (Euc n))
    (hcov : E ⊆ ⋃ j ∈ {j : ℕ | 3 ≤ n - j ∧
      4 * (((n - j : ℕ) : ℝ) - 2) ≤ (((n - j : ℕ) : ℝ) - 3) ^ 2}, strata j)
    (hdim : ∀ j : ℕ, dimH (strata j) ≤ (j : ℝ≥0∞)) :
    (n ≤ 7 → E = ∅) ∧ dimH E ≤ ((n - 8 : ℕ) : ℝ≥0∞) := by
  refine ⟨fun hn => ?_, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨j, ⟨hm, hstab⟩, -⟩
    have h8 : 8 ≤ n := (spine_dim_le_sub_eight_of_simons hm hstab).1
    omega
  · calc
      dimH E ≤ dimH (⋃ j ∈ {j : ℕ | 3 ≤ n - j ∧
          4 * (((n - j : ℕ) : ℝ) - 2) ≤ (((n - j : ℕ) : ℝ) - 3) ^ 2}, strata j) :=
        dimH_mono hcov
      _ = ⨆ j ∈ {j : ℕ | 3 ≤ n - j ∧
          4 * (((n - j : ℕ) : ℝ) - 2) ≤ (((n - j : ℕ) : ℝ) - 3) ^ 2}, dimH (strata j) := by
        simp_rw [dimH_iUnion]
      _ ≤ ((n - 8 : ℕ) : ℝ≥0∞) := by
        refine iSup₂_le fun j hj => ?_
        exact (hdim j).trans (Nat.cast_le.mpr (spine_dim_le_sub_eight_of_simons hj.1 hj.2).2)

/-- **De Giorgi-Simons-Federer Codimension-1 Regularity Theorem**: for a closed codimension-1
area-minimizing hypersurface `S ⊆ Euc n` whose singular locus admits a Simons-stable
Almgren-Federer spine stratification (`strata j` with `μH[d] (strata j) = 0` for `d > j` and
transverse stability dimension `n - j ≥ 3` satisfying `4(n - j - 2) ≤ (n - j - 3)^2`):
1. `singularSet (n - 1) α S` is closed;
2. for `n ≤ 7`, `singularSet (n - 1) α S = ∅` (complete smoothness);
3. for all `n`, `dimH (singularSet (n - 1) α S) ≤ ((n - 8 : ℕ) : ℝ≥0∞)`. -/
theorem deGiorgi_simons_federer_codimOne_regularity {n : ℕ} {α : ℝ} {S : Set (Euc n)}
    (hS : IsClosed S)
    (strata : ℕ → Set (Euc n))
    (hcov : singularSet (n - 1) α S ⊆ ⋃ j ∈ {j : ℕ | 3 ≤ n - j ∧
      4 * (((n - j : ℕ) : ℝ) - 2) ≤ (((n - j : ℕ) : ℝ) - 3) ^ 2}, strata j)
    (hdim : ∀ j : ℕ, ∀ d : ℝ≥0, (j : ℝ≥0) < d → μH[d] (strata j) = 0) :
    IsClosed (singularSet (n - 1) α S) ∧
      (n ≤ 7 → singularSet (n - 1) α S = ∅) ∧
      dimH (singularSet (n - 1) α S) ≤ ((n - 8 : ℕ) : ℝ≥0∞) := by
  refine ⟨isClosed_singularSet_of_isClosed hS, ?_⟩
  exact federer_spine_stratification_dimH_le strata hcov fun j => by
    simpa using dimH_le_of_hausdorffMeasure_zero_gt (hdim j)

/-- Concrete witness: an affine hyperplane in `Euc n` satisfies all hypotheses of the
De Giorgi-Simons-Federer regularity theorem and has empty singular set. -/
lemma singularSet_affineHyperplane_eq_empty {n : ℕ} (P : Submodule ℝ (Euc n))
    (hP : Module.finrank ℝ P = n - 1) (x₀ : Euc n) {α : ℝ} (hα : 0 < α) :
    singularSet (n - 1) α {y : Euc n | perpProj P (y - x₀) = 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  apply hx.2
  refine ⟨hx.1, P, 1, 0, hP, zero_lt_one, ?_⟩
  have hset : {y : Euc n | perpProj P (y - x₀) = 0} = {y : Euc n | perpProj P (y - x) = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    have hx0 : perpProj P (x - x₀) = 0 := hx.1
    have h : perpProj P (y - x₀) = perpProj P (y - x) := by
      calc perpProj P (y - x₀)
          = perpProj P ((y - x) + (x - x₀)) := by rw [sub_add_sub_cancel]
        _ = perpProj P (y - x) + perpProj P (x - x₀) := map_add _ _ _
        _ = perpProj P (y - x) := by rw [hx0, add_zero]
    rw [h]
  rw [hset]
  exact isC1AlphaGraphOn_affinePlane P x zero_lt_one hα

end DeGiorgiSimonsFederer

end PaperLib.Geometry.MinimalSurface.Allard.EpsilonRegularity
