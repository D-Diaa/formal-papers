module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Tactic
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimateCore1
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolationCore1

/-!
# Baker's Auxiliary Function, Analytic Extrapolation, and Kummer Descent

This module formalizes the three core mechanisms of Baker's method for linear forms in
logarithms of algebraic numbers:

1. **Construction of the auxiliary polynomial via Siegel's lemma**: given degree bounds
   `(D₀, D)`, vanishing parameters `(S, T)`, and algebraic/integer data `(w, α)`, construct
   a nonzero polynomial `P ∈ GroupPoly n R` vanishing to order `T` at `s = 0, …, S - 1`
   along the tangent direction `(1, w)` with explicit height bounds, together with its
   associated entire auxiliary function `bakerAuxFunc`.
2. **Analytic extrapolation via Schwarz's lemma and Cauchy estimates**: prove a multiple-zero
   Schwarz lemma on disks, Cauchy's estimate for iterated derivatives, and combine them with
   Liouville's inequality to enlarge the vanishing set `(S, T) ↦ (S', T')` of the auxiliary
   polynomial even under small perturbations from a linear form in logarithms, connecting
   directly to multiplicity estimates.
3. **Kummer-theoretic prime-division descent**: formalize `p`-th power independence, prove
   that adjoining a `p`-th root of a non-`p`-th-power forces `p ∣ [L : K]`, and establish
   strict prime-division descent on exponent vectors of linear forms in logarithms.
-/

@[expose] public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolation

open scoped BigOperators
open NumberField
open PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
open PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate

/-!
## Part I: Baker's Auxiliary Function and Siegel Construction
-/

/-- Upper bound for `‖vanishingFactor Z T z‖` on `closedBall 0 r` when `Z ⊆ closedBall 0 r`. -/
lemma norm_vanishingFactor_le_closedBall (Z : Finset ℂ) (T : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hZ : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) r) (z : ℂ)
    (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖vanishingFactor Z T z‖ ≤ (2 * r) ^ (T * Z.card) := by
  unfold vanishingFactor
  rw [norm_prod]
  have hz' : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  calc
    ∏ a ∈ Z, ‖(z - a) ^ T‖
      ≤ ∏ _a ∈ Z, (2 * r) ^ T := by
        have hterm : ∀ a ∈ Z, ‖(z - a) ^ T‖ ≤ (2 * r) ^ T := by
          intro a ha
          have ha' : ‖a‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hZ a ha
          rw [norm_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ T
          calc
            ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
            _ ≤ r + r := add_le_add hz' ha'
            _ = 2 * r := by ring
        clear hZ hz hz'
        induction Z using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hterm a (by simp))
            (ih fun b hb => hterm b (by simp [hb]))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (pow_nonneg (by linarith) T)
    _ = (2 * r) ^ (T * Z.card) := by
        rw [Finset.prod_const, ← pow_mul]

/-- Lower bound for `‖vanishingFactor Z T w‖` on `sphere 0 R` when `Z ⊆ closedBall 0 r`
and `r < R`. -/
lemma norm_vanishingFactor_ge_sphere (Z : Finset ℂ) (T : ℕ) (r R : ℝ) (_hr : 0 ≤ r)
    (hrR : r < R) (hZ : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) r) (w : ℂ)
    (hw : w ∈ Metric.sphere (0 : ℂ) R) :
    (R - r) ^ (T * Z.card) ≤ ‖vanishingFactor Z T w‖ := by
  unfold vanishingFactor
  rw [norm_prod, pow_mul, ← Finset.prod_const]
  have hRr : 0 ≤ R - r := by linarith
  have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
  have hterm : ∀ a ∈ Z, (R - r) ^ T ≤ ‖(w - a) ^ T‖ := by
    intro a ha
    rw [norm_pow]
    have ha_norm : ‖a‖ ≤ r := mem_closedBall_zero_iff.mp (hZ a ha)
    have hwa : R - r ≤ ‖w - a‖ := by
      have htri : ‖w‖ - ‖a‖ ≤ ‖w - a‖ := norm_sub_norm_le w a
      linarith
    exact pow_le_pow_left₀ hRr hwa T
  clear hZ
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : (R - r) ^ T ≤ ‖(w - a) ^ T‖ := hterm a (Finset.mem_insert_self a s)
    have h2 : ∏ _ ∈ s, (R - r) ^ T ≤ ∏ x ∈ s, ‖(w - x) ^ T‖ :=
      ih fun x hx => hterm x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => pow_nonneg hRr T) (norm_nonneg _)

/-- **Schwarz's Lemma for Multiple Zeros**:
If an entire function `f : ℂ → ℂ` vanishes to order `T` at every point of a finite set
`Z ⊆ closedBall 0 r` and satisfies `‖f w‖ ≤ M` on `sphere 0 R` (`0 ≤ r < R`), then
`‖f z‖ ≤ M * (2 * r / (R - r)) ^ (T * Z.card)` for all `z ∈ closedBall 0 r`. -/
theorem schwarz_lemma_mult_zeros (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (Z : Finset ℂ) (T : ℕ) (r R M : ℝ) (hr : 0 ≤ r) (hrR : r < R) (_hM : 0 ≤ M)
    (hZ : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) r)
    (hvan : ∀ a ∈ Z, ∀ k < T, iteratedDeriv k f a = 0)
    (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ M)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖f z‖ ≤ M * ((2 * r) / (R - r)) ^ (T * Z.card) := by
  obtain ⟨g, hg, hfg⟩ := exists_holomorphic_quotient_finset f hf Z T hvan
  have hR_pos : 0 < R - r := sub_pos.mpr hrR
  have hpow_pos : 0 < (R - r) ^ (T * Z.card) := pow_pos hR_pos _
  have hg_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖g w‖ ≤ M / (R - r) ^ (T * Z.card) := by
    intro w hw
    have hvf : (R - r) ^ (T * Z.card) ≤ ‖vanishingFactor Z T w‖ :=
      norm_vanishingFactor_ge_sphere Z T r R hr hrR hZ w hw
    rw [le_div_iff₀ hpow_pos]
    calc
      ‖g w‖ * (R - r) ^ (T * Z.card)
        ≤ ‖g w‖ * ‖vanishingFactor Z T w‖ := mul_le_mul_of_nonneg_left hvf (norm_nonneg _)
      _ = ‖vanishingFactor Z T w * g w‖ := by rw [norm_mul, mul_comm]
      _ = ‖f w‖ := by rw [← hfg w]
      _ ≤ M := hbound w hw
  have hg_z : ‖g z‖ ≤ M / (R - r) ^ (T * Z.card) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg.diffContOnCl
    · intro w hw
      exact hg_sphere w (Metric.frontier_ball_subset_sphere hw)
    · exact subset_closure (Metric.closedBall_subset_ball hrR hz)
  have hvf_z : ‖vanishingFactor Z T z‖ ≤ (2 * r) ^ (T * Z.card) :=
    norm_vanishingFactor_le_closedBall Z T r hr hZ z hz
  calc
    ‖f z‖ = ‖vanishingFactor Z T z‖ * ‖g z‖ := by rw [hfg z, norm_mul]
    _ ≤ (2 * r) ^ (T * Z.card) * (M / (R - r) ^ (T * Z.card)) :=
      mul_le_mul hvf_z hg_z (norm_nonneg _) (by positivity)
    _ = M * ((2 * r) / (R - r)) ^ (T * Z.card) := by rw [div_pow]; ring

/-- **Cauchy's Estimate for Iterated Derivatives**:
If an entire function `f : ℂ → ℂ` satisfies `‖f w‖ ≤ M` on `sphere z₀ ρ` (`0 < ρ`), then
`‖iteratedDeriv k f z₀‖ ≤ k! * M / ρ ^ k` for all `k : ℕ`. -/
theorem cauchy_iteratedDeriv_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z₀ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ) (_hM : 0 ≤ M)
    (hbound : ∀ w ∈ Metric.sphere z₀ ρ, ‖f w‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f z₀‖ ≤ (k.factorial : ℝ) * M / ρ ^ k := by
  let R : NNReal := ⟨ρ, hρ.le⟩
  have hR : (0 : NNReal) < R := hρ
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f z₀ R) z₀ R :=
    Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable Set.countable_empty
      hf.continuous.continuousOn (fun z _ => hf z) hR
  have hfac : iteratedDeriv k f z₀
      = (k.factorial : ℂ) * cauchyPowerSeries f z₀ ρ k (fun _ => 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hps.factorial_smul 1 k, nsmul_eq_mul]
    rfl
  rw [hfac, norm_mul, Complex.norm_natCast]
  have hcauchy : ‖cauchyPowerSeries f z₀ ρ k (fun _ => 1)‖ ≤ M / ρ ^ k := by
    rw [cauchyPowerSeries_apply, norm_smul, norm_inv]
    have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
    rw [h2pi]
    have hint : ‖∮ z in C(z₀, ρ), (1 / (z - z₀)) ^ k • (z - z₀)⁻¹ • f z‖ ≤
        2 * Real.pi * ρ * (M / ρ ^ (k + 1)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun z hz => ?_
      have hdist : ‖z - z₀‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_div, norm_one, norm_inv,
          hdist]
      have hfz : ‖f z‖ ≤ M := hbound z hz
      calc
        (1 / ρ) ^ k * (ρ⁻¹ * ‖f z‖) ≤ (1 / ρ) ^ k * (ρ⁻¹ * M) := by gcongr
        _ = M / ρ ^ (k + 1) := by
          rw [one_div, inv_pow, pow_succ]
          field_simp [hρ.ne']
    calc
      (2 * Real.pi)⁻¹ * ‖∮ z in C(z₀, ρ), (1 / (z - z₀)) ^ k • (z - z₀)⁻¹ • f z‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (M / ρ ^ (k + 1))) := by gcongr
      _ = M / ρ ^ k := by
        rw [pow_succ]
        field_simp [Real.pi_pos.ne', hρ.ne']
  calc
    (k.factorial : ℝ) * ‖cauchyPowerSeries f z₀ ρ k (fun _ => 1)‖
      ≤ (k.factorial : ℝ) * (M / ρ ^ k) := by gcongr
    _ = (k.factorial : ℝ) * M / ρ ^ k := by ring

/-- **Analytic Extrapolation Step**:
Combining the multiple-zero Schwarz lemma and Cauchy's derivative bound, an entire function
`f` vanishing to order `T` on `Z ⊆ closedBall 0 r` with `‖f‖ ≤ M` on `sphere 0 R`
(`r + ρ < R`) satisfies an exponentially small derivative bound at every `z₀ ∈ closedBall 0 r`. -/
theorem analytic_extrapolation_step (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (Z : Finset ℂ) (T : ℕ) (r ρ R M : ℝ)
    (hr : 0 ≤ r) (hρ : 0 < ρ) (hR : r + ρ < R) (hM : 0 ≤ M)
    (hZ : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) r)
    (hvan : ∀ a ∈ Z, ∀ k < T, iteratedDeriv k f a = 0)
    (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ M)
    (z₀ : ℂ) (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) r) (k : ℕ) :
    ‖iteratedDeriv k f z₀‖ ≤
      (k.factorial : ℝ) * M / ρ ^ k *
        ((2 * (r + ρ)) / (R - (r + ρ))) ^ (T * Z.card) := by
  have hrρ : 0 ≤ r + ρ := by linarith
  let M' : ℝ := M * ((2 * (r + ρ)) / (R - (r + ρ))) ^ (T * Z.card)
  have hM' : 0 ≤ M' :=
    mul_nonneg hM (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  have hZ' : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) (r + ρ) :=
    fun a ha => Metric.closedBall_subset_closedBall (by linarith) (hZ a ha)
  have hbound' : ∀ w ∈ Metric.sphere z₀ ρ, ‖f w‖ ≤ M' := by
    intro w hw
    have hw' : w ∈ Metric.closedBall (0 : ℂ) (r + ρ) := by
      rw [Metric.mem_closedBall]
      have h1 : dist w z₀ = ρ := Metric.mem_sphere.mp hw
      have h2 : dist z₀ 0 ≤ r := Metric.mem_closedBall.mp hz₀
      linarith [dist_triangle w z₀ 0]
    exact schwarz_lemma_mult_zeros f hf Z T (r + ρ) R M hrρ hR hM hZ' hvan hbound w hw'
  calc
    ‖iteratedDeriv k f z₀‖ ≤ (k.factorial : ℝ) * M' / ρ ^ k :=
      cauchy_iteratedDeriv_bound f hf z₀ ρ M' hρ hM' hbound' k
    _ = (k.factorial : ℝ) * M / ρ ^ k *
          ((2 * (r + ρ)) / (R - (r + ρ))) ^ (T * Z.card) := by
      dsimp only [M']
      ring

/-- **Extrapolation + Liouville Zero-Forcing (Perturbed Form)**:
If `iteratedDeriv k f z₀` approximates `σ α` within `ε` for an algebraic number `α : K`,
and the Schwarz-Cauchy upper bound plus `ε` is strictly smaller than Liouville's lower bound
`exp (-[K : ℚ] * weilHeight α)`, then `α = 0`. -/
theorem extrapolation_forces_vanishing_perturbed {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (Z : Finset ℂ) (T : ℕ) (r ρ R M ε : ℝ)
    (hr : 0 ≤ r) (hρ : 0 < ρ) (hR : r + ρ < R) (hM : 0 ≤ M)
    (hZ : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) r)
    (hvan : ∀ a ∈ Z, ∀ k < T, iteratedDeriv k f a = 0)
    (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ M)
    (z₀ : ℂ) (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) r) (k : ℕ)
    (α : K) (happrox : ‖iteratedDeriv k f z₀ - σ α‖ ≤ ε)
    (hbeat :
      (k.factorial : ℝ) * M / ρ ^ k *
        ((2 * (r + ρ)) / (R - (r + ρ))) ^ (T * Z.card) + ε <
        Real.exp (-(Module.finrank ℚ K : ℝ) * weilHeight α)) :
    α = 0 := by
  by_contra hα
  have hliou : Real.exp (-(Module.finrank ℚ K : ℝ) * weilHeight α) ≤ ‖σ α‖ :=
    liouville_inequality σ hα
  have htri : ‖σ α‖ ≤ ‖iteratedDeriv k f z₀‖ + ‖iteratedDeriv k f z₀ - σ α‖ := by
    calc
      ‖σ α‖ = ‖iteratedDeriv k f z₀ - (iteratedDeriv k f z₀ - σ α)‖ := by
        congr 1
        ring
      _ ≤ ‖iteratedDeriv k f z₀‖ + ‖iteratedDeriv k f z₀ - σ α‖ := norm_sub_le _ _
  have hextrap :=
    analytic_extrapolation_step f hf Z T r ρ R M hr hρ hR hM hZ hvan hbound z₀ hz₀ k
  linarith

/-- **Baker's Analytic Extrapolation Theorem (Enlarging the Vanishing Set)**:
Suppose `P : GroupPoly n K` has associated entire function `f` vanishing to order `T` at
`0, …, S - 1` and bounded by `M` on `sphere 0 R`. If at every `(s, t) ∈ [0, S') × [0, T')`
the derivative `f^(t)(s)` approximates the algebraic value
`σ (evalPoint s (α^s) ((tangentDeriv 1 w)^[t] P))` within `ε` and the Schwarz-Cauchy bound
plus `ε` beats Liouville's lower bound, then `P` vanishes to order `T'` at every `s < S'`. -/
theorem baker_extrapolation_enlarge_vanishing {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (P : GroupPoly n K) (w α : Fin n → K)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S T S' T' : ℕ) (ρ R M ε : ℝ)
    (hSS' : S ≤ S') (hρ : 0 < ρ) (hR : (S' : ℝ) + ρ < R) (hM : 0 ≤ M)
    (hvan : ∀ s < S, ∀ k < T, iteratedDeriv k f (s : ℂ) = 0)
    (hbound : ∀ w' ∈ Metric.sphere (0 : ℂ) R, ‖f w'‖ ≤ M)
    (happrox : ∀ s < S', ∀ t < T',
      ‖iteratedDeriv t f (s : ℂ) -
        σ (evalPoint (s : K) (fun i => (α i) ^ s) ((tangentDeriv (1 : K) w)^[t] P))‖ ≤ ε)
    (hbeat : ∀ s < S', ∀ t < T',
      (t.factorial : ℝ) * M / ρ ^ t *
        ((2 * ((S' : ℝ) + ρ)) / (R - ((S' : ℝ) + ρ))) ^ (T * S) + ε <
        Real.exp (-(Module.finrank ℚ K : ℝ) *
          weilHeight (evalPoint (s : K) (fun i => (α i) ^ s)
            ((tangentDeriv (1 : K) w)^[t] P)))) :
    ∀ s < S', VanishesToOrder (1 : K) w (s : K) (fun i => (α i) ^ s) T' P := by
  intro s hs t ht
  let Z : Finset ℂ := (Finset.range S).image (Nat.cast : ℕ → ℂ)
  have hZcard : Z.card = S := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hZ : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) (S' : ℝ) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    rw [Finset.mem_range] at hm
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact_mod_cast hm.le.trans hSS'
  have hvanZ : ∀ a ∈ Z, ∀ k < T, iteratedDeriv k f a = 0 := by
    intro a ha k hk
    rw [Finset.mem_image] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    rw [Finset.mem_range] at hm
    exact hvan m hm k hk
  have hs_mem : (s : ℂ) ∈ Metric.closedBall (0 : ℂ) (S' : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact_mod_cast hs.le
  refine extrapolation_forces_vanishing_perturbed σ f hf Z T (S' : ℝ) ρ R M ε
    (Nat.cast_nonneg S') hρ hR hM hZ hvanZ hbound (s : ℂ) hs_mem t _
    (happrox s hs t ht) ?_
  rw [hZcard]
  exact hbeat s hs t ht

/-- **Multiplicity Obstruction to Extrapolation**:
Connecting analytic extrapolation directly to `MultiplicityEstimate`: if a nonzero real
auxiliary polynomial `P` of degrees `≤ (D₀, D)` vanishes to order `T'` at every `s < S'`
along `(1, log α)` with `AvoidsProperSubgroups D α`, then necessarily
`S' * T' < (D₀ + 1) * ∏ i, (D i + 1)`. -/
theorem extrapolated_vanishing_bound_real {n : ℕ} (D₀ : ℕ) (D : Fin n → ℕ)
    (P : GroupPoly n ℝ) (hP : P ≠ 0)
    (hD₀ : P.degreeOf none ≤ D₀) (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hAvoid : AvoidsProperSubgroups D α)
    (S' T' : ℕ)
    (hvan : ∀ s < S',
      VanishesToOrder (1 : ℝ) (fun i => Real.log (α i)) (s : ℝ) (fun i => (α i) ^ s) T' P) :
    S' * T' < (D₀ + 1) * ∏ i : Fin n, (D i + 1) := by
  exact subgroup_multiplicity_estimate_real D₀ D P hP hD₀ hD α hα hAvoid S' T' hvan

/-!
## Part III: Kummer Theory and Prime-Division Descent
-/

/-- An element `x` of a monoid is a `p`-th power if `∃ y, y ^ p = x`. -/
def IsPthPower (p : ℕ) {M : Type*} [Monoid M] (x : M) : Prop :=
  ∃ y : M, y ^ p = x

lemma isPthPower_one (p : ℕ) {M : Type*} [Monoid M] : IsPthPower p (1 : M) :=
  ⟨1, one_pow p⟩

lemma isPthPower_mul {p : ℕ} {M : Type*} [CommMonoid M] {x y : M}
    (hx : IsPthPower p x) (hy : IsPthPower p y) : IsPthPower p (x * y) := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨u * v, mul_pow u v p⟩

lemma isPthPower_pow {p : ℕ} {M : Type*} [Monoid M] {x : M}
    (hx : IsPthPower p x) (k : ℕ) : IsPthPower p (x ^ k) := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨u ^ k, by rw [← pow_mul, mul_comm, pow_mul]⟩

lemma isPthPower_inv {p : ℕ} {G : Type*} [GroupWithZero G] {x : G}
    (hx : IsPthPower p x) : IsPthPower p x⁻¹ := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨u⁻¹, by rw [inv_pow]⟩

lemma isPthPower_zpow {p : ℕ} {G : Type*} [GroupWithZero G] {x : G}
    (hx : IsPthPower p x) (k : ℤ) : IsPthPower p (x ^ k) := by
  rcases hx with ⟨u, rfl⟩
  refine ⟨u ^ k, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- **Kummer Degree Divisibility Criterion**:
If `p` is prime and `α ∈ Kˣ` is not a `p`-th power in `K`, then in any finite field
extension `L / K` containing a `p`-th root `β` of `α`, the prime `p` divides `[L : K]`. -/
theorem kummer_dvd_finrank_of_not_isPthPower (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (p : ℕ) (hp : Nat.Prime p)
    (α : K) (hα : α ≠ 0) (hnot : ¬ IsPthPower p α)
    (β : L) (hβ : β ^ p = algebraMap K L α) :
    p ∣ Module.finrank K L := by
  by_contra hndvd
  have hcop : Nat.Coprime p (Module.finrank K L) := hp.coprime_iff_not_dvd.mpr hndvd
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p (Module.finrank K L) +
      (Module.finrank K L : ℤ) * Nat.gcdB p (Module.finrank K L) := by
    have h := Nat.gcd_eq_gcd_ab p (Module.finrank K L)
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  set N : K := Algebra.norm K β
  have hNp : N ^ p = α ^ Module.finrank K L := by
    rw [← map_pow, hβ, Algebra.norm_algebraMap]
  apply hnot
  set u : ℤ := Nat.gcdA p (Module.finrank K L)
  set v : ℤ := Nat.gcdB p (Module.finrank K L)
  refine ⟨α ^ u * N ^ v, ?_⟩
  rw [mul_pow]
  have h1 : (α ^ u) ^ p = α ^ ((p : ℤ) * u) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have h2 : (N ^ v) ^ p = α ^ ((Module.finrank K L : ℤ) * v) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hNp,
      ← zpow_natCast, ← zpow_mul]
  rw [h1, h2, ← zpow_add₀ hα, ← hbez, zpow_one]

/-- A tuple `α : Fin n → K` is `p`-Kummer independent if the only integer exponent vectors
`c : Fin n → ℤ` for which `∏ i, (α i) ^ (c i)` is a `p`-th power in `K` are those divisible
coordinatewise by `p`. -/
def KummerIndependent (p : ℕ) {n : ℕ} {K : Type*} [CommGroupWithZero K]
    (α : Fin n → K) : Prop :=
  ∀ c : Fin n → ℤ, IsPthPower p (∏ i : Fin n, (α i) ^ (c i)) → ∀ i : Fin n, (p : ℤ) ∣ c i

/-- Dividing an exponent vector by a common divisor `p ≠ 0` divides the linear form by `p`. -/
lemma linearForm_div_of_dvd {n : ℕ} (p : ℕ) (hp : p ≠ 0) (b : Fin n → ℤ)
    (hdvd : ∀ i : Fin n, (p : ℤ) ∣ b i) (logα : Fin n → ℂ) :
    linearForm (fun i => b i / (p : ℤ)) logα = linearForm b logα / (p : ℂ) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [eq_div_iff hpC]
  unfold linearForm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC : (p : ℂ) * ((b i / (p : ℤ) : ℤ) : ℂ) = (b i : ℂ) := by
    exact_mod_cast Int.mul_ediv_cancel' (hdvd i)
  rw [← hC]
  ring

/-- Congruence decomposition of a linear form modulo a positive integer `p`:
writing `b i = p * (b i / p) + (b i % p)` decomposes `linearForm b logα` into a `p`-multiple
of the quotient linear form plus a remainder linear form with bounded exponents. -/
lemma linearForm_mod_decomp {n : ℕ} (p : ℕ) (_hp : p ≠ 0) (b : Fin n → ℤ)
    (logα : Fin n → ℂ) :
    linearForm b logα =
      (p : ℂ) * linearForm (fun i => b i / (p : ℤ)) logα +
        linearForm (fun i => b i % (p : ℤ)) logα := by
  unfold linearForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (b i : ℂ) = (p : ℂ) * ((b i / (p : ℤ) : ℤ) : ℂ) + ((b i % (p : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod (b i) (p : ℤ)).symm
  rw [h]
  ring

/-- **Kummer Prime-Division Descent Step**:
If `α : Fin n → K` is `p`-Kummer independent for a prime `p` and `∏ i, (α i) ^ (b i)` is
a `p`-th power in `K`, then `b' i = b i / p` satisfies `b i = p * b' i`, divides the linear
form `Λ` by `p`, and strictly reduces the `ℓ¹`-height `∑ i, |b i|` whenever `b ≠ 0`. -/
theorem kummer_descent_exponent_reduction {n : ℕ} {K : Type*} [Field K] (p : ℕ)
    (hp : Nat.Prime p) (α : Fin n → K) (hK : KummerIndependent p α)
    (b : Fin n → ℤ) (hpow : IsPthPower p (∏ i : Fin n, (α i) ^ (b i)))
    (logα : Fin n → ℂ) :
    (∀ i : Fin n, b i = (p : ℤ) * (b i / (p : ℤ))) ∧
    linearForm (fun i => b i / (p : ℤ)) logα = linearForm b logα / (p : ℂ) ∧
    (∀ i : Fin n, |b i / (p : ℤ)| * (p : ℤ) = |b i|) ∧
    (b ≠ 0 → ∑ i : Fin n, |b i / (p : ℤ)| < ∑ i : Fin n, |b i|) := by
  have hdvd : ∀ i : Fin n, (p : ℤ) ∣ b i := hK b hpow
  have h1 : ∀ i : Fin n, b i = (p : ℤ) * (b i / (p : ℤ)) := fun i =>
    (Int.mul_ediv_cancel' (hdvd i)).symm
  have h3 : ∀ i : Fin n, |b i / (p : ℤ)| * (p : ℤ) = |b i| := fun i => by
    conv_rhs => rw [h1 i]
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p), mul_comm]
  refine ⟨h1, linearForm_div_of_dvd p hp.ne_zero b hdvd logα, h3, ?_⟩
  intro hb
  rcases Function.ne_iff.mp hb with ⟨j, hj⟩
  have hpos : 0 < ∑ i : Fin n, |b i| :=
    Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.mpr hj⟩
  have hsum : ∑ i : Fin n, |b i| = (∑ i : Fin n, |b i / (p : ℤ)|) * (p : ℤ) := by
    simp_rw [← h3]
    rw [Finset.sum_mul]
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  nlinarith

/-- **Iterated Prime-Division Descent to a Primitive Exponent Vector**:
For any prime `p` and nonzero integer exponent vector `b : Fin n → ℤ`, dividing out the
maximal power `p ^ k` dividing all coordinates produces a primitive vector `b'` (not all
divisible by `p`) whose linear form satisfies `linearForm b' logα = linearForm b logα / p^k`. -/
theorem kummer_descent_primitive_reduction {n : ℕ} (p : ℕ) (hp : Nat.Prime p)
    (b : Fin n → ℤ) (hb : b ≠ 0) (logα : Fin n → ℂ) :
    ∃ (k : ℕ) (b' : Fin n → ℤ),
      (∀ i : Fin n, b i = (p : ℤ) ^ k * b' i) ∧
      (¬ ∀ i : Fin n, (p : ℤ) ∣ b' i) ∧
      linearForm b' logα = linearForm b logα / ((p : ℂ) ^ k) ∧
      ∑ i : Fin n, |b' i| ≤ ∑ i : Fin n, |b i| := by
  suffices h : ∀ N : ℕ, ∀ b : Fin n → ℤ, ∑ i : Fin n, (b i).natAbs = N → b ≠ 0 →
      ∃ (k : ℕ) (b' : Fin n → ℤ),
        (∀ i : Fin n, b i = (p : ℤ) ^ k * b' i) ∧
        (¬ ∀ i : Fin n, (p : ℤ) ∣ b' i) ∧
        linearForm b' logα = linearForm b logα / ((p : ℂ) ^ k) ∧
        ∑ i : Fin n, |b' i| ≤ ∑ i : Fin n, |b i| by
    exact h _ b rfl hb
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro b hN hb
    by_cases hdvd : ∀ i : Fin n, (p : ℤ) ∣ b i
    · let b₁ : Fin n → ℤ := fun i => b i / (p : ℤ)
      have hb_eq : ∀ i : Fin n, b i = (p : ℤ) * b₁ i := fun i =>
        (Int.mul_ediv_cancel' (hdvd i)).symm
      have hb₁_ne : b₁ ≠ 0 := by
        intro h0
        apply hb
        funext i
        simp [hb_eq i, h0]
      have hpos : 0 < ∑ i : Fin n, (b₁ i).natAbs := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb₁_ne
        exact Finset.sum_pos' (fun i _ => Nat.zero_le _)
          ⟨i₀, Finset.mem_univ _, Int.natAbs_pos.mpr hi₀⟩
      have hsum_eq : ∑ i : Fin n, (b i).natAbs = p * ∑ i : Fin n, (b₁ i).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb_eq i, Int.natAbs_mul, Int.natAbs_natCast]
      have hlt : ∑ i : Fin n, (b₁ i).natAbs < N := by
        rw [← hN, hsum_eq]
        have hp2 : 1 < p := hp.one_lt
        nlinarith
      obtain ⟨k, b', hb', hnot, hlin, hle⟩ := ih _ hlt b₁ rfl hb₁_ne
      refine ⟨k + 1, b', ?_, hnot, ?_, ?_⟩
      · intro i
        rw [hb_eq i, hb' i, pow_succ', mul_assoc]
      · rw [hlin, linearForm_div_of_dvd p hp.ne_zero b hdvd logα, div_div, ← pow_succ']
      · refine hle.trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hb_eq i, abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
        have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.one_le
        nlinarith [abs_nonneg (b₁ i)]
    · refine ⟨0, b, ?_, hdvd, ?_, le_rfl⟩
      · intro i; simp
      · simp

/-- If `α` is `p`-Kummer independent and `b'` is `p`-primitive (as produced by
`kummer_descent_primitive_reduction`), then `∏ i, (α i) ^ (b' i)` is not a `p`-th power
in `K`, so any finite extension `L / K` containing a `p`-th root of it has degree
divisible by `p`. -/
theorem kummer_primitive_not_isPthPower_dvd_finrank {n : ℕ} (K L : Type*) [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (p : ℕ) (hp : Nat.Prime p)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (hK : KummerIndependent p α)
    (b' : Fin n → ℤ) (hprim : ¬ ∀ i : Fin n, (p : ℤ) ∣ b' i)
    (β : L) (hβ : β ^ p = algebraMap K L (∏ i : Fin n, (α i) ^ (b' i))) :
    p ∣ Module.finrank K L := by
  refine kummer_dvd_finrank_of_not_isPthPower K L p hp (∏ i : Fin n, (α i) ^ (b' i)) ?_ ?_ β hβ
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero (b' i) (hα i)
  · exact fun hpow => hprim (hK b' hpow)

end PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolation
