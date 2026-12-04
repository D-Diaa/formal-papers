/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
public import TauCeti.Analysis.PDE.Regularity.Hessian.Classical

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Interior `C^{1,α}` Regularity and `C²` Bootstrap for Divergence-Form Elliptic PDEs

Interior regularity theory for second-order linear divergence-form elliptic equations with
essentially bounded scalar forcing and weighted Euler–Lagrange equations on open subsets of
`ℝ^{m+1}`, proved under standard Lean axioms:

1. **Poisson gradient Hölder regularity with `L∞` data**: solving `-Δv = h` in `H¹₀(B_R)` for
   bounded measurable `h` and obtaining `∇v ∈ C^{0,α}(B_{R/2})` for every `α ∈ (0, 1)` by a
   Campanato oscillation decay step using harmonic replacement and the ball Poincaré inequality.
2. **Interior `C^{1,α}` regularity for `-div(a ∇u) = h`**: reducing essentially bounded scalar
   forcing `h` to divergence forcing `-div(∇v)` via (1), applying interior divergence-form Schauder
   estimates, and constructing a `C¹` representative with `α`-Hölder continuous gradient.
3. **Interior `C²` Schauder bootstrap for weighted Euler–Lagrange equations**: rewriting the
   weighted weak equation `∫ (⟪∇w, ∇φ⟫ - f(w) φ) e^{-H} = 0` (with `∇H = k`) as the unweighted
   Poisson equation `-Δw = f(w) - ⟪k, ∇w⟫` via smooth mollification of `e^H φ`, and upgrading local
   `C^{1,α}` regularity (`α ∈ (0, 1)`) to classical `C²` solutions.

## Main declarations

* `PaperLib.setAverage_norm_gradient_sub_le_of_laplacian_ae_bdd`: Campanato `L¹` gradient
  oscillation decay of order `t^α` (`α < 1`) for `W^{1,2}` weak solutions of `-Δu = h ∈ L∞`.
* `PaperLib.holderOnWith_preciseRepresentative_gradient_of_laplacian_ae_bdd`: interior `C^{0,α}`
  regularity (`0 < α < 1`) for the precise representative of `∇u` when `-Δu = h ∈ L∞` on a ball.
* `PaperLib.exists_holderOnWith_preciseRepresentative_gradient_laplacian_of_ae_bdd`: existence of
  an `H¹₀(B_R)` weak solution of `-Δv = h ∈ L∞` whose precise gradient is `α`-Hölder on `B_{R/2}`.
* `PaperLib.exists_contDiffOn_one_and_holder_gradient_of_divergence_ae_bdd`: interior `C^{1,α}`
  regularity (`0 < α < 1`) for `W^{1,2}` weak solutions of `-div(a ∇u) = h` with `α`-Hölder
  uniformly elliptic coefficients and essentially bounded scalar forcing.
* `PaperLib.exists_contDiffOn_one_and_holder_gradient_of_raw`: interior `C^{1,α}` regularity for
  unbundled `L²` weak solution pairs `(w, G)` with `HasWeakFDerivOn`.
* `PaperLib.hasWeakFDerivOn_of_coord_weak_deriv`: characterization of `HasWeakFDerivOn` via
  coordinate-wise integration by parts on open subsets of `ℝ^{m+1}`.
* `PaperLib.contDiffAt_two_and_neg_laplacian_add_inner_eq_of_local_holder_gradient`: interior `C²`
  Schauder bootstrap for `C¹` critical points with locally `α`-Hölder gradient (`0 < α < 1`)
  solving the weighted Euler–Lagrange equation, yielding `-Δw + ⟪k, ∇w⟫ = f(w)` pointwise.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace Laplacian
  Matrix NNReal

namespace PaperLib

/-! ### Part 1: `C^{0,α}` gradient regularity for `-Δv = h ∈ L∞` on a ball -/

section PoissonBoundedRhs

variable {m : ℕ}

/-- Monotonicity of the square mean oscillation `ψ(t) = ∫_{B_t} ‖∇u - (∇u)_{B_t}‖²` in `t`. -/
private theorem monotoneOn_setIntegral_norm_gradient_sub_setAverage_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hball : ball z R ⊆ Omega) :
    MonotoneOn
      (fun t => ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2)
      (Ioc 0 R) := by
  intro s hs t ht hst
  have hsB : ball z s ⊆ ball z t := ball_subset_ball hst
  have htO : ball z t ⊆ Omega := (ball_subset_ball ht.2).trans hball
  have hfm : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1))) 2 (volume.restrict (ball z t)) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono htO le_rfl)
  have h1 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
    (μ := volume) (s := ball z s) measure_ball_lt_top.ne
    (hfm.integrableOn_of_subset one_le_two hsB measure_ball_lt_top.ne)
    (hfm.integrableOn_norm_sub_sq_of_subset hsB measure_ball_lt_top.ne
      (⨍ y in ball z t, W1p.gradient u y))
  have h2 : ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2 ≤
      ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2 :=
    setIntegral_mono_set
      (hfm.integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne _)
      (ae_of_all _ fun _ => by positivity) hsB.eventuallySubset
  exact h1.trans h2

/-- Energy distance to the harmonic replacement of a weak solution of `-Δv = h` with `|h| ≤ M`:
`∫_{B_r} ‖∇v - ∇w‖² ≤ 4 M² ω r^{m+3}`. -/
private theorem exists_harmonic_replacement_gradient_sub_sq_le
    {B Br : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {v : W1p volume B 2} {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable h (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hbdd : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1)))), |h x| ≤ M)
    (hv : ∀ ψ : W1p0 volume B 2,
      energyFormH1 (fun _ => 1) 0 0 v (ψ : W1p volume B 2) =
        ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          h x * W1p.value (ψ : W1p volume B 2) x)
    {z : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hr : 0 < r)
    (hBr_eq : (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))) = ball z r)
    (hBr : Br ≤ B) :
    ∃ w : W1p volume Br 2,
      (∀ ψ : W1p0 volume Br 2, energyFormH1 (fun _ => 1) 0 0 w (ψ : W1p volume Br 2) = 0) ∧
      ∫ x in (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ‖W1p.gradient v x - W1p.gradient w x‖ ^ 2 ≤
        4 * M ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) *
          r ^ ((m : ℝ) + 3) := by
  obtain ⟨w, hsub, hw0, -, -⟩ :=
    exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball
      (Omega := Br) (z := z) (R := r) hBr_eq.subset (W1p.restrictL hBr v)
  refine ⟨w, hw0, ?_⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : W1p volume Br 2, d = W1p.restrictL hBr v - w := ⟨_, rfl⟩
  have hsub' := hd_eq ▸ hsub
  have hd0 : d ∈ W1p0 volume Br 2 := (ClosedSubmodule.mem_toSubmodule_iff d _).2 hsub'
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (m + 1))
    (Br : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Br)
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h1.upper_nonneg aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => h1.upper_bound hx eta xi)
    (fun _ _ => by simp) (fun _ _ => by simp)
  have hvBr := energyFormH1_restrictL_eq_setIntegral hBr hv
  have hdd : energyFormH1 (fun _ => 1) 0 0 d d =
      ∫ x in (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))), h x * W1p.value d x := by
    have hsub_form := energyFormH1_sub_left hcoeff (W1p.restrictL hBr v) d w
    rw [← hd_eq] at hsub_form
    rw [hsub_form, hvBr ⟨d, hd0⟩, hw0 ⟨d, hd0⟩, sub_zero]
  have hlower : ‖W1p.gradient d‖ ^ 2 ≤ energyFormH1 (fun _ => 1) 0 0 d d := by
    have hlow := h1.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0)
      (gamma := 0) aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => le_rfl) d
    simpa only [one_mul] using hlow
  have hvol_ne : volume (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))) ≠ ⊤ := by
    rw [hBr_eq]; exact measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Br : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    isFiniteMeasure_restrict.2 hvol_ne
  have hmBr : AEStronglyMeasurable h
      (volume.restrict (Br : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    hm.mono_measure (Measure.restrict_mono hBr le_rfl)
  have hbddBr :
      ∀ᵐ x ∂volume.restrict (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖h x‖ ≤ M :=
    (ae_restrict_of_ae_restrict_of_subset hBr hbdd).mono fun x hx => by
      simpa [Real.norm_eq_abs] using hx
  have hhLp : MemLp h 2 (volume.restrict (Br : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    MemLp.of_bound hmBr M hbddBr
  have hinner : ∫ x in (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))), h x * W1p.value d x =
      ⟪hhLp.toLp h, W1p.value d⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hhLp.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hCS : ∫ x in (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))), h x * W1p.value d x ≤
      ‖hhLp.toLp h‖ * ‖W1p.value d‖ := by
    rw [hinner]
    exact real_inner_le_norm _ _
  have hpoinc : ‖W1p.value d‖ ≤ 2 * r * ‖W1p.gradient d‖ :=
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball hBr_eq.subset hsub'
  have hhnorm :
      ‖hhLp.toLp h‖ ≤ √(volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1))))) * M := by
    have hgn := hhLp.norm_toLp_le_measureReal_rpow_mul (by norm_num) hvol_ne hbddBr
    rw [ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hgn
    exact hgn
  have hkey : ‖W1p.gradient d‖ ^ 2 ≤
      (2 * M * r * √(volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))))) *
        ‖W1p.gradient d‖ := by
    calc ‖W1p.gradient d‖ ^ 2
        ≤ ‖hhLp.toLp h‖ * ‖W1p.value d‖ := (hlower.trans_eq hdd).trans hCS
      _ ≤ (√(volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1))))) * M) *
            (2 * r * ‖W1p.gradient d‖) := by gcongr
      _ = (2 * M * r * √(volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))))) *
            ‖W1p.gradient d‖ := by ring
  have hgrad_le : ‖W1p.gradient d‖ ≤
      2 * M * r * √(volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    rcases (norm_nonneg (W1p.gradient d)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith) hpos
  have hvol : volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      r ^ (m + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    rw [hBr_eq, Measure.addHaar_real_ball_of_pos volume z hr, finrank_euclideanSpace_fin]
  have hrpow : r ^ 2 * r ^ (m + 1) = r ^ ((m : ℝ) + 3) := by
    rw [← pow_add, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hE : ∫ x in (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖W1p.gradient v x - W1p.gradient w x‖ ^ 2 = ‖W1p.gradient d‖ ^ 2 := by
    rw [hd_eq]
    exact W1p.setIntegral_norm_gradient_sub_sq_eq hBr v w
  rw [hE]
  calc ‖W1p.gradient d‖ ^ 2
      ≤ (2 * M * r * √(volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    _ = 4 * M ^ 2 * r ^ 2 * volume.real (Br : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
        rw [mul_pow, Real.sq_sqrt measureReal_nonneg]; ring
    _ = 4 * M ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) *
          (r ^ 2 * r ^ (m + 1)) := by rw [hvol]; ring
    _ = 4 * M ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) *
          r ^ ((m : ℝ) + 3) := by rw [hrpow]

/-- Campanato `L¹` oscillation decay of order `t^α` (`α < 1`) for `-Δu = h ∈ L∞` on balls
`B(z, r₀) ⊆ B`. -/
public theorem setAverage_norm_gradient_sub_le_of_laplacian_ae_bdd
    {B : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : W1p volume B 2} {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M r₀ : ℝ} {α : ℝ≥0}
    (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hα1 : α < 1)
    (hmB : AEStronglyMeasurable h (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hbddB : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1)))), |h x| ≤ M)
    (hu : ∀ ψ : W1p0 volume B 2,
      energyFormH1 (fun _ => 1) 0 0 u (ψ : W1p volume B 2) =
        ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          h x * W1p.value (ψ : W1p volume B 2) x) :
    ∃ Q₀ : ℝ, 0 ≤ Q₀ ∧
      ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
        ball z r₀ ⊆ (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
        ∀ t, 0 < t → t ≤ r₀ →
          ⨍ y in closedBall z t,
              ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
            √(Q₀ / volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) *
              t ^ (α : ℝ) := by
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hα0' : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  obtain ⟨v₁, hv₁_def⟩ : ∃ v₁, v₁ = volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨_, rfl⟩
  have hv₁ : 0 < v₁ := hv₁_def ▸ measureReal_ball_pos volume _ one_pos
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ,
      D = 2 ^ (3 * (m + 1) + 10) * ((m + 1 : ℕ) + 1) ^ 2 * √(1 / 1) ^ (m + 1 + 2) := ⟨_, rfl⟩
  have hD : 0 ≤ D := hD_def ▸ by positivity
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = 4 * D := ⟨_, rfl⟩
  have hA : 0 ≤ A := hA_def ▸ by positivity
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀ : ℝ,
      B₀ = (4 * D + 2) * (4 * M ^ 2 * v₁) * r₀ ^ (2 - 2 * (α : ℝ)) := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := hB₀_def ▸ by positivity
  obtain ⟨ε₀, C₁, hε₀, hC₁, hiter⟩ :=
    exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add (A := A) (α := (m : ℝ) + 3)
      (β := (m : ℝ) + 1 + 2 * (α : ℝ)) (γ := (m : ℝ) + 1 + 2 * (α : ℝ)) hA (by linarith)
      (by linarith)
  obtain ⟨Q₀, hQ₀_def⟩ : ∃ Q₀ : ℝ,
      Q₀ = C₁ * (r₀ ^ (-((m : ℝ) + 1 + 2 * (α : ℝ))) * ‖W1p.gradient u‖ ^ 2 + B₀) := ⟨_, rfl⟩
  have hQ₀ : 0 ≤ Q₀ := hQ₀_def ▸ by positivity
  refine ⟨Q₀, hQ₀, fun z hzr₀ t ht htr₀ => ?_⟩
  let ψ : ℝ → ℝ := fun s =>
    ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ 2
  have hstep : ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ r₀ →
      ψ ρ ≤ A * ((ρ / r) ^ ((m : ℝ) + 3) + 0) * ψ r +
        B₀ * r ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := by
    intro ρ r hρ hρr hrr₀
    have hr : 0 < r := hρ.trans_le hρr
    have hbr : ball z r ⊆ (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
      (ball_subset_ball hrr₀).trans hzr₀
    obtain ⟨w, hw0, hE⟩ :=
      exists_harmonic_replacement_gradient_sub_sq_le
        (Br := ⟨ball z r, isOpen_ball⟩) hM hmB hbddB hu hr rfl hbr
    have h1 := setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen (u := u)
      (A := 1) (lam := 1) (Lam := 1) one_pos
      (fun ξ => by
        rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, one_mul])
      (fun ξ => by
        rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, one_mul])
      hw0 hbr hρ hρr
    have hrpow1 : (ρ / r) ^ (m + 1 + 2) = (ρ / r) ^ ((m : ℝ) + 3) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hrpow2 : r ^ ((m : ℝ) + 3) ≤
        r₀ ^ (2 - 2 * (α : ℝ)) * r ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := by
      have : r ^ ((m : ℝ) + 3) =
          r ^ (2 - 2 * (α : ℝ)) * r ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := by
        rw [show (m : ℝ) + 3 = (2 - 2 * (α : ℝ)) + ((m : ℝ) + 1 + 2 * (α : ℝ)) by ring,
          Real.rpow_add hr]
      rw [this]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hr.le hrr₀ (by linarith)) (by positivity)
    rw [← hD_def] at h1
    dsimp only [Opens.coe_mk] at hE
    rw [← hv₁_def] at hE
    calc ψ ρ ≤ (4 * D) * (ρ / r) ^ (m + 1 + 2) * ψ r +
            (4 * D + 2) * ∫ x in ball z r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 := h1
      _ ≤ A * (ρ / r) ^ ((m : ℝ) + 3) * ψ r +
            (4 * D + 2) * (4 * M ^ 2 * v₁ * r ^ ((m : ℝ) + 3)) := by
          rw [← hA_def, hrpow1]; gcongr
      _ ≤ A * ((ρ / r) ^ ((m : ℝ) + 3) + 0) * ψ r +
            (4 * D + 2) * (4 * M ^ 2 * v₁ *
              (r₀ ^ (2 - 2 * (α : ℝ)) * r ^ ((m : ℝ) + 1 + 2 * (α : ℝ)))) := by
          rw [add_zero]; gcongr
      _ = A * ((ρ / r) ^ ((m : ℝ) + 3) + 0) * ψ r +
            B₀ * r ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := by
          rw [hB₀_def]; ring
  have hψt := hiter hB₀ hε₀.le
    (monotoneOn_setIntegral_norm_gradient_sub_setAverage_sq u hzr₀)
    (fun s _ => setIntegral_nonneg measurableSet_ball fun _ _ => by positivity)
    hstep t r₀ ht htr₀ le_rfl
  have hψr₀ : ψ r₀ ≤ ‖W1p.gradient u‖ ^ 2 := by
    have hfm : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (m + 1)) →
        EuclideanSpace ℝ (Fin (m + 1))) 2 (volume.restrict (ball z r₀)) :=
      (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hzr₀ le_rfl)
    have h0 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
      (μ := volume) (s := ball z r₀) measure_ball_lt_top.ne
      (hfm.integrableOn_of_subset one_le_two subset_rfl measure_ball_lt_top.ne)
      (hfm.integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne 0)
    simp only [sub_zero] at h0
    exact h0.trans (Lp.setIntegral_norm_sq_le_norm_sq (W1p.gradient u) hzr₀)
  have hψ_bound : ψ t ≤ Q₀ * t ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := by
    have hdiv : (t / r₀) ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) =
        r₀ ^ (-((m : ℝ) + 1 + 2 * (α : ℝ))) * t ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := by
      rw [Real.div_rpow ht.le hr₀.le, div_eq_inv_mul, Real.rpow_neg hr₀.le]
    calc ψ t ≤ C₁ * ((t / r₀) ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) * ψ r₀ +
            B₀ * t ^ ((m : ℝ) + 1 + 2 * (α : ℝ))) := hψt
      _ ≤ C₁ * ((t / r₀) ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) * ‖W1p.gradient u‖ ^ 2 +
            B₀ * t ^ ((m : ℝ) + 1 + 2 * (α : ℝ))) := by
          gcongr
      _ = Q₀ * t ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := by rw [hdiv, hQ₀_def]; ring
  have hztO : ball z t ⊆ (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    (ball_subset_ball htr₀).trans hzr₀
  have hJ : (⨍ y in closedBall z t,
      ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖) ^ 2 *
        volume.real (ball z t) ≤ ψ t := by
    rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball z t)]
    have hpos := measureReal_ball_pos volume z ht
    have hint := (Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two hztO
      measure_ball_lt_top.ne
    have hJ' := sq_setAverage_norm_le_setAverage_norm_sq (measure_ball_pos volume z ht).ne'
      measure_ball_lt_top.ne (hint.sub (integrableOn_const measure_ball_lt_top.ne))
      ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset hztO
        measure_ball_lt_top.ne (⨍ y in ball z t, W1p.gradient u y))
    have hav : ⨍ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2 =
        (volume.real (ball z t))⁻¹ * ψ t := by
      rw [setAverage_eq, smul_eq_mul]
    simp only [Pi.sub_apply] at hJ'
    rw [hav] at hJ'
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hJ' hpos.le
      _ = ψ t := by field_simp
  have hvol : volume.real (ball z t) = v₁ * t ^ (m + 1) := by
    rw [Measure.addHaar_real_ball_of_pos volume z ht, finrank_euclideanSpace_fin, mul_comm,
      ← hv₁_def]
  have ht_pow : t ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) = (t ^ (α : ℝ)) ^ 2 * t ^ (m + 1) := by
    rw [← Real.rpow_natCast (t ^ (α : ℝ)) 2, ← Real.rpow_mul ht.le,
      ← Real.rpow_natCast t (m + 1), ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hsq_le : (⨍ y in closedBall z t,
      ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖) ^ 2 ≤
      (Q₀ / v₁) * (t ^ (α : ℝ)) ^ 2 := by
    have h1 : (⨍ y in closedBall z t,
        ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖) ^ 2 *
        (v₁ * t ^ (m + 1)) ≤ (Q₀ / v₁) * (t ^ (α : ℝ)) ^ 2 * (v₁ * t ^ (m + 1)) := by
      calc _ = (⨍ y in closedBall z t,
            ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖) ^ 2 *
            volume.real (ball z t) := by rw [hvol]
        _ ≤ ψ t := hJ
        _ ≤ Q₀ * t ^ ((m : ℝ) + 1 + 2 * (α : ℝ)) := hψ_bound
        _ = Q₀ * ((t ^ (α : ℝ)) ^ 2 * t ^ (m + 1)) := by rw [ht_pow]
        _ = (Q₀ / v₁) * (t ^ (α : ℝ)) ^ 2 * (v₁ * t ^ (m + 1)) := by field_simp [hv₁.ne']
    exact le_of_mul_le_mul_right h1 (by positivity)
  rw [← hv₁_def, ← Real.sqrt_sq (Real.rpow_nonneg ht.le (α : ℝ)),
    ← Real.sqrt_mul (by positivity)]
  rw [← Real.sqrt_sq (average_nonneg fun _ => norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Interior `C^{0,α}` gradient regularity (`0 < α < 1`) for the precise representative of `∇u` on
`B(x₀, R / 2)` for any `u ∈ W^{1,2}(B)` solving `-Δu = h ∈ L∞` on `B = B(x₀, R)`. -/
public theorem holderOnWith_preciseRepresentative_gradient_of_laplacian_ae_bdd
    {B : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R M : ℝ} {α : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) (hα0 : 0 < α) (hα1 : α < 1)
    (hB : (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) = ball x₀ R)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hbdd : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1)))), |h x| ≤ M)
    {u : W1p volume B 2}
    (hu : ∀ ψ : W1p0 volume B 2,
      energyFormH1 (fun _ => 1) 0 0 u (ψ : W1p volume B 2) =
        ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          h x * W1p.value (ψ : W1p volume B 2) x) :
    ∃ K : ℝ≥0,
      HolderOnWith K α
        (preciseRepresentative volume
          (W1p.gradient u :
            EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))))
        (ball x₀ (R / 2)) := by
  have hr₀ : 0 < R / 2 := half_pos hR
  obtain ⟨Q₀, -, hosc_all⟩ := setAverage_norm_gradient_sub_le_of_laplacian_ae_bdd
    (B := B) (u := u) hM hr₀ hα1 hm hbdd hu
  have hball_sub : ∀ z ∈ ball x₀ (R / 2),
      ball z (R / 2) ⊆ (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [hB]
    intro z hz x hx
    simp only [mem_ball] at hz hx ⊢
    linarith [dist_triangle x z x₀]
  have hosc : ∀ z ∈ ball x₀ (R / 2), ∀ t, 0 < t → t ≤ R / 2 →
      ⨍ y in closedBall z t,
          ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
        √(Q₀ / volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) *
          t ^ (α : ℝ) :=
    fun z hz => hosc_all z (hball_sub z hz)
  have hv₁ : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    measureReal_ball_pos volume _ one_pos
  have havg : ∀ z ∈ ball x₀ (R / 2),
      ‖⨍ y in closedBall z (R / 2), W1p.gradient u y‖ ≤
        ‖W1p.gradient u‖ /
          √(volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) * (R / 2) ^ (m + 1)) := by
    intro z hz
    have hzr₀ := hball_sub z hz
    have hvol : volume.real (ball z (R / 2)) =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) * (R / 2) ^ (m + 1) := by
      rw [Measure.addHaar_real_ball_of_pos volume z hr₀, finrank_euclideanSpace_fin, mul_comm]
    have hsq : ‖⨍ y in closedBall z (R / 2), W1p.gradient u y‖ ^ 2 *
          (volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) * (R / 2) ^ (m + 1)) ≤
        ‖W1p.gradient u‖ ^ 2 := by
      rw [← hvol, Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball z (R / 2))]
      have h := setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
        (μ := volume) (s := ball z (R / 2)) measure_ball_lt_top.ne
        ((Lp.memLp (W1p.gradient u)).integrableOn_of_subset
          one_le_two hzr₀ measure_ball_lt_top.ne)
        ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset
          hzr₀ measure_ball_lt_top.ne 0)
      simp only [sub_zero] at h
      have h1 : ‖⨍ y in ball z (R / 2), W1p.gradient u y‖ ^ 2 * volume.real (ball z (R / 2)) ≤
          ∫ x in ball z (R / 2), ‖W1p.gradient u x‖ ^ 2 := by
        rw [h, mul_comm]
        exact le_add_of_nonneg_left (setIntegral_nonneg measurableSet_ball fun _ _ => by positivity)
      exact h1.trans (Lp.setIntegral_norm_sq_le_norm_sq (W1p.gradient u) hzr₀)
    rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq (norm_nonneg (W1p.gradient u))]
    exact Real.sqrt_le_sqrt hsq
  have hint : ∀ z ∈ ball x₀ (R / 2),
      IntegrableOn (W1p.gradient u) (closedBall z (R / 2)) volume := by
    intro z hz
    rw [IntegrableOn, Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball z (R / 2))]
    exact (Lp.memLp (W1p.gradient u)).integrableOn_of_subset
      one_le_two (hball_sub z hz) measure_ball_lt_top.ne
  exact ⟨_, holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le hα0 hr₀ hint hosc havg⟩

/-- **Gradient `C^{0,α}` regularity (`0 < α < 1`) for `-Δv = h` with bounded measurable `h` on a
ball.** Solves `-Δv = h` in `H¹₀(B)` for `B = B(x₀, R)` and proves that the precise representative
of `∇v` is `α`-Hölder continuous on `B(x₀, R / 2)`. -/
public theorem exists_holderOnWith_preciseRepresentative_gradient_laplacian_of_ae_bdd
    {B : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R M : ℝ} {α : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) (hα0 : 0 < α) (hα1 : α < 1)
    (hB : (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) = ball x₀ R)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hbdd : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1)))), |h x| ≤ M) :
    ∃ (v : W1p0 volume B 2) (K : ℝ≥0),
      (∀ ψ : W1p0 volume B 2,
        energyFormH1 (fun _ => 1) 0 0 (v : W1p volume B 2) (ψ : W1p volume B 2) =
          ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            h x * W1p.value (ψ : W1p volume B 2) x) ∧
      HolderOnWith K α
        (preciseRepresentative volume
          (W1p.gradient (v : W1p volume B 2) :
            EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))))
        (ball x₀ (R / 2)) := by
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    isFiniteMeasure_restrict.2 (by rw [hB]; exact measure_ball_lt_top.ne)
  have hhLp : MemLp h 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    MemLp.of_bound hm M (hbdd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
  exact (exists_energyFormH1_eq_integral_of_subset_ball
      (Omega := B) (z := x₀) (R := R) hB.subset hhLp).imp fun v hv =>
    (holderOnWith_preciseRepresentative_gradient_of_laplacian_ae_bdd
      (B := B) (u := (v : W1p volume B 2)) hR hM hα0 hα1 hB hm hbdd hv).imp fun _K hhol =>
      ⟨hv, hhol⟩

end PoissonBoundedRhs

/-! ### Part 2: Interior `C^{1,α}` regularity for `-div(a ∇u) = h ∈ L∞` -/

section DivergenceC1

variable {m : ℕ}

private theorem gradient_ofTestFunctionₗ_ae {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (φ : 𝓓(Omega, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x =
        ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
  rw [W1p.gradient_ofTestFunctionₗ]
  exact gradientTestFunctionLp_apply_ae 2 φ

/-- Transfer a weak scalar equation `-div(a ∇u) = h` on `U` to the divergence-form equation
`∫_{B_{R/2}} ⟨a ∇u, ∇φ⟩ = ∫_{B_{R/2}} ⟨F, ∇φ⟩` where `F =ᵐ ∇v` solves `-Δv = h` on `B_R`. -/
private theorem energyFormH1_restrictL_eq_setIntegral_inner_of_laplacian_eq
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ}
    (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {u : W1p volume U 2}
    (hu : ∀ φ : 𝓓(U, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume U 2 φ) =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), h x * φ x)
    {v : W1p0 volume ⟨ball x₀ R, isOpen_ball⟩ 2}
    (hv : ∀ ψ : W1p0 volume ⟨ball x₀ R, isOpen_ball⟩ 2,
      energyFormH1 (fun _ => 1) 0 0 (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2)
          (ψ : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2) =
        ∫ x in ball x₀ R, h x * W1p.value (ψ : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2) x)
    {F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hF_ae : (W1p.gradient (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2) :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      =ᵐ[volume.restrict (ball x₀ R)] F)
    (hB₂U : (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤ U)
    (φ : 𝓓((⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hB₂U u)
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2 φ) =
      ∫ x in ball x₀ (R / 2), ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ := by
  have hB₂B : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hts : tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ⊆ ball x₀ (R / 2) :=
    φ.tsupport_subset
  let φU : 𝓓(U, ℝ) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hts.trans hB₂U⟩
  let φB : 𝓓((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hts.trans hB₂B⟩
  have hL : energyFormH1 a 0 0 (W1p.restrictL hB₂U u)
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2 φ) =
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume U 2 φU) := by
    rw [energyFormH1_zero_zero_eq_setIntegral a (W1p.restrictL hB₂U u)
          (W1p.ofTestFunctionₗ volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2 φ),
      energyFormH1_zero_zero_eq_setIntegral a u (W1p.ofTestFunctionₗ volume U 2 φU)]
    have h1 : ∫ x in ball x₀ (R / 2),
        matrixBilinearForm (a x)
          (W1p.gradient (W1p.ofTestFunctionₗ volume ⟨ball x₀ (R / 2), isOpen_ball⟩ 2 φ) x)
          (W1p.gradient (W1p.restrictL hB₂U u) x) =
        ∫ x in ball x₀ (R / 2),
          matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
            (W1p.gradient u x) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hB₂U u, gradient_ofTestFunctionₗ_ae φ]
        with x hx1 hx2
      rw [hx1, hx2]
    have h2 : ∫ x in (U : Set _),
        matrixBilinearForm (a x) (W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φU) x)
          (W1p.gradient u x) =
        ∫ x in (U : Set _),
          matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
            (W1p.gradient u x) := by
      refine integral_congr_ae ?_
      filter_upwards [gradient_ofTestFunctionₗ_ae φU] with x hx
      rw [hx]; rfl
    change ∫ x in ball x₀ (R / 2), _ = ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), _
    rw [h1, h2]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero U.isOpen.nullMeasurableSet
      (hB₂U : ball x₀ (R / 2) ⊆ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) ?_).symm
    refine ae_of_all _ fun x hx => ?_
    have hx0 : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := fun hm => hx.2 (hts hm)
    have hgrad0 : ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
      have hev : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hx0
      rw [gradient, hev.fderiv_eq]
      simp
    simp [hgrad0]
  have hM1 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        h x * (φU : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      ∫ x in ball x₀ R, h x * (φB : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    have hsub1 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), h x * φ x =
        ∫ x in ball x₀ (R / 2), h x * φ x :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero U.isOpen.nullMeasurableSet
        (hB₂U : ball x₀ (R / 2) ⊆ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
        (ae_of_all _ fun x hx => by
          have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx.2 (hts hm)
          simp [this])
    have hsub2 : ∫ x in ball x₀ R, h x * φ x = ∫ x in ball x₀ (R / 2), h x * φ x :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet hB₂B
        (ae_of_all _ fun x hx => by
          have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx.2 (hts hm)
          simp [this])
    exact hsub1.trans hsub2.symm
  have hM2 : ∫ x in ball x₀ R, h x * (φB : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      energyFormH1 (fun _ => 1) 0 0 (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2)
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ R, isOpen_ball⟩ 2 φB) := by
    rw [hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φB⟩]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φB] with x hx
    rw [hx]
  have hR2 : energyFormH1 (fun _ => 1) 0 0 (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2)
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ R, isOpen_ball⟩ 2 φB) =
      ∫ x in ball x₀ (R / 2), ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ := by
    rw [energyFormH1_zero_zero_eq_setIntegral (fun _ => 1)
      (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2)
      (W1p.ofTestFunctionₗ volume ⟨ball x₀ R, isOpen_ball⟩ 2 φB)]
    have hB_eq : ∫ x in ball x₀ R,
        matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (W1p.gradient (W1p.ofTestFunctionₗ volume ⟨ball x₀ R, isOpen_ball⟩ 2 φB) x)
          (W1p.gradient (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2) x) =
        ∫ x in ball x₀ R, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae, gradient_ofTestFunctionₗ_ae φB] with x hxF hxφ
      rw [hxF, hxφ, matrixBilinearForm_apply, Matrix.one_mulVec,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    change ∫ x in ball x₀ R, _ = _
    rw [hB_eq]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet hB₂B ?_
    refine ae_of_all _ fun x hx => ?_
    have hx0 : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := fun hm => hx.2 (hts hm)
    have hgrad0 : ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
      have hev : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hx0
      rw [gradient, hev.fderiv_eq]
      simp
    rw [hgrad0, inner_zero_right]
  exact hL.trans ((hu φU).trans (hM1.trans (hM2.trans hR2)))

/-- Interior `C^{1,α}` regularity (`0 < α < 1`) for divergence-form elliptic equations with
`α`-Hölder principal coefficients and essentially bounded scalar forcing. If `u ∈ W^{1,2}(U)`
satisfies `energyFormH1 a 0 0 u (ofTestFunctionₗ φ) = ∫_U h φ` for all test functions
`φ ∈ 𝓓(U, ℝ)`, where `a` is uniformly elliptic and `α`-Hölder continuous on `ball x₀ R ⊆ U` and
`h` is a.e. strongly measurable with `|h| ≤ M` a.e. on `ball x₀ R`, then `u` admits a `C¹`
representative `g` on `ball x₀ (R / 4)` with `α`-Hölder continuous gradient satisfying
`W1p.value u = g` and `W1p.gradient u = gradient g` a.e. on `ball x₀ (R / 4)`. -/
public theorem exists_contDiffOn_one_and_holder_gradient_of_divergence_ae_bdd
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {R M lam Lam : ℝ} {Ka α : ℝ≥0} (hR : 0 < R) (hM : 0 ≤ M) (hα0 : 0 < α) (hα1 : α < 1)
    (hball : ball x₀ R ⊆ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_ell : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (ha_hol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ R))
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (ball x₀ R)))
    (hh_bdd : ∀ᵐ x ∂volume.restrict (ball x₀ R), |h x| ≤ M)
    {u : W1p volume U 2}
    (hu : ∀ φ : 𝓓(U, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume U 2 φ) =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), h x * φ x) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 g (ball x₀ (R / 4)) ∧
      (W1p.value u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        =ᵐ[volume.restrict (ball x₀ (R / 4))] g ∧
      (W1p.gradient u : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
        =ᵐ[volume.restrict (ball x₀ (R / 4))] gradient g ∧
      HolderOnWith K α (gradient g) (ball x₀ (R / 4)) := by
  have hB₂B : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hB₂U : (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤ U :=
    hB₂B.trans hball
  have hB₄B₂ : ball x₀ (R / 4) ⊆ ball x₀ (R / 2) := ball_subset_ball (by linarith)
  have hB₄U : (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤ U :=
    hB₄B₂.trans hB₂U
  -- Step 1: Solve `-Δv = h` on `B = ball x₀ R`, obtaining `F = (∇v)* ∈ C^{0,α}(ball x₀ (R / 2))`.
  obtain ⟨v, KF, hv, hF_hol⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_laplacian_of_ae_bdd
      (B := ⟨ball x₀ R, isOpen_ball⟩) hR hM hα0 hα1 rfl hh_meas hh_bdd
  let F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    preciseRepresentative volume (W1p.gradient (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2) :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
  have hF_ae : (W1p.gradient (v : W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2) :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      =ᵐ[volume.restrict (ball x₀ R)] F :=
    ae_eq_restrict_preciseRepresentative isOpen_ball (W1p.locallyIntegrableOn_gradient _)
  -- Step 2: Restrict `u` to `ball x₀ (R / 2)` and verify `∫ ⟨a ∇u, ∇φ⟩ = ∫ ⟨F, ∇φ⟩`.
  have hu₂ := energyFormH1_restrictL_eq_setIntegral_inner_of_laplacian_eq hR hu hv hF_ae hB₂U
  -- Step 3: Apply the divergence-form Schauder estimate on `ball x₀ (R / 4)`, radius `R / 4`.
  have hthick : thickening (R / 4) (ball x₀ (R / 4)) ⊆ ball x₀ (R / 2) :=
    (Metric.thickening_ball x₀ (R / 4) (R / 4)).trans (ball_subset_ball (by linarith))
  obtain ⟨C_sc, -, hsc⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) hα0 hα1 (lam := lam) (Lam := Lam)
      (M := (Ka : ℝ) * (R / 4) ^ (α : ℝ))
  have hgrad_hol := hsc (ha_ell.mono_set (hB₄B₂.trans hB₂B))
    (ha_hol.mono (hthick.trans hB₂B)) (hF_hol.mono hthick) le_rfl hu₂ (by positivity) hthick
  -- Step 4: Turn continuous weak gradient into a `C¹` representative `g` on `ball x₀ (R / 4)`.
  let Vgrad : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    preciseRepresentative volume
      (W1p.gradient (W1p.restrictL hB₂U u) :
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
  have hV_ae_u₂ : (W1p.gradient (W1p.restrictL hB₂U u) : EuclideanSpace ℝ (Fin (m + 1)) → _)
      =ᵐ[volume.restrict (ball x₀ (R / 4))] Vgrad :=
    ae_restrict_of_ae_restrict_of_subset hB₄B₂
      (ae_eq_restrict_preciseRepresentative isOpen_ball (W1p.locallyIntegrableOn_gradient _))
  have hV_ae_u : (W1p.gradient u : EuclideanSpace ℝ (Fin (m + 1)) → _)
      =ᵐ[volume.restrict (ball x₀ (R / 4))] Vgrad :=
    Filter.EventuallyEq.trans
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hB₄B₂
        (W1p.gradient_restrictL_ae hB₂U u)))
      hV_ae_u₂
  have hweak : HasWeakFDerivOn volume ⟨ball x₀ (R / 4), isOpen_ball⟩ (W1p.value u)
      (fun x => innerSL ℝ (Vgrad x)) :=
    ((W1p.hasWeakFDerivOn u).mono hB₄U).congr_ae_deriv (hV_ae_u.fun_comp (innerSL ℝ))
  obtain ⟨g, hg_c1, hug, hgd⟩ :=
    hweak.exists_contDiffOn_one_ae_eq
      ((innerSL ℝ).continuous.comp_continuousOn (hgrad_hol.continuousOn hα0))
  have hgrad_eq : ∀ x ∈ ball x₀ (R / 4), gradient g x = Vgrad x := fun x hx => by
    have hfd : fderiv ℝ g x = innerSL ℝ (Vgrad x) := (hgd x hx).fderiv
    rw [gradient, hfd]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).injective
    ext v
    simp
  refine ⟨g, _, hg_c1, hug, ?_, fun x hx y hy => by
    rw [hgrad_eq x hx, hgrad_eq y hy]; exact hgrad_hol x hx y hy⟩
  filter_upwards [hV_ae_u, ae_restrict_mem measurableSet_ball] with x hx hxB
  rw [hx, hgrad_eq x hxB]

/-- Interior `C^{1,α}` regularity (`0 < α < 1`) for an unbundled `L²` weak solution pair `(w, G)`
on an open set `U ⊆ ℝ^{m+1}` with weak Fréchet derivative `x ↦ innerSL ℝ (G x)`. Under uniform
ellipticity and `α`-Hölder continuity of `a`, essential boundedness `|h| ≤ M` a.e. on
`ball x₀ R ⊆ U`, and the weak divergence-form identity against compactly supported smooth test
functions in `U`, there exists a `C¹` function `g` on `ball x₀ (R / 4)` with `α`-Hölder continuous
gradient such that `w = g` and `G = gradient g` a.e. on `ball x₀ (R / 4)`. -/
public theorem exists_contDiffOn_one_and_holder_gradient_of_raw
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R M lam Lam : ℝ} {Ka α : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) (hα0 : 0 < α) (hα1 : α < 1)
    (hball : ball x₀ R ⊆ U)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_ell : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (ha_hol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ R))
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (ball x₀ R)))
    (hh_bdd : ∀ᵐ x ∂volume.restrict (ball x₀ R), |h x| ≤ M)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_lp : MemLp w 2 (volume.restrict U)) (hG_lp : MemLp G 2 (volume.restrict U))
    (hweak : HasWeakFDerivOn volume ⟨U, hU⟩ w (fun x => innerSL ℝ (G x)))
    (heq : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      ∫ x in U, matrixBilinearForm (a x) (gradient φ x) (G x) = ∫ x in U, h x * φ x) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 g (ball x₀ (R / 4)) ∧
      w =ᵐ[volume.restrict (ball x₀ (R / 4))] g ∧
      G =ᵐ[volume.restrict (ball x₀ (R / 4))] gradient g ∧
      HolderOnWith K α (gradient g) (ball x₀ (R / 4)) := by
  have hweak_lp : HasWeakFDerivOn volume ⟨U, hU⟩ (hw_lp.toLp w)
      (fun x => innerSL ℝ (hG_lp.toLp G x)) :=
    (hweak.congr_ae hw_lp.coeFn_toLp.symm).congr_ae_deriv
      (hG_lp.coeFn_toLp.symm.fun_comp (innerSL ℝ))
  let u : W1p volume ⟨U, hU⟩ 2 := W1p.mk (hw_lp.toLp w) (hG_lp.toLp G) hweak_lp
  have hu_val : (W1p.value u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict U] w := by
    simpa only [u, W1p.value_mk] using hw_lp.coeFn_toLp
  have hu_grad : (W1p.gradient u : EuclideanSpace ℝ (Fin (m + 1)) → _) =ᵐ[volume.restrict U] G := by
    simpa only [u, W1p.gradient_mk] using hG_lp.coeFn_toLp
  have hu_eq : ∀ φ : 𝓓((⟨U, hU⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⟨U, hU⟩ 2 φ) =
        ∫ x in U, h x * φ x := by
    intro φ
    rw [energyFormH1_zero_zero_eq_setIntegral a u (W1p.ofTestFunctionₗ volume ⟨U, hU⟩ 2 φ)]
    have h1 : ∫ x in U,
        matrixBilinearForm (a x) (W1p.gradient (W1p.ofTestFunctionₗ volume ⟨U, hU⟩ 2 φ) x)
          (W1p.gradient u x) =
        ∫ x in U, matrixBilinearForm (a x) (gradient (φ : _ → ℝ) x) (G x) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_grad, gradient_ofTestFunctionₗ_ae φ] with x hxG hxφ
      rw [hxG, hxφ]
    change ∫ x in U, _ = _
    rw [h1]
    exact heq φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨g, K, hg_c1, hug, hGg, hK⟩ :=
    exists_contDiffOn_one_and_holder_gradient_of_divergence_ae_bdd hR hM hα0 hα1 hball ha_ell
      ha_hol hh_meas hh_bdd hu_eq
  have hsub : ball x₀ (R / 4) ⊆ U := (ball_subset_ball (by linarith)).trans hball
  exact ⟨g, K, hg_c1,
    Filter.EventuallyEq.trans
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub hu_val)) hug,
    Filter.EventuallyEq.trans
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub hu_grad)) hGg, hK⟩

/-- Characterization of the weak Fréchet derivative via coordinate-wise integration by parts on an
open set `U ⊆ ℝ^{m+1}`. If `w` and `G` are locally integrable on `U` and satisfy
`∫_U w ∂_i φ = -∫_U G_i φ` for every compactly supported smooth function `φ` with
`tsupport φ ⊆ U` and every coordinate `i : Fin (m + 1)`, then `w` has weak Fréchet derivative
`x ↦ innerSL ℝ (G x)` on `U`. -/
public theorem hasWeakFDerivOn_of_coord_weak_deriv
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_loc : LocallyIntegrableOn w U volume) (hG_loc : LocallyIntegrableOn G U volume)
    (hcoord : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ i : Fin (m + 1),
        ∫ x in U, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
          -∫ x in U, G x i * φ x) :
    HasWeakFDerivOn volume ⟨U, hU⟩ w (fun x => innerSL ℝ (G x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  refine (hasWeakLineDerivOn_iff hw_loc
    (((ContinuousLinearMap.apply ℝ ℝ v).comp (innerSL ℝ)).locallyIntegrableOn_comp hG_loc)).2 ?_
  intro φ hφ hφc hts
  have hv_exp : v = ∑ i : Fin (m + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hL : ∫ x in U, lineDeriv ℝ φ x v • w x =
      ∑ i : Fin (m + 1), v i * ∫ x in U, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    have hpt : ∀ x, lineDeriv ℝ φ x v • w x =
        ∑ i : Fin (m + 1), v i * (w x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := fun x => by
      rw [smul_eq_mul, (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]
      conv_lhs => rw [hv_exp, map_sum]
      simp_rw [map_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]
    · intro i _
      have hfd : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcs : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
        (hφc.fderiv (𝕜 := ℝ)).comp_left
          (g := fun A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ => A (EuclideanSpace.single i 1))
          (by simp)
      have hint : IntegrableOn (fun x => w x * fderiv ℝ φ x (EuclideanSpace.single i 1)) U := by
        obtain ⟨C, hC⟩ := hfd.bounded_above_of_compact_support hcs
        have hint_ts := hw_loc.integrableOn_compact_subset hts hφc
        have hmul_int : IntegrableOn (fun x => w x * fderiv ℝ φ x (EuclideanSpace.single i 1))
            (tsupport φ) := by
          refine (hint_ts.norm.const_mul C).mono'
            ((hw_loc.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono hts le_rfl)).mul hfd.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x) (norm_nonneg _)
        have hint_diff : IntegrableOn (fun x => w x * fderiv ℝ φ x (EuclideanSpace.single i 1))
            (U \ tsupport φ) := by
          refine (integrableOn_zero (s := U \ tsupport φ) (μ := volume)).congr_fun (fun x hx => ?_)
            (hU.measurableSet.diff (isClosed_tsupport φ).measurableSet)
          have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx.2
          rw [hev.fderiv_eq]; simp
        exact (hmul_int.union hint_diff).mono_set
          (by intro x hx; by_cases h : x ∈ tsupport φ <;> simp [h, hx])
      exact hint.const_mul (v i)
  have hR : ∫ x in U, φ x • innerSL ℝ (G x) v =
      ∑ i : Fin (m + 1), v i * ∫ x in U, G x i * φ x := by
    have hpt : ∀ x, φ x • innerSL ℝ (G x) v = ∑ i : Fin (m + 1), v i * (G x i * φ x) := fun x => by
      simp only [smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]
    · intro i _
      have hint : IntegrableOn (fun x => G x i * φ x) U := by
        obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
        have hGi_loc : LocallyIntegrableOn (fun x => G x i) U volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i :
            EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).locallyIntegrableOn_comp hG_loc
        have hint_ts := hGi_loc.integrableOn_compact_subset hts hφc
        have hmul_int : IntegrableOn (fun x => G x i * φ x) (tsupport φ) := by
          refine (hint_ts.norm.const_mul C).mono'
            ((hGi_loc.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono hts le_rfl)).mul hφ.continuous.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x) (norm_nonneg _)
        have hint_diff : IntegrableOn (fun x => G x i * φ x) (U \ tsupport φ) := by
          refine (integrableOn_zero (s := U \ tsupport φ) (μ := volume)).congr_fun (fun x hx => ?_)
            (hU.measurableSet.diff (isClosed_tsupport φ).measurableSet)
          have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx.2
          simp [h0]
        exact (hmul_int.union hint_diff).mono_set
          (by intro x hx; by_cases h : x ∈ tsupport φ <;> simp [h, hx])
      exact hint.const_mul (v i)
  have hLint : ∫ x, lineDeriv ℝ φ x v • w x = ∫ x in U, lineDeriv ℝ φ x v • w x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hnot : x ∉ tsupport φ := fun hm => hx (hts hm)
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]
      simp).symm
  have hRint : ∫ x, φ x • innerSL ℝ (G x) v = ∫ x in U, φ x • innerSL ℝ (G x) v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hts hm)
      simp [h0]).symm
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hLint, hRint, hL, hR]
  simp_rw [hcoord φ hφ hφc hts, mul_neg, Finset.sum_neg_distrib]

end DivergenceC1

/-! ### Part 3: Interior `C²` bootstrap via mollification of `exp H * φ` -/

section InteriorC2Bootstrap

variable {m : ℕ}

private theorem holderOnWith_of_lipschitzOnWith_bounded
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {s : Set E} {f : E → F} {L α : ℝ≥0} {D : ℝ} (hD : 0 ≤ D) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (hf : LipschitzOnWith L f s) :
    HolderOnWith (L * (D ^ (1 - (α : ℝ))).toNNReal) α f s := by
  intro x hx y hy
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα0' : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
  have h1 : edist (f x) (f y) ≤ L * edist x y := hf hx hy
  have h2 : edist x y ≤ ((D ^ (1 - (α : ℝ))).toNNReal : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      show ((D ^ (1 - (α : ℝ))).toNNReal : ℝ≥0∞) = ENNReal.ofReal (D ^ (1 - (α : ℝ))) from rfl,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hD _)]
    apply ENNReal.ofReal_le_ofReal
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · rw [← hd0, Real.zero_rpow hα0'.ne', mul_zero]
    · calc dist x y = dist x y ^ ((1 - (α : ℝ)) + (α : ℝ)) := by
            rw [sub_add_cancel, Real.rpow_one]
        _ = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := Real.rpow_add hdpos _ _
        _ ≤ D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg (hdiam x hx y hy) (by linarith))
              (Real.rpow_nonneg dist_nonneg _)
  calc edist (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y := h1
    _ ≤ (L : ℝ≥0∞) * (((D ^ (1 - (α : ℝ))).toNNReal : ℝ≥0∞) * edist x y ^ (α : ℝ)) := by gcongr
    _ = ((L * (D ^ (1 - (α : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
        rw [ENNReal.coe_mul, mul_assoc]

private theorem holderOnWith_inner_of_holderOnWith_bounded
    {E : Type*} [PseudoMetricSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set E} {u v : E → F} {Ku Kv : ℝ≥0} {Mu Mv : ℝ} {α : ℝ≥0}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
    (hu_bdd : ∀ x ∈ s, ‖u x‖ ≤ Mu) (hv_bdd : ∀ x ∈ s, ‖v x‖ ≤ Mv)
    (hu : HolderOnWith Ku α u s) (hv : HolderOnWith Kv α v s) :
    HolderOnWith (Mu.toNNReal * Kv + Mv.toNNReal * Ku) α (fun x => ⟪u x, v x⟫_ℝ) s := by
  intro x hx y hy
  rw [edist_dist, dist_eq_norm]
  have hsub : ⟪u x, v x⟫_ℝ - ⟪u y, v y⟫_ℝ = ⟪u x, v x - v y⟫_ℝ + ⟪u x - u y, v y⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left]; ring
  have hnorm : ‖⟪u x, v x⟫_ℝ - ⟪u y, v y⟫_ℝ‖ ≤ Mu * dist (v x) (v y) + Mv * dist (u x) (u y) := by
    rw [hsub]
    calc ‖⟪u x, v x - v y⟫_ℝ + ⟪u x - u y, v y⟫_ℝ‖
        ≤ ‖⟪u x, v x - v y⟫_ℝ‖ + ‖⟪u x - u y, v y⟫_ℝ‖ := norm_add_le _ _
      _ ≤ ‖u x‖ * ‖v x - v y‖ + ‖u x - u y‖ * ‖v y‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ Mu * dist (v x) (v y) + Mv * dist (u x) (u y) := by
          rw [dist_eq_norm, dist_eq_norm, mul_comm ‖u x - u y‖]
          exact add_le_add (mul_le_mul_of_nonneg_right (hu_bdd x hx) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hv_bdd y hy) (norm_nonneg _))
  have h1 : ENNReal.ofReal (Mu * dist (v x) (v y) + Mv * dist (u x) (u y)) ≤
      ((Mu.toNNReal * Kv + Mv.toNNReal * Ku : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hMu, ENNReal.ofReal_mul hMv,
      ← edist_dist, ← edist_dist]
    have hhv := hv x hx y hy
    have hhu := hu x hx y hy
    calc (Mu.toNNReal : ℝ≥0∞) * edist (v x) (v y) + (Mv.toNNReal : ℝ≥0∞) * edist (u x) (u y)
        ≤ (Mu.toNNReal : ℝ≥0∞) * ((Kv : ℝ≥0∞) * edist x y ^ (α : ℝ)) +
          (Mv.toNNReal : ℝ≥0∞) * ((Ku : ℝ≥0∞) * edist x y ^ (α : ℝ)) := by gcongr
      _ = ((Mu.toNNReal * Kv + Mv.toNNReal * Ku : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
          push_cast; ring
  exact (ENNReal.ofReal_le_ofReal hnorm).trans h1

/-- Rewrite the weighted Euler–Lagrange equation on `S` into the unweighted weak Poisson equation
`∫_{B_r} ⟪∇w, ∇ψ⟫ = ∫_{B_r} (f(w) - ⟪k, ∇w⟫) ψ` via mollification of `exp H * ψ`. -/
private theorem setIntegral_inner_gradient_eq_of_weighted_eq
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : IsOpen S)
    {k : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {f : ℝ → ℝ}
    (hk_cd : ContDiff ℝ 1 k) (hH_cd : ContDiff ℝ 2 H) (hf_cd : ContDiff ℝ 1 f)
    (hgradH : ∀ x ∈ S, gradient H x = k x)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw_c1 : ContDiffOn ℝ 1 w S)
    (heq_weighted : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∫ x in S, (⟪gradient w x, gradient φ x⟫_ℝ - f (w x) * φ x) * Real.exp (-H x) = 0)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hcbS : closedBall x₀ r ⊆ S)
    (ψ : 𝓓((⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ)) :
    ∫ x in ball x₀ r, ⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ =
      ∫ x in ball x₀ r, (f (w x) - ⟪k x, gradient w x⟫_ℝ) * ψ x := by
  have hBS : ball x₀ r ⊆ S := ball_subset_closedBall.trans hcbS
  have hw_cont : ContinuousOn w (closedBall x₀ r) := hw_c1.continuousOn.mono hcbS
  have hgrad_cont : ContinuousOn (gradient w) (closedBall x₀ r) := by
    have hfd : ContinuousOn (fderiv ℝ w) (closedBall x₀ r) :=
      (hw_c1.continuousOn_fderiv_of_isOpen hS le_rfl).mono hcbS
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hfd
  have hg_cont : ContinuousOn (fun x => f (w x) - ⟪k x, gradient w x⟫_ℝ)
      (closedBall x₀ r) :=
    (hf_cd.continuous.comp_continuousOn hw_cont).sub
      (hk_cd.continuous.continuousOn.inner hgrad_cont)
  let η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => Real.exp (H x) * ψ x
  have hη_cd : ContDiff ℝ 2 η := (hH_cd.exp).mul (ψ.contDiff.of_le (by simp))
  have hη_cs : HasCompactSupport η := ψ.hasCompactSupport.mul_left
  have hη_ts : tsupport η ⊆ tsupport (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    tsupport_mul_subset_right
  obtain ⟨δ, hδ, hδB⟩ :=
    ψ.hasCompactSupport.exists_cthickening_subset_open isOpen_ball ψ.tsupport_subset
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1))) := ContDiffBump.shrinking hδ
  let ηn : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun n => (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η
  have hηn_cd : ∀ n, ContDiff ℝ ∞ (ηn n) := fun n =>
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hη_cd.continuous.locallyIntegrable
  have hηn_ts : ∀ n, tsupport (ηn n) ⊆ ball x₀ r := fun n => by
    intro z hz
    have hmem := ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (g := η) (ρ n) hz
    rcases Set.mem_add.1 hmem with ⟨y, hy, t, ht, rfl⟩
    refine hδB (mem_cthickening_of_dist_le _ t δ _ (hη_ts ht) ?_)
    rw [mem_closedBall, dist_zero_right] at hy
    simp only [ρ, ContDiffBump.rOut_shrinking] at hy
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hy.trans (div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hηn_cs : ∀ n, HasCompactSupport (ηn n) := fun n =>
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport (ηn n))
      ((hηn_ts n).trans ball_subset_closedBall)
  have hηn_eq : ∀ n, ∫ x in ball x₀ r,
      (⟪gradient w x, gradient (ηn n) x⟫_ℝ - f (w x) * ηn n x) * Real.exp (-H x) = 0 := by
    intro n
    have h0 := heq_weighted (ηn n) (hηn_cd n) (hηn_cs n) ((hηn_ts n).trans hBS)
    rw [← h0]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.nullMeasurableSet hBS ?_).symm
    refine ae_of_all _ fun x hx => ?_
    have hnot : x ∉ tsupport (ηn n) := fun hm => hx.2 (hηn_ts n hm)
    have hev : ηn n =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hval0 : ηn n x = 0 := hev.self_of_nhds
    have hgrad0 : gradient (ηn n) x = 0 := by rw [gradient, hev.fderiv_eq]; simp
    simp [hval0, hgrad0]
  have hη_uc : UniformContinuous η :=
    hη_cs.uniformContinuous_of_continuous hη_cd.continuous
  have hηn_tendsto : TendstoUniformly ηn η atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking hδ) hη_uc
  have hgrad_η_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp
      (hη_cd.continuous_fderiv (by norm_num))
  have hgrad_η_cs : HasCompactSupport (gradient η) :=
    (hη_cs.fderiv (𝕜 := ℝ)).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm)
  have hgrad_ηn_coord : ∀ n x (i : Fin (m + 1)),
      gradient (ηn n) x i =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y => gradient η y i) x := by
    intro n x i
    have h1 : gradient (ηn n) x i = fderiv ℝ (ηn n) x (EuclideanSpace.single i 1) := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
    have h2 : ∀ y, fderiv ℝ η y (EuclideanSpace.single i 1) = gradient η y i := fun y => by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
    rw [h1, hη_cs.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).continuous_normed.locallyIntegrable (hη_cd.of_le (by norm_num)) x
      (EuclideanSpace.single i 1)]
    simp_rw [h2]
  have hgrad_coord_tendsto : ∀ i : Fin (m + 1),
      TendstoUniformly (fun n x => gradient (ηn n) x i) (fun x => gradient η x i) atTop := by
    intro i
    simp_rw [hgrad_ηn_coord]
    have hci : Continuous (fun y => gradient η y i) :=
      (EuclideanSpace.proj i).continuous.comp hgrad_η_cont
    have hcsi : HasCompactSupport (fun y => gradient η y i) :=
      hgrad_η_cs.comp_left (map_zero (EuclideanSpace.proj i))
    exact ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking hδ) (hcsi.uniformContinuous_of_continuous hci)
  obtain ⟨Cη, hCη⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_cs
  have hCη_nn : 0 ≤ Cη := le_trans (abs_nonneg _) (hCη 0)
  have hηn_bdd : ∀ n x, ‖ηn n x‖ ≤ Cη := fun n x =>
    (ρ n).norm_normed_convolution_le (fun y => by simpa [Real.norm_eq_abs] using hCη y) x
  obtain ⟨Cg, hCg⟩ := hgrad_η_cont.norm.bounded_above_of_compact_support
    (hgrad_η_cs.comp_left norm_zero)
  have hCg_nn : 0 ≤ Cg := le_trans (norm_nonneg _) (by simpa using hCg 0)
  have hgrad_ηn_bdd : ∀ n x, ‖gradient (ηn n) x‖ ≤ √(m + 1 : ℝ) * Cg := fun n x => by
    have hcoord_bdd : ∀ i : Fin (m + 1), ‖gradient (ηn n) x i‖ ≤ Cg := fun i => by
      rw [hgrad_ηn_coord n x i]
      refine (ρ n).norm_normed_convolution_le (fun y => ?_) x
      calc ‖gradient η y i‖ ≤ ‖gradient η y‖ := PiLp.norm_apply_le _ i
        _ ≤ Cg := by simpa [Real.norm_eq_abs] using hCg y
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hCg_nn, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin (m + 1), ‖gradient (ηn n) x i‖ ^ 2
        ≤ ∑ _i : Fin (m + 1), Cg ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord_bdd i) 2
      _ = (m + 1 : ℝ) * Cg ^ 2 := by simp
  obtain ⟨Cw, hCw⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hgrad_cont
  obtain ⟨Cf, hCf⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (hf_cd.continuous.comp_continuousOn hw_cont)
  obtain ⟨Ce, hCe⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hH_cd.continuous.neg).continuousOn
  let M_dom : ℝ := (|Cw| * (√(m + 1 : ℝ) * Cg) + |Cf| * Cη) * |Ce|
  have hlim : Tendsto
      (fun n => ∫ x in ball x₀ r,
        (⟪gradient w x, gradient (ηn n) x⟫_ℝ - f (w x) * ηn n x) * Real.exp (-H x))
      atTop
      (𝓝 (∫ x in ball x₀ r,
        (⟪gradient w x, gradient η x⟫_ℝ - f (w x) * η x) * Real.exp (-H x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M_dom) ?_ ?_ ?_ ?_
    · intro n
      have hcont_n : ContinuousOn
          (fun x => (⟪gradient w x, gradient (ηn n) x⟫_ℝ - f (w x) * ηn n x) *
            Real.exp (-H x)) (ball x₀ r) :=
        (((hgrad_cont.mono ball_subset_closedBall).inner
          (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            ((hηn_cd n).continuous_fderiv (by simp))).continuousOn)).sub
          ((hf_cd.continuous.comp_continuousOn (hw_cont.mono ball_subset_closedBall)).mul
            (hηn_cd n).continuous.continuousOn)).mul
          (Real.continuous_exp.comp hH_cd.continuous.neg).continuousOn
      exact hcont_n.aestronglyMeasurable measurableSet_ball
    · exact integrableOn_const measure_ball_lt_top.ne
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hxcb : x ∈ closedBall x₀ r := ball_subset_closedBall hx
      rw [norm_mul]
      refine mul_le_mul ?_ ((hCe x hxcb).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      calc ‖⟪gradient w x, gradient (ηn n) x⟫_ℝ - f (w x) * ηn n x‖
          ≤ ‖⟪gradient w x, gradient (ηn n) x⟫_ℝ‖ + ‖f (w x) * ηn n x‖ :=
            norm_sub_le _ _
        _ ≤ ‖gradient w x‖ * ‖gradient (ηn n) x‖ + ‖f (w x)‖ * ‖ηn n x‖ := by
            rw [norm_mul]; exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
        _ ≤ |Cw| * (√(m + 1 : ℝ) * Cg) + |Cf| * Cη :=
            add_le_add
              (mul_le_mul ((hCw x hxcb).trans (le_abs_self _)) (hgrad_ηn_bdd n x)
                (norm_nonneg _) (abs_nonneg _))
              (mul_le_mul ((hCf x hxcb).trans (le_abs_self _)) (hηn_bdd n x)
                (norm_nonneg _) (abs_nonneg _))
    · filter_upwards with x
      have hgrad_pt : Tendsto (fun n => gradient (ηn n) x) atTop (𝓝 (gradient η x)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).continuousAt.tendsto.comp
          (tendsto_pi_nhds.2 fun i => (hgrad_coord_tendsto i).tendsto_at x)
      have hη_pt : Tendsto (fun n => ηn n x) atTop (𝓝 (η x)) := hηn_tendsto.tendsto_at x
      exact (((tendsto_const_nhds.inner hgrad_pt).sub
        (tendsto_const_nhds.mul hη_pt)).mul tendsto_const_nhds)
  have hη_int0 : ∫ x in ball x₀ r,
      (⟪gradient w x, gradient η x⟫_ℝ - f (w x) * η x) * Real.exp (-H x) = 0 := by
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
        (𝓝 (∫ x in ball x₀ r,
          (⟪gradient w x, gradient η x⟫_ℝ - f (w x) * η x) * Real.exp (-H x))) := by
      simpa only [hηn_eq] using hlim
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hpt_simp : ∀ x ∈ ball x₀ r,
      (⟪gradient w x, gradient η x⟫_ℝ - f (w x) * η x) * Real.exp (-H x) =
        ⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ -
          (f (w x) - ⟪k x, gradient w x⟫_ℝ) * ψ x := by
    intro x hx
    have hdH : DifferentiableAt ℝ H x := hH_cd.differentiable (by norm_num) x
    have hdψ : DifferentiableAt ℝ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
      ψ.contDiff.differentiable (by simp) x
    have hgrad_η : gradient η x =
        Real.exp (H x) • ((ψ x • k x) +
          gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
      have hfd : HasFDerivAt η
          (Real.exp (H x) • ((ψ x • fderiv ℝ H x) +
            fderiv ℝ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) x := by
        have hexp : HasFDerivAt (fun y => Real.exp (H y)) (Real.exp (H x) • fderiv ℝ H x) x :=
          (Real.hasDerivAt_exp (H x)).comp_hasFDerivAt x hdH.hasFDerivAt
        have hmul := hexp.mul hdψ.hasFDerivAt
        convert hmul using 1
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rw [gradient, hfd.fderiv]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).injective
      simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, map_add,
        ← hgradH x (hBS hx), gradient]
    have hexp_cancel : Real.exp (H x) * Real.exp (-H x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hgrad_η, inner_smul_right, inner_add_right, inner_smul_right,
      real_inner_comm (k x) (gradient w x)]
    simp only [η]
    calc (Real.exp (H x) * (ψ x * ⟪k x, gradient w x⟫_ℝ +
            ⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ) -
            f (w x) * (Real.exp (H x) * ψ x)) * Real.exp (-H x)
        = (Real.exp (H x) * Real.exp (-H x)) *
            (⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ -
              (f (w x) - ⟪k x, gradient w x⟫_ℝ) * ψ x) := by ring
      _ = ⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ -
            (f (w x) - ⟪k x, gradient w x⟫_ℝ) * ψ x := by rw [hexp_cancel, one_mul]
  have hInt1 : IntegrableOn
      (fun x => ⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ)
      (ball x₀ r) := by
    have hcont : ContinuousOn
        (fun x => ⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ)
        (closedBall x₀ r) :=
      hgrad_cont.inner ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (ψ.contDiff.continuous_fderiv (by simp))).continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have hInt2 : IntegrableOn
      (fun x => (f (w x) - ⟪k x, gradient w x⟫_ℝ) * ψ x) (ball x₀ r) :=
    ((hg_cont.mul ψ.contDiff.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have hdiff0 : ∫ x in ball x₀ r,
      (⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ -
        (f (w x) - ⟪k x, gradient w x⟫_ℝ) * ψ x) = 0 := by
    rw [← hη_int0]
    exact (setIntegral_congr_fun measurableSet_ball hpt_simp).symm
  rw [integral_sub hInt1 hInt2] at hdiff0
  exact sub_eq_zero.1 hdiff0

/-- Interior `C²` Schauder bootstrap for weighted Euler–Lagrange critical points on an open set
`S ⊆ ℝ^{m+1}`. Given `k ∈ C¹`, `H ∈ C²`, and `f ∈ C¹` with `∇H = k` on `S`, if `w` is `C¹` on
`S` with locally `α`-Hölder continuous gradient (`0 < α < 1`) and satisfies the weighted weak
equation `∫_S (⟪∇w, ∇φ⟫ - f(w) φ) exp (-H) = 0` for all compactly supported smooth `φ` with
`tsupport φ ⊆ S`, then `w` is `C²` at every point of `S` and solves
`-Δ w + ⟪k, ∇w⟫ = f(w)` pointwise on `S`. -/
public theorem contDiffAt_two_and_neg_laplacian_add_inner_eq_of_local_holder_gradient
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : IsOpen S)
    {k : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {f : ℝ → ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hk_cd : ContDiff ℝ 1 k) (hH_cd : ContDiff ℝ 2 H) (hf_cd : ContDiff ℝ 1 f)
    (hgradH : ∀ x ∈ S, gradient H x = k x)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw_c1 : ContDiffOn ℝ 1 w S)
    (hw_hol : ∀ x ∈ S, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (gradient w) T)
    (heq_weighted : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∫ x in S, (⟪gradient w x, gradient φ x⟫_ℝ - f (w x) * φ x) * Real.exp (-H x) = 0) :
    (∀ x ∈ S, ContDiffAt ℝ 2 w x) ∧
    (∀ x ∈ S, -Δ w x + ⟪k x, gradient w x⟫_ℝ = f (w x)) := by
  suffices hloc : ∀ x₀ ∈ S, ∃ r > 0, closedBall x₀ r ⊆ S ∧
      ContDiffOn ℝ 2 w (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, -Δ w x + ⟪k x, gradient w x⟫_ℝ = f (w x) by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, hr, -, hc2, -⟩ := hloc x hx
      exact hc2.contDiffAt (ball_mem_nhds x hr)
    · obtain ⟨r, hr, -, -, hpde⟩ := hloc x hx
      exact hpde x (mem_ball_self hr)
  intro x₀ hx₀
  obtain ⟨r, hr, hcbS⟩ := nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hx₀)
  refine ⟨r, hr, hcbS, ?_⟩
  have hBS : ball x₀ r ⊆ S := ball_subset_closedBall.trans hcbS
  let g_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => f (w x) - ⟪k x, gradient w x⟫_ℝ
  have hw_cont : ContinuousOn w (closedBall x₀ r) := hw_c1.continuousOn.mono hcbS
  have hgrad_cont : ContinuousOn (gradient w) (closedBall x₀ r) := by
    have hfd : ContinuousOn (fderiv ℝ w) (closedBall x₀ r) :=
      (hw_c1.continuousOn_fderiv_of_isOpen hS le_rfl).mono hcbS
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hfd
  have hg_cont : ContinuousOn g_rhs (closedBall x₀ r) :=
    (hf_cd.continuous.comp_continuousOn hw_cont).sub
      (hk_cd.continuous.continuousOn.inner hgrad_cont)
  -- Step 1: Unweighted weak Poisson equation on `ball x₀ r`.
  have hweak_test := setIntegral_inner_gradient_eq_of_weighted_eq hS hk_cd hH_cd hf_cd hgradH
    hw_c1 heq_weighted hcbS
  -- Step 2: Package `w` as `uB : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2`, extend to `W1p0`.
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hw_lp : MemLp w 2 (volume.restrict (ball x₀ r)) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hw_cont
    exact MemLp.of_bound ((hw_cont.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) C (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
        hC x (ball_subset_closedBall hx))
  have hgrad_lp : MemLp (gradient w) 2 (volume.restrict (ball x₀ r)) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hgrad_cont
    exact MemLp.of_bound ((hgrad_cont.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) C (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
        hC x (ball_subset_closedBall hx))
  have hg_lp : MemLp g_rhs 2 (volume.restrict (ball x₀ r)) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hg_cont
    exact MemLp.of_bound ((hg_cont.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) C (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
        hC x (ball_subset_closedBall hx))
  have hweak_raw : HasWeakFDerivOn volume ⟨ball x₀ r, isOpen_ball⟩ w
      (fun x => innerSL ℝ (gradient w x)) := by
    have hfd_loc : LocallyIntegrableOn (fderiv ℝ w) (ball x₀ r) volume :=
      (hw_c1.continuousOn_fderiv_of_isOpen hS le_rfl |>.mono hBS).locallyIntegrableOn
        isOpen_ball.measurableSet
    have hbase := hasWeakFDerivOn_of_differentiableOn
      (Ω := (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1))))) hfd_loc
      fun x hx => (hw_c1.contDiffAt (hS.mem_nhds (hBS hx))).differentiableAt one_ne_zero
    refine hbase.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    ext v
    rw [innerSL_apply_apply, inner_gradient_left]
  have hweak_lp : HasWeakFDerivOn volume ⟨ball x₀ r, isOpen_ball⟩ (hw_lp.toLp w)
      (fun x => innerSL ℝ (hgrad_lp.toLp (gradient w) x)) :=
    (hweak_raw.congr_ae hw_lp.coeFn_toLp.symm).congr_ae_deriv
      (hgrad_lp.coeFn_toLp.symm.fun_comp (innerSL ℝ))
  let uB : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2 :=
    W1p.mk (hw_lp.toLp w) (hgrad_lp.toLp (gradient w)) hweak_lp
  have huB_val : (W1p.value uB : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict (ball x₀ r)] w := by
    simpa only [uB, W1p.value_mk] using hw_lp.coeFn_toLp
  have huB_grad : (W1p.gradient uB : EuclideanSpace ℝ (Fin (m + 1)) → _)
      =ᵐ[volume.restrict (ball x₀ r)] gradient w := by
    simpa only [uB, W1p.gradient_mk] using hgrad_lp.coeFn_toLp
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (m + 1)) (ball x₀ r)
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume)
    (Omega := (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))))
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h1.upper_nonneg aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => h1.upper_bound hx eta xi)
    (fun _ _ => by simp) (fun _ _ => by simp)
  have huB_all : ∀ v : W1p0 volume ⟨ball x₀ r, isOpen_ball⟩ 2,
      energyFormH1 (fun _ => 1) 0 0 uB (v : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) =
        ∫ x in ball x₀ r, g_rhs x * W1p.value (v : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) x := by
    have htest_lp : ∀ ψ : 𝓓((⟨ball x₀ r, isOpen_ball⟩ : Opens _), ℝ),
        energyFormH1 (fun _ => 1) 0 0 uB
            (W1p.ofTestFunctionₗ volume ⟨ball x₀ r, isOpen_ball⟩ 2 ψ) =
          ∫ x in ball x₀ r, hg_lp.toLp g_rhs x * ψ x := by
      intro ψ
      rw [energyFormH1_zero_zero_eq_setIntegral (fun _ => 1) uB
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ r, isOpen_ball⟩ 2 ψ)]
      have hL : ∫ x in ball x₀ r,
          matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (W1p.gradient (W1p.ofTestFunctionₗ volume ⟨ball x₀ r, isOpen_ball⟩ 2 ψ) x)
            (W1p.gradient uB x) =
          ∫ x in ball x₀ r,
            ⟪gradient w x, gradient (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [huB_grad, gradient_ofTestFunctionₗ_ae ψ] with x hx1 hx2
        rw [hx1, hx2, matrixBilinearForm_apply, Matrix.one_mulVec,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hR : ∫ x in ball x₀ r, hg_lp.toLp g_rhs x * ψ x =
          ∫ x in ball x₀ r, g_rhs x * ψ x := by
        refine integral_congr_ae ?_
        filter_upwards [hg_lp.coeFn_toLp] with x hx
        rw [hx]
      change ∫ x in ball x₀ r, _ = _
      rw [hL, hR]
      exact hweak_test ψ
    have hall_lp :=
      (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (hg_lp.toLp g_rhs) uB).2
        htest_lp
    intro v
    refine (hall_lp v).trans (integral_congr_ae ?_)
    filter_upwards [hg_lp.coeFn_toLp] with x hx
    rw [hx]
  -- Step 3: `g_rhs` is locally `α`-Hölder on `ball x₀ r`.
  have hg_hol : ∀ x ∈ ball x₀ r, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α g_rhs T := by
    intro x hx
    obtain ⟨T, hT, Kw, hKw⟩ := hw_hol x (hBS hx)
    obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem (isOpen_ball.mem_nhds hx) hT)
    have hρB : closedBall x ρ ⊆ ball x₀ r := hρsub.trans inter_subset_left
    have hρT : closedBall x ρ ⊆ T := hρsub.trans inter_subset_right
    have hρS : closedBall x ρ ⊆ S := hρB.trans hBS
    have hdiam : ∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ, dist y z ≤ 2 * ρ := fun y hy z hz => by
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ = dist y x + dist z x := by rw [dist_comm x z]
        _ ≤ ρ + ρ := add_le_add hy hz
        _ = 2 * ρ := by ring
    obtain ⟨Lw, hLw⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn
      ((hw_c1.continuousOn_fderiv_of_isOpen hS le_rfl).mono hρS)
    have hw_lip : LipschitzOnWith Lw.toNNReal w (closedBall x ρ) :=
      (convex_closedBall x ρ).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy => (hw_c1.contDiffAt (hS.mem_nhds (hρS hy))).differentiableAt one_ne_zero)
        (fun y hy => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
          exact (hLw y hy).trans (le_max_left _ _))
    have hcomp_img : IsCompact (w '' closedBall x ρ) :=
      (isCompact_closedBall x ρ).image_of_continuousOn (hw_c1.continuousOn.mono hρS)
    obtain ⟨Rimg, hRimg⟩ := hcomp_img.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨Lf, hLf⟩ := (isCompact_closedBall (0 : ℝ) Rimg).exists_bound_of_continuousOn
      (hf_cd.continuous_fderiv one_ne_zero).continuousOn
    have hf_lip : LipschitzOnWith Lf.toNNReal f (closedBall (0 : ℝ) Rimg) :=
      (convex_closedBall (0 : ℝ) Rimg).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y _ => hf_cd.differentiable one_ne_zero y)
        (fun y hy => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
          exact (hLf y hy).trans (le_max_left _ _))
    have hfw_lip : LipschitzOnWith (Lf.toNNReal * Lw.toNNReal) (f ∘ w) (closedBall x ρ) :=
      hf_lip.comp hw_lip (fun y hy => hRimg (mem_image_of_mem w hy))
    have hfw_hol :
        HolderOnWith ((Lf.toNNReal * Lw.toNNReal) * ((2 * ρ) ^ (1 - (α : ℝ))).toNNReal)
          α (fun y => f (w y)) (closedBall x ρ) :=
      holderOnWith_of_lipschitzOnWith_bounded (by positivity) hα0 hα1.le hdiam hfw_lip
    obtain ⟨Lk, hLk⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn
      (hk_cd.continuous_fderiv one_ne_zero).continuousOn
    have hk_lip : LipschitzOnWith Lk.toNNReal k (closedBall x ρ) :=
      (convex_closedBall x ρ).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y _ => hk_cd.differentiable one_ne_zero y)
        (fun y hy => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
          exact (hLk y hy).trans (le_max_left _ _))
    have hk_hol :
        HolderOnWith (Lk.toNNReal * ((2 * ρ) ^ (1 - (α : ℝ))).toNNReal) α k (closedBall x ρ) :=
      holderOnWith_of_lipschitzOnWith_bounded (by positivity) hα0 hα1.le hdiam hk_lip
    obtain ⟨Mk, hMk⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn
      hk_cd.continuous.continuousOn
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn
      (hgrad_cont.mono (hρB.trans ball_subset_closedBall))
    have hinner_hol := holderOnWith_inner_of_holderOnWith_bounded (abs_nonneg Mk) (abs_nonneg Mg)
      (fun y hy => (hMk y hy).trans (le_abs_self _))
      (fun y hy => (hMg y hy).trans (le_abs_self _))
      hk_hol (hKw.mono hρT)
    exact ⟨closedBall x ρ, closedBall_mem_nhds x hρ, _, hfw_hol.sub hinner_hol⟩
  -- Step 4: Apply `contDiffOn_preciseRepresentative_and_neg_laplacian_eq` on `ball x₀ r`.
  obtain ⟨hc2_pr, hΔ_pr⟩ :=
    contDiffOn_preciseRepresentative_and_neg_laplacian_eq hα0 hα1 hg_lp huB_all le_rfl hg_hol
  have hpr_eq : EqOn (preciseRepresentative volume (W1p.value uB)) w (ball x₀ r) :=
    eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (W1p.hasWeakFDerivOn uB).locallyIntegrableOn
      huB_val (hw_cont.mono ball_subset_closedBall)
  refine ⟨hc2_pr.congr fun x hx => (hpr_eq hx).symm, fun x hx => ?_⟩
  have hΔeq : Δ (preciseRepresentative volume (W1p.value uB)) x = Δ w x :=
    (laplacian_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
      fun y hy => hpr_eq hy)).self_of_nhds
  have hneg := hΔ_pr x hx
  rw [hΔeq] at hneg
  dsimp only [g_rhs] at hneg
  linarith

end InteriorC2Bootstrap

end PaperLib
