/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.Spectrum.Basic

import PaperLib.Analysis.EllipticPDE.C11Sobolev
import PaperLib.Analysis.EllipticPDE.DirichletLocal
import PaperLib.Analysis.PDE.DirichletSpectrum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding

/-!
# Schrödinger Dirichlet Spectral Theory and Interior `C²` Regularity

This module establishes the variational spectral foundation and interior `C²(Ω)` elliptic
regularity for the Dirichlet Schrödinger operator `-Δ + V` on bounded open domains `Ω ⊆ ℝⁿ`
(`n ≥ 1`) with bounded potential `V ∈ L^∞(Ω)` of arbitrary sign:

* `EllipticPDE.memLp_energyIntegrand_schrodinger`,
  `EllipticPDE.isCoercive_energyFormH1L0_schrodinger`: coercivity of the shifted `H¹₀(Ω)`
  energy form `∫_Ω (‖∇u‖² + (V + σ) u²)` whenever `V + σ ≥ 0` a.e.
* `EllipticPDE.exists_schrodinger_firstEigenvalue_and_minimizer`: existence of the minimal
  Dirichlet eigenvalue `λ₁` and an `L²`-normalized weak ground state `u ∈ H¹₀(Ω)` for arbitrary
  signed `V ∈ L^∞(Ω)`.
* `EllipticPDE.abs_isWeakEigenfunction_of_isGroundState`: `|u|` belongs to `H¹₀(Ω)` with the
  same `H¹` and `L²` norms and satisfies the same weak eigenvalue equation.
* `EllipticPDE.exists_contDiffOn_two_schrodinger_eigenfunction`: interior `W^{2,p}` bootstrap,
  De Giorgi–Nash–Moser Hölder continuity, and interior `C²(Ω)` classical regularity for weak
  eigenfunctions when `V ∈ L^∞(Ω)` is locally `α`-Hölder on `Ω`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace EllipticPDE

/-! ### 1. Coercivity and variational existence for signed bounded potentials -/

section Variational

private lemma ae_abs_le_top_bound {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |V x| ≤ (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1 := by
  filter_upwards [ae_le_eLpNormEssSup (f := V)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  have h1 : ‖V x‖ ≤ (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal :=
    (ENNReal.toReal_le_toReal eNorm_ne_top hV.eLpNorm_lt_top.ne).2
      (hx.trans eLpNormEssSup_le_eLpNorm_top)
  rw [Real.norm_eq_abs] at h1
  linarith

/-- An essentially bounded potential `V ∈ L^∞(Ω)` gives an essentially bounded divergence-form
energy integrand for `(1, 0, V)` on `Ω`. -/
theorem memLp_energyIntegrand_schrodinger {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let M : ℝ := (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1
  have hM : 0 ≤ M := by positivity
  let V' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (-M) (min M (V x))
  have hV_ae : V =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] V' := by
    filter_upwards [ae_abs_le_top_bound hV] with x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    dsimp only [V']
    rw [min_eq_right h2, max_eq_right h1]
  have hV'_meas : AEStronglyMeasurable V' (volume.restrict (Ω : Set _)) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hV.aestronglyMeasurable
  have hmem' : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V' x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine memLp_energyIntegrand_of_bounds (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
      (b := 0) (c := V') (Lam := 1) (beta := 0) (gamma := M) zero_le_one
      aestronglyMeasurable_const aestronglyMeasurable_const hV'_meas
      (fun _ _ η ξ ↦ by
        have hdot : η.ofLp ⬝ᵥ ξ.ofLp = ⟪ξ, η⟫_ℝ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [Matrix.one_mulVec, one_mul, hdot, real_inner_comm]
        exact abs_real_inner_le_norm η ξ)
      (fun _ _ ↦ by simp) (fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  refine hmem'.ae_eq ?_
  filter_upwards [hV_ae] with x hx
  rw [hx]

private lemma energyFormH1_schrodinger_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 V u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ + V x * W1p.value u x * W1p.value v x := by
  rw [energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_one_apply, driftForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul, add_zero, massForm_apply]
  rw [show (W1p.gradient v x).ofLp ⬝ᵥ (W1p.gradient u x).ofLp =
    ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]

/-- **Coercivity of the nonnegative shifted Schrödinger energy form.**
On a bounded open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), if `V ∈ L^∞(Ω)` satisfies `0 ≤ V x + σ` a.e. on `Ω`,
then `(1, 0, V + σ)` defines an essentially bounded, symmetric, coercive `H¹₀(Ω)` energy form. -/
theorem isCoercive_energyFormH1L0_schrodinger {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {σ : ℝ} (hσ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ V x + σ) :
    IsCoercive (energyFormH1L0 (memLp_energyIntegrand_schrodinger
      (Ω := Ω) (V := fun x ↦ V x + σ) (hV.add (memLp_top_const σ)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let R' : ℝ := max R 1
  have hR' : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 R' :=
    hR.trans (ball_subset_ball (le_max_left R 1))
  have hVσ : MemLp (fun x ↦ V x + σ) (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _)) :=
    hV.add (memLp_top_const σ)
  have hpoinc : ∀ w : W1p0 volume Ω 2,
      ‖W1p.value (w : W1p volume Ω 2)‖ ≤ 2 * R' * ‖W1p.gradient (w : W1p volume Ω 2)‖ := fun w ↦
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR' w.2
  let C : ℝ := 1 / (1 + (2 * R') ^ 2)
  have hC : 0 < C := by positivity
  refine isCoercive_energyFormH1L0 _ hC fun w ↦ ?_
  have hnorm_sq : ‖w‖ ^ 2 = ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 +
      ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : W1p volume Ω 2)
  have hw_le : C * ‖w‖ ^ 2 ≤ ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
    have hp := hpoinc w
    have hv_sq : ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        (2 * R') ^ 2 * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
      have h0 : 0 ≤ ‖W1p.value (w : W1p volume Ω 2)‖ := norm_nonneg _
      nlinarith
    rw [hnorm_sq]
    have hmul : ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 + ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 ≤
        (1 + (2 * R') ^ 2) * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by linarith
    calc C * (‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 + ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2)
        ≤ C * ((1 + (2 * R') ^ 2) * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul hC.le
      _ = ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
          dsimp only [C]; field_simp
  have hgrad_eq : ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ⟪W1p.gradient (w : W1p volume Ω 2) x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hnonneg : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      (V x + σ) * W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hσ] with x hx
    change 0 ≤ (V x + σ) * W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x
    rw [mul_assoc]
    exact mul_nonneg hx (mul_self_nonneg _)
  have hi1 : Integrable (fun x ↦
      ⟪W1p.gradient (w : W1p volume Ω 2) x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).integrable_inner
      (Lp.memLp (W1p.gradient (w : W1p volume Ω 2)))
  have hi2 : Integrable (fun x ↦
      (V x + σ) * W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) := by
    have hv2 : MemLp (fun x ↦ W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x)
        1 (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value (w : W1p volume Ω 2))).fun_mul
        (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
    have hprod := memLp_one_iff_integrable.1 (hVσ.fun_mul hv2)
    simpa [mul_assoc] using hprod
  rw [energyFormH1_schrodinger_eq, integral_add hi1 hi2]
  linarith

private lemma w1p0_value_ne_zero {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u₀ : W1p0 volume Ω 2} (hu₀_ne : u₀ ≠ 0) :
    W1p.value (u₀ : W1p volume Ω 2) ≠ 0 := by
  intro h0
  apply hu₀_ne
  have hz : W1p.value (0 : W1p volume Ω 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  exact Subtype.ext (W1p.ext_value (h0.trans hz.symm))

private lemma smul_valueL_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) (u : W1p0 volume Ω 2) :
    W1p.value (c • (u : W1p volume Ω 2)) = c • W1p.value (u : W1p volume Ω 2) := by
  simpa only [W1p.valueL_apply] using
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_smul c (u : W1p volume Ω 2)

private noncomputable def normalizeW1p0 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u₀ : W1p0 volume Ω 2) : W1p0 volume Ω 2 :=
  ‖W1p.value (u₀ : W1p volume Ω 2)‖⁻¹ • u₀

private lemma normalizeW1p0_ne_zero {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u₀ : W1p0 volume Ω 2} (hu₀_ne : u₀ ≠ 0) : normalizeW1p0 u₀ ≠ 0 :=
  smul_ne_zero (inv_ne_zero (norm_pos_iff.2 (w1p0_value_ne_zero hu₀_ne)).ne') hu₀_ne

private lemma normalizeW1p0_norm_value {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u₀ : W1p0 volume Ω 2} (hu₀_ne : u₀ ≠ 0) :
    ‖W1p.value (normalizeW1p0 u₀ : W1p volume Ω 2)‖ = 1 := by
  have hnorm_pos : 0 < ‖W1p.value (u₀ : W1p volume Ω 2)‖ :=
    norm_pos_iff.2 (w1p0_value_ne_zero hu₀_ne)
  have hcoe : (normalizeW1p0 u₀ : W1p volume Ω 2) =
      ‖W1p.value (u₀ : W1p volume Ω 2)‖⁻¹ • (u₀ : W1p volume Ω 2) := rfl
  rw [hcoe, smul_valueL_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 hnorm_pos.le)]
  exact inv_mul_cancel₀ hnorm_pos.ne'

private lemma normalizeW1p0_weak_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} {u₀ : W1p0 volume Ω 2}
    (hu₀_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 V (normalizeW1p0 u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) =
      lam * ⟪W1p.value (normalizeW1p0 u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  let c : ℝ := ‖W1p.value (u₀ : W1p volume Ω 2)‖⁻¹
  have hcoe : (normalizeW1p0 u₀ : W1p volume Ω 2) = c • (u₀ : W1p volume Ω 2) := rfl
  have hL : energyFormH1 (fun _ ↦ 1) 0 V (normalizeW1p0 u₀ : W1p volume Ω 2)
        (v : W1p volume Ω 2) =
      c * energyFormH1 (fun _ ↦ 1) 0 V (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) :=
    hcoe ▸ energyFormH1_smul_left _ _ _ c (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2)
  have hR : ⟪W1p.value (normalizeW1p0 u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ =
      c * ⟪W1p.value (u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
    rw [hcoe, smul_valueL_eq c u₀, inner_smul_left, conj_trivial]
  calc energyFormH1 (fun _ ↦ 1) 0 V (normalizeW1p0 u₀ : W1p volume Ω 2) (v : W1p volume Ω 2)
      = c * energyFormH1 (fun _ ↦ 1) 0 V (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) := hL
    _ = c * (lam * ⟪W1p.value (u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :=
        congrArg (c * ·) (hu₀_eq v)
    _ = lam * (c * ⟪W1p.value (u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :=
        mul_left_comm c lam _
    _ = lam * ⟪W1p.value (normalizeW1p0 u₀ : W1p volume Ω 2),
          W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
        congrArg (lam * ·) hR.symm

private lemma rayleigh_isLeast_of_eigenvector {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu_ne : u ≠ 0) (hu_norm : ‖W1p.value (u : W1p volume Ω 2)‖ = 1)
    (hu_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (hmin : ∀ w : W1p0 volume Ω 2,
      lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2)) :
    IsLeast
      {r : ℝ | ∃ w : W1p0 volume Ω 2, w ≠ 0 ∧
        r = energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) /
          ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2}
      lam := by
  refine ⟨⟨u, hu_ne, ?_⟩, ?_⟩
  · have h1 := hu_eq u
    rw [real_inner_self_eq_norm_sq, hu_norm] at h1
    rw [h1, hu_norm]
    norm_num
  · rintro r ⟨w, hw_ne, rfl⟩
    have hw_pos : 0 < ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (w1p0_value_ne_zero hw_ne))
    exact (le_div_iff₀ hw_pos).2 (hmin w)

private lemma scalar_shift_le_of_eq {lamM M E_M E_V N : ℝ}
    (h1 : lamM * N ≤ E_M) (h2 : E_M = E_V + M * N) :
    (lamM - M) * N ≤ E_V := by
  linarith

private lemma schrodinger_isDirichletEigenvalue_sub {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : ℝ) (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hcoeffM : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x + M))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hcoerM : IsCoercive (energyFormH1L0 hcoeffM))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 V
      (firstDirichletEigenvalue hcoeffM hcoerM - M) := by
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  have hsymmM : ∀ u v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
        (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
        (v : W1p volume Ω 2) (u : W1p volume Ω 2) := fun u v ↦
    energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have heigM : IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 (fun x ↦ V x + M)
      ((firstDirichletEigenvalue hcoeffM hcoerM - M) + M) := by
    rw [sub_add_cancel]
    exact isDirichletEigenvalue_first hcoeffM hcoerM hΩ_bdd hsymmM hΩ_ne
  exact (isDirichletEigenvalue_add_const_iff hcoeffV M
    (firstDirichletEigenvalue hcoeffM hcoerM - M)).1 heigM

private lemma schrodinger_rayleigh_lower_sub {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : ℝ) (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hcoeffM : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x + M))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hcoerM : IsCoercive (energyFormH1L0 hcoeffM)) (w : W1p0 volume Ω 2) :
    (firstDirichletEigenvalue hcoeffM hcoerM - M) * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  have hsymmM : ∀ u v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
        (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
        (v : W1p volume Ω 2) (u : W1p volume Ω 2) := fun u v ↦
    energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have hM := firstDirichletEigenvalue_mul_norm_value_sq_le hcoeffM hcoerM hsymmM w
  have hshift : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
        (w : W1p volume Ω 2) (w : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) +
        M * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 := by
    rw [energyFormH1_add_const_potential hcoeffV M, real_inner_self_eq_norm_sq]
  exact scalar_shift_le_of_eq hM hshift

/-- **Variational existence of the principal Schrödinger Dirichlet eigenvalue and ground state.**
For any nonempty bounded open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) and any essentially bounded potential
`V ∈ L^∞(Ω)` (of arbitrary sign), there exist `λ₁ : ℝ` and `u : W1p0 volume Ω 2`
(`‖W1p.value u‖ = 1`) that solve the weak eigenvalue problem `∫_Ω (⟪∇u, ∇v⟫ + V u v) = λ₁ ∫_Ω u v`
for all `v ∈ H¹₀(Ω)` and attain `λ₁` as the least Rayleigh quotient on `H¹₀(Ω) \ {0}`. -/
theorem exists_schrodinger_firstEigenvalue_and_minimizer {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ (lam : ℝ) (u : W1p0 volume Ω 2),
      u ≠ 0 ∧ ‖W1p.value (u : W1p volume Ω 2)‖ = 1 ∧
      IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 V lam ∧
      (∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      (∀ w : W1p0 volume Ω 2,
        lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
          energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2)) ∧
      IsLeast
        {r : ℝ | ∃ w : W1p0 volume Ω 2, w ≠ 0 ∧
          r = energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) /
            ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2}
        lam := by
  let M : ℝ :=
    (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal + 1
  have hV_shift_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ V x + M := (ae_abs_le_top_bound hV).mono fun x hx ↦ by
    dsimp only [M]; linarith [(abs_le.1 hx).1]
  have hcoeffM := memLp_energyIntegrand_schrodinger (Ω := Ω) (V := fun x ↦ V x + M)
    (hV.add (memLp_top_const M))
  have hcoerM := isCoercive_energyFormH1L0_schrodinger hn hΩ_bdd hV hV_shift_nn
  have heig := schrodinger_isDirichletEigenvalue_sub M hV hcoeffM hcoerM hΩ_ne hΩ_bdd
  have hmin := schrodinger_rayleigh_lower_sub M hV hcoeffM hcoerM
  obtain ⟨u₀, hu₀_ne, hu₀_eq⟩ := (isDirichletEigenvalue_iff _).1 heig
  refine ⟨firstDirichletEigenvalue hcoeffM hcoerM - M, normalizeW1p0 u₀,
    normalizeW1p0_ne_zero hu₀_ne, normalizeW1p0_norm_value hu₀_ne, heig,
    normalizeW1p0_weak_eq hu₀_eq, hmin,
    rayleigh_isLeast_of_eigenvector (normalizeW1p0_ne_zero hu₀_ne)
      (normalizeW1p0_norm_value hu₀_ne) (normalizeW1p0_weak_eq hu₀_eq) hmin⟩

end Variational

/-! ### 2. `|u|` preserves ground-state optimality and weak eigenfunction identity -/

section AbsGroundState

private def w1p0Abs {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) : W1p0 volume Ω 2 :=
  ⟨W1p.abs (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (u : W1p volume Ω 2),
    W1p.abs_mem_w1p0Submodule (by norm_num) u.2⟩

private lemma w1p0Abs_coe {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) :
    (w1p0Abs u : W1p volume Ω 2) =
      W1p.abs (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (u : W1p volume Ω 2) := rfl

private lemma w1p0Abs_value_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) :
    (W1p.value (w1p0Abs u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ |W1p.value (u : W1p volume Ω 2) x| :=
  w1p0Abs_coe u ▸ W1p.value_abs_ae (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (u : W1p volume Ω 2)

private lemma norm_w1p0Abs {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) : ‖w1p0Abs u‖ = ‖u‖ := by
  change ‖(w1p0Abs u : W1p volume Ω 2)‖ = ‖(u : W1p volume Ω 2)‖
  rw [w1p0Abs_coe]
  exact W1p.norm_abs (by norm_num) (u : W1p volume Ω 2)

private lemma energyIntegrand_pt_eq_of_abs {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n)} {v a b : ℝ}
    (hg : ‖g₁‖ = ‖g₂‖) (ha : a = |b|) :
    ⟪g₁, g₁⟫_ℝ + v * a * a = ⟪g₂, g₂⟫_ℝ + v * b * b := by
  have hgg : ⟪g₁, g₁⟫_ℝ = ⟪g₂, g₂⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hg]
  rw [hgg, ha, mul_assoc v, abs_mul_abs_self, mul_assoc]

private lemma norm_value_w1p0Abs {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) :
    ‖W1p.value (w1p0Abs u : W1p volume Ω 2)‖ = ‖W1p.value (u : W1p volume Ω 2)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_value_sq_eq_norm_value_sq]
  refine integral_congr_ae ?_
  filter_upwards [w1p0Abs_value_ae u] with x hx
  rw [hx, sq_abs]

private lemma energyFormH1_schrodinger_w1p0Abs_self {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 V (w1p0Abs u : W1p volume Ω 2) (w1p0Abs u : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (u : W1p volume Ω 2) := by
  have hval_ae := w1p0Abs_value_ae u
  have hgrad_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (w1p0Abs u : W1p volume Ω 2) x‖ =
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ :=
    w1p0Abs_coe u ▸ W1p.norm_gradient_abs_ae (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (u : W1p volume Ω 2)
  rw [energyFormH1_schrodinger_eq (Ω := Ω) V, energyFormH1_schrodinger_eq (Ω := Ω) V]
  refine integral_congr_ae ?_
  filter_upwards [hval_ae, hgrad_ae] with x hxv hxg
  exact energyIntegrand_pt_eq_of_abs hxg hxv

private lemma bilin_quad_expand {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : W → W → ℝ)
    (hadd_l : ∀ a b c, B (a + b) c = B a c + B b c)
    (hadd_r : ∀ a b c, B a (b + c) = B a b + B a c)
    (hsmul_l : ∀ r a b, B (r • a) b = r * B a b)
    (hsmul_r : ∀ r a b, B a (r • b) = r * B a b)
    (x y : W) (hsymm : B y x = B x y) (t : ℝ) :
    B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
  rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_l, hsmul_r, hsymm]
  ring

private lemma norm_sq_add_smul_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (t : ℝ) :
    ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_comm y x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma energyFormH1_quad_expand {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeffV : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (w v : W1p0 volume Ω 2) (t : ℝ) :
    energyFormH1 (fun _ ↦ 1) 0 V ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2)
        ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) +
        2 * t * energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (v : W1p volume Ω 2) +
        t ^ 2 * energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (v : W1p volume Ω 2) := by
  have hcoe : ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2) =
      (w : W1p volume Ω 2) + t • (v : W1p volume Ω 2) := rfl
  have hsymm : energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (w : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (v : W1p volume Ω 2) :=
    energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  rw [hcoe]
  exact bilin_quad_expand
    (energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 V)
    (fun a b c ↦ energyFormH1_add_left hcoeffV a c b)
    (fun a b c ↦ energyFormH1_add_right hcoeffV a b c)
    (fun r a b ↦ energyFormH1_smul_left _ _ _ r a b)
    (fun r a b ↦ energyFormH1_smul_right _ _ _ r a b)
    (w : W1p volume Ω 2) (v : W1p volume Ω 2) hsymm t

private lemma value_norm_sq_quad_expand {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w v : W1p0 volume Ω 2) (t : ℝ) :
    ‖W1p.value ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2)‖ ^ 2 =
      ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 +
        2 * t * ⟪W1p.value (w : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 := by
  have hcoe : W1p.value ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2) =
      W1p.value (w : W1p volume Ω 2) + t • W1p.value (v : W1p volume Ω 2) :=
    (W1p0.valueL_apply (w + t • v)).symm.trans
      (((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).map_add w (t • v)).trans
        (congrArg₂ (· + ·) (W1p0.valueL_apply w)
          (((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).map_smul t v).trans
            (congrArg (t • ·) (W1p0.valueL_apply v)))))
  rw [hcoe]
  exact norm_sq_add_smul_inner _ _ t

private lemma quad_step_of_min {lam eww ewv evv nww nwv nvv e_tot n_tot t : ℝ}
    (hpoly : lam * n_tot ≤ e_tot)
    (he : e_tot = eww + 2 * t * ewv + t ^ 2 * evv)
    (hn : n_tot = nww + 2 * t * nwv + t ^ 2 * nvv)
    (hmin : eww = lam * nww) :
    0 ≤ 2 * t * (ewv - lam * nwv) + t ^ 2 * (evv - lam * nvv) := by
  have h1 : e_tot - lam * n_tot = 2 * t * (ewv - lam * nwv) + t ^ 2 * (evv - lam * nvv) := by
    rw [he, hn, hmin]; ring
  linarith

private lemma quadratic_first_coeff_eq_zero {A B : ℝ}
    (hquad : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B) : A = 0 := by
  by_contra hAne
  have hpos : 0 < A ^ 2 := sq_pos_iff.2 hAne
  let t : ℝ := -(A / (|B| + 1))
  have ht1 : t * A = -(A ^ 2 / (|B| + 1)) := by dsimp only [t]; ring
  have hB_le : B ≤ |B| + 1 := (le_abs_self B).trans (by linarith)
  have hbad := hquad t
  have h2 : t ^ 2 * B ≤ A ^ 2 / (|B| + 1) := by
    have ht2 : t ^ 2 * B = A ^ 2 * B / (|B| + 1) ^ 2 := by dsimp only [t]; field_simp
    have hnum : A ^ 2 * B ≤ A ^ 2 * (|B| + 1) := mul_le_mul_of_nonneg_left hB_le (sq_nonneg A)
    rw [ht2, div_le_div_iff₀ (by positivity) (by positivity),
      show A ^ 2 * (|B| + 1) ^ 2 = (A ^ 2 * (|B| + 1)) * (|B| + 1) by ring]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  have hposA : 0 < A ^ 2 / (|B| + 1) := div_pos hpos (by positivity)
  linarith

/-- If `u ∈ H¹₀(Ω)` minimizes the Schrödinger Rayleigh quotient for `λ` (meaning
`λ ∫ w² ≤ ∫ (‖∇w‖² + V w²)` for all `w ∈ H¹₀(Ω)` and equality holds at `u`), then `|u|` also
belongs to `H¹₀(Ω)` and satisfies the same weak Schrödinger eigenvalue equation. -/
theorem abs_isWeakEigenfunction_of_isGroundState {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ}
    (hmin : ∀ w : W1p0 volume Ω 2,
      lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    {u : W1p0 volume Ω 2}
    (hu_min : energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (u : W1p volume Ω 2) =
      lam * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2) :
    ∃ w : W1p0 volume Ω 2,
      (W1p.value (w : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ |W1p.value (u : W1p volume Ω 2) x|) ∧
      ‖w‖ = ‖u‖ ∧ ‖W1p.value (w : W1p volume Ω 2)‖ = ‖W1p.value (u : W1p volume Ω 2)‖ ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (v : W1p volume Ω 2) =
          lam * ⟪W1p.value (w : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  have hval_norm := norm_value_w1p0Abs u
  have hw_min : energyFormH1 (fun _ ↦ 1) 0 V (w1p0Abs u : W1p volume Ω 2)
        (w1p0Abs u : W1p volume Ω 2) =
      lam * ‖W1p.value (w1p0Abs u : W1p volume Ω 2)‖ ^ 2 :=
    (energyFormH1_schrodinger_w1p0Abs_self V u).trans
      (hu_min.trans (congrArg (lam * · ^ 2) hval_norm.symm))
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  refine ⟨w1p0Abs u, w1p0Abs_value_ae u, norm_w1p0Abs u, hval_norm, fun v ↦ ?_⟩
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * (energyFormH1 (fun _ ↦ 1) 0 V (w1p0Abs u : W1p volume Ω 2)
          (v : W1p volume Ω 2) -
          lam * ⟪W1p.value (w1p0Abs u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) +
        t ^ 2 * (energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (v : W1p volume Ω 2) -
          lam * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2) := fun t ↦
    quad_step_of_min (hmin (w1p0Abs u + t • v)) (energyFormH1_quad_expand hcoeffV (w1p0Abs u) v t)
      (value_norm_sq_quad_expand (w1p0Abs u) v t) hw_min
  exact sub_eq_zero.1 (quadratic_first_coeff_eq_zero hquad)

end AbsGroundState

/-! ### 3. Interior `C²(Ω)` regularity of weak Schrödinger eigenfunctions -/

section InteriorC2

private lemma abs_le_of_holderOnWith {n : ℕ} {γ K : ℝ≥0} (hγ : 0 ≤ (γ : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) {D : ℝ} (hD : ∀ x ∈ S, dist x x₀ ≤ D)
    (hf : HolderOnWith K γ f S) :
    ∀ x ∈ S, |f x| ≤ |f x₀| + (K : ℝ) * D ^ (γ : ℝ) := fun x hx ↦ by
  have hd := hf.dist_le hx hx₀
  rw [Real.dist_eq] at hd
  have hpow : dist x x₀ ^ (γ : ℝ) ≤ D ^ (γ : ℝ) :=
    Real.rpow_le_rpow dist_nonneg (hD x hx) hγ
  have hto : |f x - f x₀| ≤ (K : ℝ) * D ^ (γ : ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_left hpow K.coe_nonneg)
  linarith [abs_sub_abs_le_abs_sub (f x) (f x₀)]

private lemma holderOnWith_mul_of_bounded {n : ℕ} {α₀ α₁ : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSb : Bornology.IsBounded S)
    {Kf Kg : ℝ≥0} (hf : HolderOnWith Kf α₀ f S) (hg : HolderOnWith Kg α₁ g S) :
    ∃ K : ℝ≥0, HolderOnWith K (min α₀ α₁) (fun x ↦ f x * g x) S := by
  let γ : ℝ≥0 := min α₀ α₁
  obtain ⟨Kf', hf'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨Kf, hf⟩ (min_le_left α₀ α₁) hSb
  obtain ⟨Kg', hg'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨Kg, hg⟩ (min_le_right α₀ α₁) hSb
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, Set.Subsingleton.holderOnWith subsingleton_empty _ _ _⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hSb
  have hD_nn : ∀ x ∈ S, dist x x₀ ≤ D := fun x hx ↦ hD hx hx₀
  have hγ_nn : (0 : ℝ) ≤ (γ : ℝ) := γ.coe_nonneg
  have hfb := abs_le_of_holderOnWith hγ_nn hx₀ hD_nn hf'
  have hgb := abs_le_of_holderOnWith hγ_nn hx₀ hD_nn hg'
  let Mf : ℝ≥0 := Real.toNNReal (|f x₀| + (Kf' : ℝ) * D ^ (γ : ℝ))
  let Mg : ℝ≥0 := Real.toNNReal (|g x₀| + (Kg' : ℝ) * D ^ (γ : ℝ))
  refine ⟨Mf * Kg' + Mg * Kf', HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hd1 := hf'.dist_le hx hy
  have hd2 := hg'.dist_le hx hy
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have hMf : |f x| ≤ Mf := (hfb x hx).trans (Real.le_coe_toNNReal _)
  have hMg : |g y| ≤ Mg := (hgb y hy).trans (Real.le_coe_toNNReal _)
  calc |f x * g x - f y * g y|
      = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Mf : ℝ) * ((Kg' : ℝ) * dist x y ^ (γ : ℝ)) +
          ((Kf' : ℝ) * dist x y ^ (γ : ℝ)) * (Mg : ℝ) := by gcongr
    _ = ((Mf * Kg' + Mg * Kf' : ℝ≥0) : ℝ) * dist x y ^ (γ : ℝ) := by push_cast; ring

private lemma schrodinger_weak_laplacian_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((lam - V x) * W1p.value (u : W1p volume Ω 2) x) *
            W1p.value (v : W1p volume Ω 2) x := fun v ↦ by
  have h1 := energyFormH1_schrodinger_eq (Ω := Ω) 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2)
  have h2 := energyFormH1_schrodinger_eq (Ω := Ω) V (u : W1p volume Ω 2) (v : W1p volume Ω 2)
  have huv := hu v
  have hi_grad : Integrable (fun x ↦
      ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.gradient (u : W1p volume Ω 2))).integrable_inner
      (Lp.memLp (W1p.gradient (v : W1p volume Ω 2)))
  have hi_pot : Integrable (fun x ↦
      V x * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) := by
    have huv2 : MemLp (fun x ↦ W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)
        1 (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value (u : W1p volume Ω 2))).fun_mul
        (Lp.memLp (W1p.value (v : W1p volume Ω 2)))
    simpa [mul_assoc] using memLp_one_iff_integrable.1 (hV.fun_mul huv2)
  rw [h2, integral_add hi_grad hi_pot] at huv
  have hlin : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ =
      (lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x) -
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        V x * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x := by
    rw [W1p.inner_value_eq_setIntegral] at huv
    linarith
  have hi_lam : Integrable (fun x ↦
      lam * (W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x))
      (volume.restrict (Ω : Set _)) :=
    ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable_mul
      (Lp.memLp (W1p.value (v : W1p volume Ω 2)))).const_mul lam
  rw [h1]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [hlin, ← integral_const_mul, ← integral_sub hi_lam hi_pot]
  refine integral_congr_ae ?_
  filter_upwards with x
  ring

private lemma energyFormH1_schrodinger_zero_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [energyFormH1_schrodinger_eq (Ω := Ω) 0 u v]
  simp only [Pi.zero_apply, zero_mul, add_zero]

private lemma test_integral_neg_sub_eq_zero {m : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (φ : 𝓓(B, ℝ))
    (hhi1 : Integrable
      (fun x ↦ (-f₁ x) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hhi2 : Integrable
      (fun x ↦ f₂ x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (h_eq : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (-f₁ x) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        f₂ x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) :
    ∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • (-f₁ x - f₂ x) = 0 := by
  have hcon : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • (-f₁ x - f₂ x) =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ((-f₁ x) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
          f₂ x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
    refine integral_congr_ae ?_
    filter_upwards with x
    simp only [smul_eq_mul]; ring
  have hset : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • (-f₁ x - f₂ x) = 0 := by
    rw [hcon, integral_sub hhi1 hhi2, h_eq, sub_self]
  rw [← hset]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]).symm

private lemma wkpWeakLaplacian_schrodinger_test_eq {m : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (hBΩ : B ≤ Ω)
    {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {w₂ : Wkp volume B 2 2}
    (hw₂ : (Wkp.value 2 w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      W1p.value (u : W1p volume Ω 2))
    (φ : 𝓓(B, ℝ)) :
    ∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x •
      (-((wkpWeakLaplacian w₂ : Lp ℝ 2 (volume.restrict (B : Set _))) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
        (lam - V x) * Wkp.value 2 w₂ x) = 0 := by
  let φB : W1p0 volume B 2 :=
    ⟨W1p.ofTestFunctionₗ volume B 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hval_uB : (W1p.value (Wkp.firstOrder 1 w₂) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict (B : Set _)]
      W1p.value (W1p.restrictL hBΩ (u : W1p volume Ω 2)) := by
    rw [Wkp.value_firstOrder]
    exact hw₂.trans (W1p.value_restrictL_ae hBΩ (u : W1p volume Ω 2)).symm
  have hgrad_uB : (W1p.gradient (Wkp.firstOrder 1 w₂) :
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      =ᵐ[volume.restrict (B : Set _)]
      W1p.gradient (W1p.restrictL hBΩ (u : W1p volume Ω 2)) := by
    have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 w₂)).ae_eq
      ((W1p.hasWeakFDerivOn (W1p.restrictL hBΩ (u : W1p volume Ω 2))).congr_ae hval_uB.symm)
    filter_upwards [h] with x hx
    exact innerSL_inj.1 hx
  have hgreen :=
    PaperLib.Analysis.EllipticPDE.integral_neg_wkpWeakLaplacian_mul_of_mem_w1p0 w₂ φB.2
  have hgrad_int : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ⟪W1p.gradient (Wkp.firstOrder 1 w₂) x, W1p.gradient (φB : W1p volume B 2) x⟫_ℝ =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ⟪W1p.gradient (W1p.restrictL hBΩ (u : W1p volume Ω 2)) x,
          W1p.gradient (φB : W1p volume B 2) x⟫_ℝ :=
    integral_congr_ae (hgrad_uB.mono fun x hx ↦ congrArg (⟪·, _⟫_ℝ) hx)
  have hu_lap := schrodinger_weak_laplacian_eq (Ω := Ω) hV hu
  have hu_B := energyFormH1_restrictL_eq_setIntegral hBΩ hu_lap φB
  have h_rhs : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ((lam - V x) * W1p.value (u : W1p volume Ω 2) x) * W1p.value (φB : W1p volume B 2) x =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ((lam - V x) * Wkp.value 2 w₂ x) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hw₂,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ] with x hx1 hx2
    change ((lam - V x) * W1p.value (u : W1p volume Ω 2) x) *
        W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) x =
      ((lam - V x) * Wkp.value 2 w₂ x) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x
    rw [hx1, hx2]
  have h_lhs : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
          W1p.value (φB : W1p volume B 2) x =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ] with x hx
    change (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
        W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) x =
      (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x
    rw [hx]
  have h_eq : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ((lam - V x) * Wkp.value 2 w₂ x) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    calc ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x
        = ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
              W1p.value (φB : W1p volume B 2) x := h_lhs.symm
      _ = ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            ⟪W1p.gradient (Wkp.firstOrder 1 w₂) x,
              W1p.gradient (φB : W1p volume B 2) x⟫_ℝ := hgreen
      _ = ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            ⟪W1p.gradient (W1p.restrictL hBΩ (u : W1p volume Ω 2)) x,
              W1p.gradient (φB : W1p volume B 2) x⟫_ℝ := hgrad_int
      _ = energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 0
            (W1p.restrictL hBΩ (u : W1p volume Ω 2)) (φB : W1p volume B 2) :=
          (energyFormH1_schrodinger_zero_eq
            (W1p.restrictL hBΩ (u : W1p volume Ω 2)) (φB : W1p volume B 2)).symm
      _ = ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            ((lam - V x) * W1p.value (u : W1p volume Ω 2) x) *
              W1p.value (φB : W1p volume B 2) x := hu_B
      _ = ∫ x in (B : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            ((lam - V x) * Wkp.value 2 w₂ x) *
              (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := h_rhs
  have hmem_φ : MemLp (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    (Lp.memLp (testFunctionLp (mu := volume) (Omega := B) 2 φ)).ae_eq
      (testFunctionLp_apply_ae 2 φ)
  have hhi1 : Integrable (fun x ↦
      (-(wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) *
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ((Lp.memLp (wkpWeakLaplacian w₂)).neg).integrable_mul hmem_φ
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ (Ω : Set _) :=
    SetLike.coe_subset_coe.mpr hBΩ
  have hV_B : MemLp (fun x ↦ lam - V x) (⊤ : ℝ≥0∞)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ((memLp_top_const lam).sub hV).mono_measure (Measure.restrict_mono hB_sub le_rfl)
  have hmem_f : MemLp (fun x ↦ (lam - V x) * Wkp.value 2 w₂ x) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    hV_B.fun_mul (Lp.memLp (Wkp.value 2 w₂))
  have hhi2 : Integrable (fun x ↦
      ((lam - V x) * Wkp.value 2 w₂ x) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    hmem_f.integrable_mul hmem_φ
  exact test_integral_neg_sub_eq_zero φ hhi1 hhi2 h_eq

private lemma strongNonDivergenceOp_wkp_sub_ae_eq {m : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (hBΩ : B ≤ Ω)
    (hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) {w : Wkp volume B p 2}
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      W1p.value (u : W1p volume Ω 2)) :
    strongNonDivergenceOp (fun _ ↦ 1) 0 0 w =ᵐ[volume.restrict (B : Set _)]
      fun x ↦ (V x - lam) * Wkp.value 2 w x := by
  obtain ⟨w₂, hw₂_ae, -⟩ := DirichletW2p.exists_wkp2_of_le_of_isBounded hB_bdd hp2 w
  have hw_diff := DirichletW2p.wkp2_ae_eq_of_value_ae_eq hw₂_ae
  have hop_eq : strongNonDivergenceOp (fun _ ↦ 1) 0 0 w =ᵐ[volume.restrict (B : Set _)]
      strongNonDivergenceOp (fun _ ↦ 1) 0 0 w₂ := by
    filter_upwards [hw_diff.2] with x hx
    rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply]
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
    rw [hx]
  have hloc : LocallyIntegrableOn
      (fun x ↦ -((wkpWeakLaplacian w₂ : Lp ℝ 2 (volume.restrict (B : Set _))) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
        (lam - V x) * Wkp.value 2 w₂ x)
      (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) volume := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (B.isOpen.mem_nhds hx)
    have : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x r).measure_lt_top⟩
    have hV_B : MemLp (fun x ↦ lam - V x) (⊤ : ℝ≥0∞) (volume.restrict (B : Set _)) :=
      ((memLp_top_const lam).sub hV).mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hBΩ) le_rfl)
    have hmem_all : MemLp
        (fun x ↦ -((wkpWeakLaplacian w₂ : Lp ℝ 2 (volume.restrict (B : Set _))) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
          (lam - V x) * Wkp.value 2 w₂ x)
        2 (volume.restrict (B : Set _)) :=
      (Lp.memLp (wkpWeakLaplacian w₂)).neg.sub (hV_B.fun_mul (Lp.memLp (Wkp.value 2 w₂)))
    exact ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
      (hmem_all.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable one_le_two⟩
  have hae0 := B.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun g hcd hcs hts ↦ wkpWeakLaplacian_schrodinger_test_eq hBΩ hV hu
      (hw₂_ae.trans hw) ⟨g, hcd, hcs, hts⟩
  have hlap₂ : (wkpWeakLaplacian w₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict (B : Set _)] fun x ↦ (V x - lam) * Wkp.value 2 w₂ x := by
    filter_upwards [ae_restrict_of_ae hae0, ae_restrict_mem B.isOpen.measurableSet] with x hx hxB
    have h1 := hx hxB
    linarith
  filter_upwards [hop_eq,
    PaperLib.Analysis.EllipticPDE.wkpWeakLaplacian_ae_eq_strongNonDivergenceOp w₂, hlap₂,
    hw₂_ae] with
    x h1 h2 h3 h4
  rw [h1, ← h2, h3, h4]

private lemma interior_schrodinger_bootstrap_chain {m : ℕ}
    {Ω V₀ : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hV₀Ω : V₀ ≤ Ω)
    {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀V₀ : x₀ ∈ (V₀ : Set _))
    (hV₀_bdd : Bornology.IsBounded (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (U₀ : Wkp volume V₀ 2 2)
    (hU₀_ae : (Wkp.value 2 U₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (V₀ : Set _)]
      W1p.value (u : W1p volume Ω 2)) :
    let r_exp : ℝ≥0 := 2 * (m + 1 : ℝ≥0)
    ∃ (W : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
      x₀ ∈ (W : Set _) ∧ W ≤ V₀ ∧
      MemLp (W1p.value (u : W1p volume Ω 2)) (r_exp : ℝ≥0∞) (volume.restrict (W : Set _)) := by
  let r_exp : ℝ≥0 := 2 * (m + 1 : ℝ≥0)
  let invR : ℕ → ℝ := fun k ↦
    max (1 / (2 * ((m + 1 : ℕ) : ℝ))) ((2 : ℝ)⁻¹ - (k : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)))
  have hinvR_pos : ∀ k, 0 < invR k := fun k ↦ lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hinvR_le_half : ∀ k, invR k ≤ 1 / 2 := fun k ↦ by
    refine max_le ?_ (by simpa only [one_div] using sub_le_self (2 : ℝ)⁻¹ (by positivity))
    have h1 : (2 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    exact (one_div_le_one_div_of_le (by norm_num) h1).trans (by norm_num)
  let rNN : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (invR k)⁻¹
  have hrNN_coe : ∀ k, (rNN k : ℝ) = (invR k)⁻¹ := fun k ↦
    Real.coe_toNNReal _ (inv_nonneg.2 (hinvR_pos k).le)
  have hrNN_ge2 : ∀ k, (2 : ℝ≥0∞) ≤ (rNN k : ℝ≥0∞) := fun k ↦ by
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl, ENNReal.coe_le_coe]
    change (2 : ℝ) ≤ (rNN k : ℝ)
    rw [hrNN_coe k]
    exact (le_inv_comm₀ (by norm_num) (hinvR_pos k)).2 (by
      have hk := hinvR_le_half k
      norm_num at hk ⊢; linarith)
  have hrNN_gt1 : ∀ k, 1 < (rNN k : ℝ≥0∞) := fun k ↦
    lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) (hrNN_ge2 k)
  have hboot : ∀ k : ℕ,
      ∃ (W : Opens (EuclideanSpace ℝ (Fin (m + 1)))), x₀ ∈ (W : Set _) ∧ W ≤ V₀ ∧
        let _ : Fact (1 ≤ (rNN k : ℝ≥0∞)) := Fact.mk (hrNN_gt1 k).le
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) W (rNN k : ℝ≥0∞) 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (W : Set _)]
            Wkp.value 2 U₀ := by
    intro k
    induction k with
    | zero =>
      let _ : Fact (1 ≤ (rNN 0 : ℝ≥0∞)) := Fact.mk (hrNN_gt1 0).le
      have h0_eq : (rNN 0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) := by
        have hi0 : invR 0 = (2 : ℝ)⁻¹ := by
          simp only [invR, Nat.cast_zero, zero_div, sub_zero]
          refine max_eq_right ?_
          have : (2 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            linarith
          exact (div_le_iff₀ (by positivity)).2 (by linarith)
        rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl, ENNReal.coe_le_coe]
        change (rNN 0 : ℝ) ≤ 2
        rw [hrNN_coe 0, hi0, inv_inv]
      obtain ⟨w₀, hw₀_ae, -⟩ :=
        DirichletW2p.exists_wkp2_of_le_of_isBounded (Omega := V₀) hV₀_bdd h0_eq U₀
      exact ⟨V₀, hx₀V₀, le_rfl, w₀, hw₀_ae⟩
    | succ k ih =>
      let _ : Fact (1 ≤ (rNN k : ℝ≥0∞)) := Fact.mk (hrNN_gt1 k).le
      let _ : Fact (1 ≤ (rNN (k + 1) : ℝ≥0∞)) := Fact.mk (hrNN_gt1 (k + 1)).le
      obtain ⟨W, hx₀W, hWV₀, w, hw_ae⟩ := ih
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hx₀W)
      let B : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ ρ, isOpen_ball⟩
      have hBW : B ≤ W := ball_subset_closedBall.trans hρ_sub
      have hBV₀ : B ≤ V₀ := hBW.trans hWV₀
      have hBΩ : B ≤ Ω := hBV₀.trans hV₀Ω
      have hle : rNN k ≤ rNN (k + 1) := by
        change (rNN k : ℝ) ≤ (rNN (k + 1) : ℝ)
        rw [hrNN_coe k, hrNN_coe (k + 1)]
        refine inv_anti₀ (hinvR_pos (k + 1)) (max_le_max_left _ ?_)
        have : (k : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by gcongr; omega
        linarith
      have hgap : (rNN k : ℝ)⁻¹ - (rNN (k + 1) : ℝ)⁻¹ < ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hrNN_coe k, hrNN_coe (k + 1), inv_inv, inv_inv]
        have h1 : invR k - invR (k + 1) ≤ (2 * ((m + 1 : ℕ) : ℝ))⁻¹ := by
          dsimp only [invR]
          have hdiff : ((2 : ℝ)⁻¹ - (k : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) -
              ((2 : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) =
              (2 * ((m + 1 : ℕ) : ℝ))⁻¹ := by push_cast; ring
          rcases le_total (1 / (2 * ((m + 1 : ℕ) : ℝ)))
              ((2 : ℝ)⁻¹ - (k : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) with hk1 | hk1
          · rw [max_eq_right hk1]
            have hle2 := le_max_right (1 / (2 * ((m + 1 : ℕ) : ℝ)))
              ((2 : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)))
            linarith
          · rw [max_eq_left hk1]
            have hle2 := le_max_left (1 / (2 * ((m + 1 : ℕ) : ℝ)))
              ((2 : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)))
            have hpos_m : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
            linarith [inv_pos.2 hpos_m]
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        linarith [show (2 * ((m + 1 : ℕ) : ℝ))⁻¹ < ((m + 1 : ℕ) : ℝ)⁻¹ by
          rw [inv_lt_inv₀ (by positivity) hm_pos]; linarith]
      obtain ⟨C_sob, hC_sob⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := volume)
        (Ω := W) hle (by simpa only [finrank_euclideanSpace_fin, Fintype.card_fin] using hgap)
        (isBounded_ball.isCompact_closure) (closure_ball_subset_closedBall.trans hρ_sub)
      have hmem_wB :
          MemLp (Wkp.value 2 w) (rNN (k + 1) : ℝ≥0∞) (volume.restrict (B : Set _)) := by
        have := hC_sob (Wkp.firstOrder 1 w)
        rw [Wkp.value_firstOrder] at this
        exact this.trans_lt (by finiteness)
      let wB : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) B (rNN k : ℝ≥0∞) 2 :=
        Wkp.restrictL hBW 2 w
      have hwB_eq : (Wkp.value 2 wB : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          =ᵐ[volume.restrict (B : Set _)] Wkp.value 2 U₀ :=
        (Wkp.value_restrictL_ae hBW 2 w).trans (ae_restrict_of_ae_restrict_of_subset hBW hw_ae)
      have hwB_u : (Wkp.value 2 wB : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          =ᵐ[volume.restrict (B : Set _)] W1p.value (u : W1p volume Ω 2) :=
        hwB_eq.trans (ae_restrict_of_ae_restrict_of_subset hBV₀ hU₀_ae)
      have hPDE_B := strongNonDivergenceOp_wkp_sub_ae_eq hBΩ isBounded_ball hV hu
        (hrNN_ge2 k) hwB_u
      let rhsB : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ (V x - lam) * Wkp.value 2 w x
      have hrhs_mem : MemLp rhsB (rNN (k + 1) : ℝ≥0∞) (volume.restrict (B : Set _)) := by
        have hV_B : MemLp (fun x ↦ V x - lam) (⊤ : ℝ≥0∞) (volume.restrict (B : Set _)) :=
          (hV.sub (memLp_top_const lam)).mono_measure (Measure.restrict_mono hBΩ le_rfl)
        exact hV_B.fun_mul hmem_wB
      have hPDE_rhs : strongNonDivergenceOp (fun _ ↦ 1) 0 0 wB =ᵐ[volume.restrict (B : Set _)]
          rhsB := by
        filter_upwards [hPDE_B, Wkp.value_restrictL_ae hBW 2 w] with x h1 h2
        dsimp only [rhsB]
        rw [h1, show Wkp.value 2 wB x = Wkp.value 2 w x from h2]
      obtain ⟨W', hx₀W', hW'B, w', hw'⟩ := DirichletW2p.exists_interior_bootstrap_step
        (hrNN_gt1 k) (hrNN_gt1 (k + 1)) hle hgap
        (Omega := B) (a := fun _ ↦ 1) (b := 0) (c := 0) (lam := 1) (Lam := 1) (β := 0) (γ := 0)
        continuousOn_const
        (uniformlyEllipticOn_const_one_one (B : Set (EuclideanSpace ℝ (Fin (m + 1)))))
        aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
        aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
        hrhs_mem wB hPDE_rhs (mem_ball_self hρ)
      refine ⟨W', hx₀W', hW'B.trans hBV₀, w', ?_⟩
      exact hw'.trans (ae_restrict_of_ae_restrict_of_subset hW'B hwB_eq)
  obtain ⟨W, hx₀W, hWV₀, w, hw_U₀⟩ := hboot (m + 1)
  have hr_eq : rNN (m + 1) = r_exp := by
    have hi : invR (m + 1) = 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
      dsimp only [invR]
      refine max_eq_left ?_
      have hdiv : ((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) = (2 : ℝ)⁻¹ := by
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
      linarith [show (0 : ℝ) ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ)) by positivity]
    ext
    rw [hrNN_coe (m + 1), hi, one_div, inv_inv]
    push_cast [r_exp]; ring
  let _ : Fact (1 ≤ (rNN (m + 1) : ℝ≥0∞)) := Fact.mk (hrNN_gt1 (m + 1)).le
  have hw_val_mem : MemLp (Wkp.value 2 w) (r_exp : ℝ≥0∞) (volume.restrict (W : Set _)) := by
    rw [← hr_eq]
    exact Lp.memLp _
  refine ⟨W, hx₀W, hWV₀, hw_val_mem.ae_eq ?_⟩
  exact EventuallyEq.trans hw_U₀ (ae_restrict_of_ae_restrict_of_subset hWV₀ hU₀_ae)

private lemma exists_lowerOrder_ball_schrodinger {m : ℕ}
    {Ω V₀ : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (hV₀_cpt : IsCompact (closure (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hV₀_cl : closure (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ (Ω : Set _)) :
    ∃ U₀ : Wkp volume V₀ 2 2,
      (Wkp.value 2 U₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (V₀ : Set _)]
        W1p.value (u : W1p volume Ω 2) := by
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ (lam - V x) * W1p.value (u : W1p volume Ω 2) x
  have hf_mem2 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ((memLp_top_const lam).sub hV).fun_mul (Lp.memLp _)
  have hA_ell : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), (1 : ℝ) * ‖ξ‖ ^ 2 ≤
      ξ.ofLp ⬝ᵥ Matrix.mulVec (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ξ.ofLp :=
    fun ξ ↦ by
      have hdot : ξ.ofLp ⬝ᵥ ξ.ofLp = ⟪ξ, ξ⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [one_mul, Matrix.one_mulVec, hdot, real_inner_self_eq_norm_sq]
  have hu_lap := schrodinger_weak_laplacian_eq hV hu
  obtain ⟨U₀, hU₀⟩ := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL (mu := volume)
    (Omega := Ω) (A := 1) zero_lt_one hA_ell (b := 0) (c := 0) MemLp.zero MemLp.zero
    (f := hf_mem2.toLp f) (fun v ↦ (hu_lap v).trans
      (integral_congr_ae (by filter_upwards [hf_mem2.coeFn_toLp] with x hx; rw [hx])))
    hV₀_cpt hV₀_cl
  refine ⟨U₀, ?_⟩
  have h1 : Wkp.value 2 U₀ = W1p.value (Wkp.lowerOrder 1 U₀) :=
    (Wkp.value_lowerOrder_one U₀).symm
  rw [h1, hU₀]
  exact W1p.value_restrictL_ae (subset_closure.trans hV₀_cl) (u : W1p volume Ω 2)

private lemma exists_memLp_higher_ball_schrodinger {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    let r_exp : ℝ≥0 := 2 * (m + 1 : ℝ≥0)
    ∃ W : Opens (EuclideanSpace ℝ (Fin (m + 1))),
      x₀ ∈ (W : Set _) ∧ W ≤ Ω ∧
      MemLp (W1p.value (u : W1p volume Ω 2)) (r_exp : ℝ≥0∞) (volume.restrict (W : Set _)) := by
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₀)
  let V₀ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ R₀, isOpen_ball⟩
  have hV₀Ω : V₀ ≤ Ω := ball_subset_closedBall.trans hR₀_sub
  obtain ⟨U₀, hU₀_ae⟩ := exists_lowerOrder_ball_schrodinger (V₀ := V₀) hV hu
    isBounded_ball.isCompact_closure (closure_ball_subset_closedBall.trans hR₀_sub)
  obtain ⟨W, hx₀W, hWV₀, hu_W⟩ := interior_schrodinger_bootstrap_chain hV₀Ω hV hu
    (mem_ball_self hR₀) isBounded_ball U₀ hU₀_ae
  exact ⟨W, hx₀W, hWV₀.trans hV₀Ω, hu_W⟩

private lemma exists_local_holder_schrodinger_eigenfunction {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ α₀ : ℝ≥0, 0 < α₀ ∧ α₀ ≤ 1 ∧
      ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ∃ T ∈ 𝓝 x₀, ∃ K : ℝ≥0,
          HolderOnWith K α₀ (preciseRepresentative volume (W1p.value (u : W1p volume Ω 2))) T := by
  let r_exp : ℝ≥0 := 2 * (m + 1 : ℝ≥0)
  have hr_gt1 : 1 < r_exp := by
    rw [← NNReal.coe_lt_coe]
    push_cast [r_exp]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr_dim : (Fintype.card (Fin (m + 1)) : ℝ) < 2 * (r_exp : ℝ) := by
    rw [Fintype.card_fin]
    push_cast [r_exp]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨α₀, C₀, hα₀, hα₀1, -, hinhom⟩ :=
    exists_holderOnWith_preciseRepresentative_of_memLp (mu := volume) (ι := Fin (m + 1))
      (lam := 1) (Lam := 1) hr_gt1 hr_dim
  refine ⟨α₀, hα₀, hα₀1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨W, hx₀W, hWΩ, hu_W⟩ := exists_memLp_higher_ball_schrodinger hV hu hx₀
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hx₀W)
  let B₁ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
  have hB₁W : B₁ ≤ W := ball_subset_closedBall.trans hr₁_sub
  have hB₁Ω : B₁ ≤ Ω := hB₁W.trans hWΩ
  have hf_B₁ : MemLp (fun x ↦ (lam - V x) * W1p.value (u : W1p volume Ω 2) x) (r_exp : ℝ≥0∞)
      (volume.restrict (B₁ : Set _)) := by
    have hu_r : MemLp (W1p.value (u : W1p volume Ω 2)) (r_exp : ℝ≥0∞)
        (volume.restrict (B₁ : Set _)) :=
      hu_W.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.2 hB₁W) le_rfl)
    have hlamV : MemLp (fun x ↦ lam - V x) (⊤ : ℝ≥0∞) (volume.restrict (B₁ : Set _)) :=
      ((memLp_top_const lam).sub hV).mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.2 hB₁Ω) le_rfl)
    exact hlamV.fun_mul hu_r
  have hu_B₁ : ∀ v : W1p0 volume B₁ 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (W1p.restrictL hB₁Ω (u : W1p volume Ω 2))
        (v : W1p volume B₁ 2) =
        ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ((lam - V x) * W1p.value (u : W1p volume Ω 2) x) *
            W1p.value (v : W1p volume B₁ 2) x :=
    energyFormH1_restrictL_eq_setIntegral hB₁Ω (schrodinger_weak_laplacian_eq hV hu)
  have hK_thick : cthickening (r₁ / 4) (closedBall x₀ (r₁ / 2)) ⊆ (B₁ : Set _) := by
    rw [cthickening_closedBall (by positivity) (by positivity)]
    exact closedBall_subset_ball (by linarith)
  have hhol_B₁ := hinhom (Omega := B₁) (a := fun _ ↦ 1)
    (f := fun x ↦ (lam - V x) * W1p.value (u : W1p volume Ω 2) x)
    (u := W1p.restrictL hB₁Ω (u : W1p volume Ω 2)) (K := closedBall x₀ (r₁ / 2)) (R := r₁ / 4)
    (uniformlyEllipticOn_const_one_one (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    aestronglyMeasurable_const hf_B₁ hu_B₁ (by positivity) hK_thick
  obtain ⟨K, hhol_K⟩ : ∃ K : ℝ≥0, HolderOnWith K α₀
      (preciseRepresentative volume (W1p.value (W1p.restrictL hB₁Ω (u : W1p volume Ω 2))))
      (ball x₀ (r₁ / 2)) := ⟨_, hhol_B₁.mono ball_subset_closedBall⟩
  refine ⟨ball x₀ (r₁ / 2), ball_mem_nhds x₀ (half_pos hr₁), K, fun x hx y hy ↦ ?_⟩
  have hcongr : ∀ z ∈ ball x₀ (r₁ / 2),
      preciseRepresentative volume (W1p.value (u : W1p volume Ω 2)) z =
        preciseRepresentative volume
          (W1p.value (W1p.restrictL hB₁Ω (u : W1p volume Ω 2))) z := fun z hz ↦
    (preciseRepresentative_congr_ae_nhds
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
      (W1p.value_restrictL_ae hB₁Ω (u : W1p volume Ω 2))).symm
  rw [hcongr x hx, hcongr y hy]
  exact hhol_K x hx y hy

/-- **Interior `C²(Ω)` regularity of weak Schrödinger eigenfunctions.**
If `u ∈ H¹₀(Ω)` satisfies `∫_Ω (⟪∇u, ∇v⟫ + V u v) = λ ∫_Ω u v` for all `v ∈ H¹₀(Ω)`, with
`V ∈ L^∞(Ω)` locally `α`-Hölder on `Ω` (`0 < α < 1`), then the precise representative
`g = preciseRepresentative volume (W1p.value u)` is `C²(Ω)`, agrees a.e. with `u` on `Ω`, and
solves `-Δ g x + V x * g x = λ * g x` at every point `x ∈ Ω`. -/
theorem exists_contDiffOn_two_schrodinger_eigenfunction {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α V T)
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 g (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] g ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g x + V x * g x = lam * g x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hf_mem2 : MemLp (fun x ↦ (lam - V x) * W1p.value (u : W1p volume Ω 2) x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ((memLp_top_const lam).sub hV).fun_mul (Lp.memLp _)
  obtain ⟨α₀, hα₀, -, hg_loc_hol⟩ := exists_local_holder_schrodinger_eigenfunction hV hu
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    preciseRepresentative volume (W1p.value (u : W1p volume Ω 2))
  let γ : ℝ≥0 := min α (min α₀ (1 / 2))
  have hγ_pos : 0 < γ := lt_min hα (lt_min hα₀ (by norm_num))
  have hγ_lt1 : γ < 1 := (min_le_left _ _).trans_lt hα1
  let fg : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ (lam - V z) * g z
  have hu_ae_g : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g :=
    TauCeti.W1p.ae_eq_preciseRepresentative (mu := volume) (u := u.1)
  have hfg_ae_f : fg =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (lam - V x) * W1p.value (u : W1p volume Ω 2) x := by
    filter_upwards [hu_ae_g] with z hz
    simp only [fg, hz]
  have hfg_mem2 : MemLp fg 2 (volume.restrict (Ω : Set _)) := hf_mem2.ae_eq hfg_ae_f.symm
  have hu_lap_fg : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          fg x * W1p.value (v : W1p volume Ω 2) x := fun v ↦
    (schrodinger_weak_laplacian_eq hV hu v).trans
      (integral_congr_ae (hfg_ae_f.symm.mono fun z hz ↦ congrArg (· * _) hz))
  have hfg_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K γ fg T := by
    intro x hx
    obtain ⟨T₁, hT₁, K₁, hV₁⟩ := hV_loc x hx
    obtain ⟨T₂, hT₂, K₂, hg₂⟩ := hg_loc_hol x hx
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.1
      (Filter.inter_mem (Ω.isOpen.mem_nhds hx) (Filter.inter_mem hT₁ hT₂))
    let B : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball x ρ
    have hB_T₁ : B ⊆ T₁ := hρ_sub.trans (inter_subset_right.trans inter_subset_left)
    have hB_T₂ : B ⊆ T₂ := hρ_sub.trans (inter_subset_right.trans inter_subset_right)
    have hlamV : HolderOnWith K₁ α (fun y ↦ lam - V y) B :=
      HolderOnWith.of_dist_le fun a ha b hb ↦ by
        have hd := (hV₁.mono hB_T₁).dist_le ha hb
        simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using hd
    have hfg_hol := holderOnWith_mul_of_bounded isBounded_ball hlamV (hg₂.mono hB_T₂)
    have hγ_le : γ ≤ min α α₀ :=
      le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨K, hK⟩ := HolderOnWith.exists_holderOnWith_of_le hfg_hol hγ_le isBounded_ball
    exact ⟨B, ball_mem_nhds x hρ, K, hK⟩
  obtain ⟨hg_cd, hΔg⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq hγ_pos hγ_lt1
    hfg_mem2 hu_lap_fg (le_rfl : Ω ≤ Ω) hfg_loc
  refine ⟨g, hg_cd, hu_ae_g, fun x hx ↦ ?_⟩
  have h1 := hΔg x hx
  dsimp only [fg] at h1
  linarith

end InteriorC2

end EllipticPDE

end
