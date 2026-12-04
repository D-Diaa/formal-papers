/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Geometry.Manifold.TriangularShear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.ODE.Straightening

/-!
# Characteristic Transport PDE and Closed 1-Form Potentials on Product Boxes

This module establishes two analytic building blocks for local differential geometry and vector
field rescaling:

1. `VectorField.boxPotential` and `VectorField.exists_contDiffOn_partial_eq_neg_of_closed`: a
   Poincaré-type radial integration operator on an open convex product box `B_χ ×ˢ B_ζ` in
   `(Fin r → ℝ) × F₀` solving the partial derivative system `∂_{χ_i} φ = -h_i` whenever the
   coefficients `h_i` satisfy the Schwarz closedness condition `∂_{χ_i} h_j = ∂_{χ_j} h_i`.
2. `VectorField.exists_contDiffOn_transport_solution`: local existence of a strictly positive
   smooth solution `f > 0` to the linear homogeneous transport PDE `df(V) = c * f` near a
   nonvanishing point of a smooth vector field `V` on a finite-dimensional real normed space.

## Main declarations

* `VectorField.boxPotential`: radial integral potential for a closed 1-form along `Fin r → ℝ`.
* `VectorField.boxPotential_def`, `VectorField.boxPotential_apply`: definitional and evaluation
  API lemmas for `VectorField.boxPotential`.
* `VectorField.exists_contDiffOn_partial_eq_neg_of_closed`: existence of a `C^∞` potential `φ`
  on `B_χ ×ˢ B_ζ` satisfying `fderiv ℝ φ p (Pi.single i 1, 0) = -h i p`.
* `VectorField.exists_contDiffOn_transport_solution`: local `C^∞` positive solution `f` to
  `fderiv ℝ f z (V z) = c z * f z` around a point where `V z₀ ≠ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace VectorField

/-! ### Closed 1-form potential on an open convex product box -/

section BoxPotential

/-- Radial integral potential on `(Fin r → ℝ) × F₀` anchored at `χ₀ : Fin r → ℝ`:
`boxPotential χ₀ h (χ, ζ) = -∫ τ in 0..1, ∑ i, (χ i - χ₀ i) * h i (χ₀ + τ • (χ - χ₀), ζ)`. -/
def boxPotential {F₀ : Type*} {r : ℕ} (χ₀ : Fin r → ℝ)
    (h : Fin r → ((Fin r → ℝ) × F₀) → ℝ) (p : (Fin r → ℝ) × F₀) : ℝ :=
  -∫ τ in (0 : ℝ)..1, ∑ i : Fin r, (p.1 i - χ₀ i) * h i (χ₀ + τ • (p.1 - χ₀), p.2)

/-- Definitional unfolding of `VectorField.boxPotential`. -/
theorem boxPotential_def {F₀ : Type*} {r : ℕ} (χ₀ : Fin r → ℝ)
    (h : Fin r → ((Fin r → ℝ) × F₀) → ℝ) :
    boxPotential χ₀ h =
      fun p ↦ -∫ τ in (0 : ℝ)..1,
        ∑ i : Fin r, (p.1 i - χ₀ i) * h i (χ₀ + τ • (p.1 - χ₀), p.2) := by
  rfl

/-- Evaluation formula for `VectorField.boxPotential`. -/
@[simp, grind =]
theorem boxPotential_apply {F₀ : Type*} {r : ℕ} (χ₀ : Fin r → ℝ)
    (h : Fin r → ((Fin r → ℝ) × F₀) → ℝ) (p : (Fin r → ℝ) × F₀) :
    boxPotential χ₀ h p =
      -∫ τ in (0 : ℝ)..1, ∑ i : Fin r, (p.1 i - χ₀ i) * h i (χ₀ + τ • (p.1 - χ₀), p.2) := by
  rfl

private lemma convex_segment_mem {r : ℕ} {B_χ : Set (Fin r → ℝ)} (hBχ_conv : Convex ℝ B_χ)
    {χ₀ χ : Fin r → ℝ} (hχ₀ : χ₀ ∈ B_χ) (hχ : χ ∈ B_χ) {τ : ℝ}
    (hτ : τ ∈ [[(0 : ℝ), 1]]) :
    χ₀ + τ • (χ - χ₀) ∈ B_χ := by
  rw [uIcc_of_le zero_le_one] at hτ
  have hcomb : χ₀ + τ • (χ - χ₀) = (1 - τ) • χ₀ + τ • χ := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hcomb]
  exact hBχ_conv hχ₀ hχ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)

private lemma contDiffOn_boxPotential
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {B_χ : Set (Fin r → ℝ)} (hBχ_open : IsOpen B_χ) (hBχ_conv : Convex ℝ B_χ)
    {χ₀ : Fin r → ℝ} (hχ₀ : χ₀ ∈ B_χ) {B_ζ : Set F₀} (hBζ_open : IsOpen B_ζ)
    {h : Fin r → ((Fin r → ℝ) × F₀) → ℝ}
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (B_χ ×ˢ B_ζ)) :
    ContDiffOn ℝ ∞ (boxPotential χ₀ h) (B_χ ×ˢ B_ζ) := by
  let F : ((Fin r → ℝ) × F₀) → ℝ → ℝ :=
    fun p τ ↦ ∑ i : Fin r, (p.1 i - χ₀ i) * h i (χ₀ + τ • (p.1 - χ₀), p.2)
  let g : ((Fin r → ℝ) × F₀) × ℝ → (Fin r → ℝ) × F₀ :=
    fun x ↦ (χ₀ + x.2 • (x.1.1 - χ₀), x.1.2)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (contDiff_const.add (contDiff_snd.smul (contDiff_fst.fst.sub contDiff_const))).prodMk
      contDiff_fst.snd
  have hg_maps : MapsTo g ((B_χ ×ˢ B_ζ) ×ˢ [[(0 : ℝ), 1]]) (B_χ ×ˢ B_ζ) := by
    rintro ⟨⟨χ, ζ⟩, τ⟩ ⟨⟨hχ, hζ⟩, hτ⟩
    exact ⟨convex_segment_mem hBχ_conv hχ₀ hχ hτ, hζ⟩
  have hF_smooth : ContDiffOn ℝ ∞ F.uncurry ((B_χ ×ˢ B_ζ) ×ˢ [[(0 : ℝ), 1]]) := by
    change ContDiffOn ℝ ∞
      (fun x : ((Fin r → ℝ) × F₀) × ℝ ↦ ∑ i : Fin r, (x.1.1 i - χ₀ i) * h i (g x))
      ((B_χ ×ˢ B_ζ) ×ˢ [[(0 : ℝ), 1]])
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hcoord : ContDiff ℝ ∞ (fun x : ((Fin r → ℝ) × F₀) × ℝ ↦ x.1.1 i - χ₀ i) :=
      ((contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) i).comp contDiff_fst.fst).sub contDiff_const
    exact hcoord.contDiffOn.mul ((hh_smooth i).comp hg_smooth.contDiffOn hg_maps)
  have hI_smooth : ContDiffOn ℝ ∞ (fun p ↦ ∫ τ in (0 : ℝ)..1, F p τ) (B_χ ×ˢ B_ζ) :=
    hF_smooth.parametric_intervalIntegral (hBχ_open.prod hBζ_open)
  simpa only [boxPotential_def] using hI_smooth.neg

private lemma fderiv_boxPotential_single
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {B_χ : Set (Fin r → ℝ)} (hBχ_open : IsOpen B_χ) (hBχ_conv : Convex ℝ B_χ)
    {χ₀ : Fin r → ℝ} (hχ₀ : χ₀ ∈ B_χ) {B_ζ : Set F₀} (hBζ_open : IsOpen B_ζ)
    {h : Fin r → ((Fin r → ℝ) × F₀) → ℝ}
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (B_χ ×ˢ B_ζ))
    (hh_closed : ∀ i j, ∀ p ∈ B_χ ×ˢ B_ζ,
      fderiv ℝ (h j) p (Pi.single i 1, 0) = fderiv ℝ (h i) p (Pi.single j 1, 0))
    {χ : Fin r → ℝ} (hχ : χ ∈ B_χ) {ζ : F₀} (hζ : ζ ∈ B_ζ) (i : Fin r) :
    fderiv ℝ (boxPotential χ₀ h) (χ, ζ) (Pi.single i 1, 0) = -h i (χ, ζ) := by
  let γ : ℝ × ℝ → (Fin r → ℝ) × F₀ :=
    fun q ↦ (χ₀ + q.2 • (χ + q.1 • Pi.single i 1 - χ₀), ζ)
  let U : Set (ℝ × ℝ) := γ ⁻¹' (B_χ ×ˢ B_ζ)
  have hγ_smooth : ContDiff ℝ ∞ γ := by
    have hfst : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ χ₀ + q.2 • (χ + q.1 • Pi.single i 1 - χ₀)) :=
      contDiff_const.add (contDiff_snd.smul
        ((contDiff_const.add (contDiff_fst.smul contDiff_const)).sub contDiff_const))
    exact hfst.prodMk contDiff_const
  have hU_open : IsOpen U := (hBχ_open.prod hBζ_open).preimage hγ_smooth.continuous
  have hsub : {(0 : ℝ)} ×ˢ [[(0 : ℝ), 1]] ⊆ U := by
    rintro ⟨s, τ⟩ ⟨hs, hτ⟩
    rw [mem_singleton_iff] at hs
    subst hs
    refine ⟨?_, hζ⟩
    simpa [γ] using convex_segment_mem hBχ_conv hχ₀ hχ hτ
  let G : ℝ × ℝ → ℝ :=
    fun q ↦ -∑ k : Fin r, (χ k + q.1 * (Pi.single i (1 : ℝ) : Fin r → ℝ) k - χ₀ k) * h k (γ q)
  have hG_smooth : ContDiffOn ℝ 1 G U := by
    refine ((ContDiffOn.sum fun k _ ↦ ?_).neg).of_le (n := ∞) (by norm_num)
    have hcoeff : ContDiff ℝ ∞
        (fun q : ℝ × ℝ ↦ χ k + q.1 * (Pi.single i (1 : ℝ) : Fin r → ℝ) k - χ₀ k) :=
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).sub contDiff_const
    exact hcoeff.contDiffOn.mul ((hh_smooth k).comp hγ_smooth.contDiffOn fun _ hq ↦ hq)
  obtain ⟨hInt, hDeriv_int⟩ :=
    TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU_open hG_smooth hsub
  have hbox_eq : ∀ s : ℝ,
      boxPotential χ₀ h (χ + s • Pi.single i 1, ζ) = ∫ τ in (0 : ℝ)..1, G (s, τ) := by
    intro s
    rw [boxPotential_apply, ← intervalIntegral.integral_neg]
    rfl
  have hDeriv_box : HasDerivAt (fun s : ℝ ↦ boxPotential χ₀ h (χ + s • Pi.single i 1, ζ))
      (fderiv ℝ (boxPotential χ₀ h) (χ, ζ) (Pi.single i 1, 0)) 0 := by
    have hpot_diff : DifferentiableAt ℝ (boxPotential χ₀ h) (χ, ζ) :=
      ((contDiffOn_boxPotential hBχ_open hBχ_conv hχ₀ hBζ_open hh_smooth).differentiableOn
        (by simp)).differentiableAt ((hBχ_open.prod hBζ_open).mem_nhds ⟨hχ, hζ⟩)
    have hline : HasDerivAt (fun s : ℝ ↦ (χ + s • (Pi.single i (1 : ℝ) : Fin r → ℝ), ζ))
        (Pi.single i 1, 0) 0 := by
      have hfst : HasDerivAt (fun s : ℝ ↦ χ + s • (Pi.single i (1 : ℝ) : Fin r → ℝ))
          (Pi.single i 1) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const
            (Pi.single i (1 : ℝ) : Fin r → ℝ)).const_add χ
      exact hfst.prodMk (hasDerivAt_const (0 : ℝ) ζ)
    have hpt : (χ + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin r → ℝ), ζ) = (χ, ζ) := by simp
    rw [← hpt] at hpot_diff
    simpa only [Function.comp_def, hpt] using hpot_diff.hasFDerivAt.comp_hasDerivAt 0 hline
  have hDeriv_int' : HasDerivAt (fun s : ℝ ↦ boxPotential χ₀ h (χ + s • Pi.single i 1, ζ))
      (∫ τ in (0 : ℝ)..1, fderiv ℝ G (0, τ) (1, 0)) 0 := by
    simpa only [hbox_eq] using hDeriv_int
  have hG_partial : ∀ τ ∈ [[(0 : ℝ), 1]],
      fderiv ℝ G (0, τ) (1, 0) =
        -(h i (γ (0, τ)) + τ * fderiv ℝ (h i) (γ (0, τ)) (χ - χ₀, 0)) := by
    intro τ hτ
    have hqU : (0, τ) ∈ U := hsub ⟨mem_singleton 0, hτ⟩
    have hG_diff : DifferentiableAt ℝ G (0, τ) :=
      (hG_smooth.differentiableOn one_ne_zero (0, τ) hqU).differentiableAt (hU_open.mem_nhds hqU)
    have hline : HasDerivAt (fun s : ℝ ↦ (s, τ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) τ)
    have hD1 : HasDerivAt (fun s : ℝ ↦ G (s, τ)) (fderiv ℝ G (0, τ) (1, 0)) 0 := by
      simpa only [Function.comp_def] using hG_diff.hasFDerivAt.comp_hasDerivAt 0 hline
    have hγ_s : HasDerivAt (fun s : ℝ ↦ γ (s, τ)) (τ • Pi.single i 1, (0 : F₀)) 0 := by
      have h1 : HasDerivAt
          (fun s : ℝ ↦ χ + s • (Pi.single i (1 : ℝ) : Fin r → ℝ) - χ₀)
          (Pi.single i 1) 0 := by
        simpa using
          (((hasDerivAt_id (0 : ℝ)).smul_const
            (Pi.single i (1 : ℝ) : Fin r → ℝ)).const_add χ).sub_const χ₀
      simpa [γ] using ((h1.const_smul τ).const_add χ₀).prodMk (hasDerivAt_const (0 : ℝ) ζ)
    have h_term : ∀ k : Fin r,
        HasDerivAt (fun s : ℝ ↦ (χ k + s * (Pi.single i (1 : ℝ) : Fin r → ℝ) k - χ₀ k) *
            h k (γ (s, τ)))
          ((Pi.single i (1 : ℝ) : Fin r → ℝ) k * h k (γ (0, τ)) +
            (χ k - χ₀ k) * (τ * fderiv ℝ (h k) (γ (0, τ)) (Pi.single i 1, 0))) 0 := by
      intro k
      have hc : HasDerivAt (fun s : ℝ ↦ χ k + s * (Pi.single i (1 : ℝ) : Fin r → ℝ) k - χ₀ k)
          ((Pi.single i (1 : ℝ) : Fin r → ℝ) k) 0 := by
        simpa using
          (((hasDerivAt_id (0 : ℝ)).mul_const
            ((Pi.single i (1 : ℝ) : Fin r → ℝ) k)).const_add (χ k)).sub_const (χ₀ k)
      have hh_diff : DifferentiableAt ℝ (h k) (γ (0, τ)) :=
        ((hh_smooth k).differentiableOn (by simp) _ hqU).differentiableAt
          ((hBχ_open.prod hBζ_open).mem_nhds hqU)
      have hh_s : HasDerivAt (fun s : ℝ ↦ h k (γ (s, τ)))
          (τ * fderiv ℝ (h k) (γ (0, τ)) (Pi.single i 1, 0)) 0 := by
        have hcomp := hh_diff.hasFDerivAt.comp_hasDerivAt 0 hγ_s
        have hsmul : (τ • Pi.single i 1, (0 : F₀)) = τ • (Pi.single i 1, (0 : F₀)) :=
          Prod.ext rfl (smul_zero τ).symm
        rwa [hsmul, map_smul, smul_eq_mul] at hcomp
      simpa [Pi.mul_def, zero_mul, add_zero] using hc.mul hh_s
    have hD2 : HasDerivAt (fun s : ℝ ↦ G (s, τ))
        (-(∑ k : Fin r, ((Pi.single i (1 : ℝ) : Fin r → ℝ) k * h k (γ (0, τ)) +
          (χ k - χ₀ k) * (τ * fderiv ℝ (h k) (γ (0, τ)) (Pi.single i 1, 0))))) 0 := by
      have hsum : HasDerivAt
          (∑ k ∈ (Finset.univ : Finset (Fin r)),
            fun s : ℝ ↦ (χ k + s * (Pi.single i (1 : ℝ) : Fin r → ℝ) k - χ₀ k) * h k (γ (s, τ)))
          (∑ k : Fin r, ((Pi.single i (1 : ℝ) : Fin r → ℝ) k * h k (γ (0, τ)) +
            (χ k - χ₀ k) * (τ * fderiv ℝ (h k) (γ (0, τ)) (Pi.single i 1, 0)))) 0 :=
        HasDerivAt.sum fun k _ ↦ h_term k
      exact hsum.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [G])
    have heq := hD1.unique hD2
    have hsum1 : ∑ k : Fin r, (Pi.single i (1 : ℝ) : Fin r → ℝ) k * h k (γ (0, τ)) =
        h i (γ (0, τ)) := by
      simp [Pi.single_apply]
    have hsum2 : ∑ k : Fin r, (χ k - χ₀ k) * fderiv ℝ (h k) (γ (0, τ)) (Pi.single i 1, 0) =
        fderiv ℝ (h i) (γ (0, τ)) (χ - χ₀, 0) := by
      have hvec : (χ - χ₀, (0 : F₀)) =
          ∑ k : Fin r, (χ k - χ₀ k) • (Pi.single k 1, (0 : F₀)) := by
        ext j
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      conv_rhs => rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, hh_closed k i (γ (0, τ)) hqU]
    rw [heq]
    simp only [Finset.sum_add_distrib, hsum1]
    have hfactor :
        ∑ k : Fin r, (χ k - χ₀ k) * (τ * fderiv ℝ (h k) (γ (0, τ)) (Pi.single i 1, 0)) =
          τ * ∑ k : Fin r, (χ k - χ₀ k) * fderiv ℝ (h k) (γ (0, τ)) (Pi.single i 1, 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfactor, hsum2]
  have hF_deriv : ∀ τ ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun t : ℝ ↦ t * h i (γ (0, t)))
        (h i (γ (0, τ)) + τ * fderiv ℝ (h i) (γ (0, τ)) (χ - χ₀, 0)) τ := by
    intro τ hτ
    have hqU : (0, τ) ∈ U := hsub ⟨mem_singleton 0, hτ⟩
    have hh_diff : DifferentiableAt ℝ (h i) (γ (0, τ)) :=
      ((hh_smooth i).differentiableOn (by simp) _ hqU).differentiableAt
        ((hBχ_open.prod hBζ_open).mem_nhds hqU)
    have hγ_t : HasDerivAt (fun t : ℝ ↦ γ (0, t)) (χ - χ₀, (0 : F₀)) τ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ χ₀ + t • (χ - χ₀)) (χ - χ₀) τ := by
        simpa using ((hasDerivAt_id τ).smul_const (χ - χ₀)).const_add χ₀
      simpa [γ] using h1.prodMk (hasDerivAt_const τ ζ)
    have hh_t : HasDerivAt (fun t : ℝ ↦ h i (γ (0, t)))
        (fderiv ℝ (h i) (γ (0, τ)) (χ - χ₀, 0)) τ :=
      hh_diff.hasFDerivAt.comp_hasDerivAt τ hγ_t
    simpa [Pi.mul_def, one_mul] using (hasDerivAt_id τ).mul hh_t
  have hInt_neg : IntervalIntegrable
      (fun τ ↦ h i (γ (0, τ)) + τ * fderiv ℝ (h i) (γ (0, τ)) (χ - χ₀, 0)) volume 0 1 :=
    hInt.neg.congr fun τ hτ ↦ by
      rw [Pi.neg_apply, hG_partial τ (uIoc_subset_uIcc hτ), neg_neg]
  have hI_eval : ∫ τ in (0 : ℝ)..1, fderiv ℝ G (0, τ) (1, 0) = -h i (χ, ζ) := by
    rw [intervalIntegral.integral_congr hG_partial, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hInt_neg]
    have hγ1 : γ (0, 1) = (χ, ζ) := by
      ext <;> simp [γ]
    simp [hγ1]
  rw [hDeriv_box.unique hDeriv_int', hI_eval]

/-- **Poincaré potential for closed 1-forms along coordinate directions on a product box.**
Given `C^∞` functions `h : Fin r → ((Fin r → ℝ) × F₀) → ℝ` on an open product `B_χ ×ˢ B_ζ`
with `B_χ` convex and `χ₀ ∈ B_χ`, satisfying the Schwarz closedness condition
`∂_{χ_i} h_j = ∂_{χ_j} h_i`, there exists a `C^∞` function `φ : ((Fin r → ℝ) × F₀) → ℝ` on
`B_χ ×ˢ B_ζ` satisfying `fderiv ℝ φ p (Pi.single i 1, 0) = -h i p` for all `p ∈ B_χ ×ˢ B_ζ`
and `i : Fin r`. -/
theorem exists_contDiffOn_partial_eq_neg_of_closed
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {B_χ : Set (Fin r → ℝ)} (hBχ_open : IsOpen B_χ) (hBχ_conv : Convex ℝ B_χ)
    {χ₀ : Fin r → ℝ} (hχ₀ : χ₀ ∈ B_χ) {B_ζ : Set F₀} (hBζ_open : IsOpen B_ζ)
    {h : Fin r → ((Fin r → ℝ) × F₀) → ℝ}
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (B_χ ×ˢ B_ζ))
    (hh_closed : ∀ i j, ∀ p ∈ B_χ ×ˢ B_ζ,
      fderiv ℝ (h j) p (Pi.single i 1, 0) = fderiv ℝ (h i) p (Pi.single j 1, 0)) :
    ∃ φ : ((Fin r → ℝ) × F₀) → ℝ, ContDiffOn ℝ ∞ φ (B_χ ×ˢ B_ζ) ∧
      ∀ p ∈ B_χ ×ˢ B_ζ, ∀ i : Fin r, fderiv ℝ φ p (Pi.single i 1, 0) = -h i p :=
  ⟨boxPotential χ₀ h, contDiffOn_boxPotential hBχ_open hBχ_conv hχ₀ hBζ_open hh_smooth,
    fun _ hp i ↦ fderiv_boxPotential_single hBχ_open hBχ_conv hχ₀ hBζ_open hh_smooth hh_closed
      hp.1 hp.2 i⟩

end BoxPotential

/-! ### Smooth linear homogeneous transport PDE solver -/

section TransportPDE

/-- **Local smooth positive solution to the linear homogeneous transport PDE.** Given a `C^∞`
vector field `V` and `C^∞` scalar function `c` on an open neighborhood `U` of `z₀` in a
finite-dimensional real normed space `E` with `V z₀ ≠ 0`, there exist an open neighborhood
`W ⊆ U` of `z₀` and a `C^∞` function `f : E → ℝ` on `W` such that `0 < f z` and
`fderiv ℝ f z (V z) = c z * f z` for all `z ∈ W`. -/
theorem exists_contDiffOn_transport_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {z₀ : E} (hz₀ : z₀ ∈ U)
    {V : E → E} (hV_smooth : ContDiffOn ℝ ∞ V U) (hV_ne : V z₀ ≠ 0)
    {c : E → ℝ} (hc_smooth : ContDiffOn ℝ ∞ c U) :
    ∃ (W : Set E) (f : E → ℝ),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ f W ∧ (∀ z ∈ W, 0 < f z) ∧
        ∀ z ∈ W, fderiv ℝ f z (V z) = c z * f z := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨θ, hz₀θ, hθ_smooth, hθ_symm, hθ_deriv⟩ :=
    TauCeti.exists_openPartialHomeomorph_fderiv_eq_const (n := (⊤ : ℕ∞)) (by norm_num) hV_smooth
      (hU.mem_nhds hz₀) hV_ne
  let θ₁ : OpenPartialHomeomorph E E := θ.restrOpen U hU
  have hz₀θ₁ : z₀ ∈ θ₁.source := ⟨hz₀θ, hz₀⟩
  have hv_indep : LinearIndependent ℝ (fun _ : Fin 1 ↦ V z₀) :=
    linearIndependent_unique_iff.mpr hV_ne
  obtain ⟨K, L₀, hL₀⟩ :=
    exists_continuousLinearEquiv_prod_submodule (fun _ : Fin 1 ↦ V z₀) hv_indep
  let L : E ≃L[ℝ] ℝ × K :=
    L₀.trans ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.refl ℝ K))
  have hL_V : L (V z₀) = (1, 0) := by
    have hL₀0 : L₀ (V z₀) = ((Pi.single 0 (1 : ℝ) : Fin 1 → ℝ), (0 : K)) := hL₀ 0
    simp only [L, ContinuousLinearEquiv.trans_apply, hL₀0, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.coe_funUnique, ContinuousLinearEquiv.refl_apply]
    exact Prod.ext (by simp [Function.eval]) rfl
  let φ : OpenPartialHomeomorph E (ℝ × K) := θ₁.transHomeomorph L.toHomeomorph
  have hz₀φ : z₀ ∈ φ.source := hz₀θ₁
  let t₁ : ℝ := (φ z₀).1
  let ζ₁ : K := (φ z₀).2
  obtain ⟨ε, hε, hball_sub⟩ :=
    Metric.isOpen_iff.1 φ.open_target (t₁, ζ₁) (φ.map_source hz₀φ)
  let I_t : Set ℝ := Metric.ball t₁ ε
  let B_ζ : Set K := Metric.ball ζ₁ ε
  have hIt_open : IsOpen I_t := Metric.isOpen_ball
  have hIt_conv : Convex ℝ I_t := convex_ball t₁ ε
  have ht₁ : t₁ ∈ I_t := Metric.mem_ball_self hε
  have hBζ_open : IsOpen B_ζ := Metric.isOpen_ball
  have hbox_sub : I_t ×ˢ B_ζ ⊆ φ.target := by
    have hball_eq : Metric.ball (t₁, ζ₁) ε = I_t ×ˢ B_ζ :=
      (ball_prod_same t₁ ζ₁ ε).symm
    rwa [← hball_eq]
  let ψ : OpenPartialHomeomorph E (ℝ × K) :=
    (φ.symm.restrOpen (I_t ×ˢ B_ζ) (hIt_open.prod hBζ_open)).symm
  have hψ_tgt : ψ.target = I_t ×ˢ B_ζ := by
    ext q
    simp [ψ, hbox_sub]
  have hz₀ψ : z₀ ∈ ψ.source := ⟨hz₀φ, ht₁, Metric.mem_ball_self hε⟩
  have hψ_sub : ψ.source ⊆ U := fun z hz ↦ hz.1.2
  have hψ_smooth : ContDiffOn ℝ ∞ ψ ψ.source := by
    intro z hz
    have hev : (ψ : E → ℝ × K) =ᶠ[𝓝 z] L ∘ θ :=
      Filter.eventuallyEq_of_mem (θ₁.open_source.mem_nhds hz.1) fun _ _ ↦ rfl
    exact ((L.contDiff.contDiffAt.comp z (hθ_smooth z hz.1.1)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  have hψ_symm : ContDiffOn ℝ ∞ ψ.symm (I_t ×ˢ B_ζ) := by
    intro q hq
    have hq₁ : q ∈ φ.target := hbox_sub hq
    have hev : (ψ.symm : ℝ × K → E) =ᶠ[𝓝 q] θ.symm ∘ L.symm :=
      Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds hq₁) fun _ _ ↦ rfl
    exact (((hθ_symm (L.symm q) hq₁.1).comp q
      L.symm.contDiff.contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt
  have hψ_deriv : ∀ z ∈ ψ.source, fderiv ℝ ψ z (V z) = (1, 0) := by
    intro z hz
    have hev : (ψ : E → ℝ × K) =ᶠ[𝓝 z] L ∘ θ :=
      Filter.eventuallyEq_of_mem (θ₁.open_source.mem_nhds hz.1) fun _ _ ↦ rfl
    have hdθ : DifferentiableAt ℝ θ z := (hθ_smooth z hz.1.1).differentiableAt (by simp)
    rw [hev.fderiv_eq, (L.hasFDerivAt.comp z hdθ.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hθ_deriv z hz.1.1]
    exact hL_V
  let a : ℝ × K → (Fin 1 → ℝ) := fun q _ ↦ c (ψ.symm q)
  have ha_smooth : ContDiffOn ℝ ∞ a (I_t ×ˢ B_ζ) := by
    have hc_tilde : ContDiffOn ℝ ∞ (fun q ↦ c (ψ.symm q)) (I_t ×ˢ B_ζ) :=
      hc_smooth.comp hψ_symm fun q hq ↦ hψ_sub (ψ.map_target (hψ_tgt ▸ hq))
    exact contDiffOn_pi.2 fun _ ↦ hc_tilde
  obtain ⟨hσ_smooth, hσ_deriv⟩ :=
    contDiffOn_and_fderiv_triangularShearIntegral hIt_open hIt_conv ht₁ hBζ_open ha_smooth
  let σ := triangularShearIntegral t₁ a
  let g : E → ℝ := fun z ↦ σ (ψ z) 0
  let f : E → ℝ := fun z ↦ Real.exp (g z)
  have hg_smooth : ContDiffOn ℝ ∞ g ψ.source := by
    have hmaps : MapsTo ψ ψ.source (I_t ×ˢ B_ζ) := fun z hz ↦ hψ_tgt ▸ ψ.map_source hz
    exact ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiffOn.comp hσ_smooth
      (mapsTo_univ _ _)).comp hψ_smooth hmaps
  have hf_smooth : ContDiffOn ℝ ∞ f ψ.source := hg_smooth.exp
  refine ⟨ψ.source, f, ψ.open_source, hz₀ψ, hψ_sub, hf_smooth, fun z _ ↦ Real.exp_pos (g z),
    fun z hz ↦ ?_⟩
  have hψz : ψ z ∈ I_t ×ˢ B_ζ := hψ_tgt ▸ ψ.map_source hz
  have hσ_at : DifferentiableAt ℝ σ (ψ z) :=
    (hσ_smooth.differentiableOn (by simp) _ hψz).differentiableAt
      ((hIt_open.prod hBζ_open).mem_nhds hψz)
  have hψ_at : DifferentiableAt ℝ ψ z :=
    (hψ_smooth.differentiableOn (by simp) z hz).differentiableAt (ψ.open_source.mem_nhds hz)
  let Dg : E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (fderiv ℝ σ (ψ z))).comp (fderiv ℝ ψ z)
  have hproj : HasFDerivAt (fun q : ℝ × K ↦ σ q 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp (fderiv ℝ σ (ψ z)))
      (ψ z) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp (ψ z)
      hσ_at.hasFDerivAt
  have hg_at : HasFDerivAt g Dg z := hproj.comp z hψ_at.hasFDerivAt
  have hf_at : HasFDerivAt f (Real.exp (g z) • Dg) z := hg_at.exp
  rw [hf_at.fderiv, smul_apply, smul_eq_mul]
  simp only [Dg, ContinuousLinearMap.comp_apply, hψ_deriv z hz, ContinuousLinearMap.proj_apply]
  have hσ_eval := congrFun (hσ_deriv (ψ z) hψz) 0
  rw [hσ_eval]
  dsimp only [a, f]
  rw [ψ.left_inv hz, mul_comm]

end TransportPDE

end VectorField

end
