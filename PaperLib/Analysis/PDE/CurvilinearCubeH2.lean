module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
import PaperLib.Analysis.PDE.CurvilinearCubeExhaustion
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Uniform Grisvard--Reilly $H^2$ A Priori Estimate on Curvilinear Cubes

This module proves the Grisvard--Reilly divergence identity and uniform $H^2$ a priori estimate
for smooth boundary-vanishing functions on the smooth exhaustion domains $\Omega_m \nearrow
F((0, 1)^d)$ constructed in `PaperLib.Analysis.PDE.CurvilinearCubeExhaustion`.

## Main results

* `PaperLib.exists_curvilinearCube_smooth_exhaustion_with_h2_bound`: smooth exhaustion of a
  curvilinear cube equipped with a uniform Grisvard--Reilly $H^2$ a priori estimate for smooth
  boundary-vanishing functions.
-/

public section

noncomputable section

namespace PaperLib

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace

section GrisvardReilly

variable {d : ℕ}

private lemma laplacian_eq_sum_sndFDeriv {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ (fderiv ℝ v) x) :
    Laplacian.laplacian v x = ∑ i : ι, fderiv ℝ (fderiv ℝ v) x (b i) (b i) := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  exact congrArg (fun L ↦ L (b i)) h

private lemma inner_fderiv_gradient_eq_fderiv_fderiv
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (x u w : EuclideanSpace ℝ (Fin d)) :
    ⟪fderiv ℝ (gradient v) x u, w⟫_ℝ = fderiv ℝ (fderiv ℝ v) x u w := by
  let dualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  have hcomp : fderiv ℝ (gradient v) x = dualInv.comp (fderiv ℝ (fderiv ℝ v) x) :=
    (dualInv.hasFDerivAt.comp x
      ((hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ (fderiv ℝ v) x u), w⟫_ℝ = _
  exact InnerProductSpace.toDual_symm_apply

/-- Tangential gradient vanishing and tangential second-derivative formula along the boundary of a
smooth bounded domain: if `v ∈ C^∞(ℝ^d)` vanishes on `frontier Ω` and `ρ ∈ C^∞(ℝ^d)` is a global
defining function (`x ∈ Ω ↔ 0 < ρ x`, `ρ = 0` and `‖∇ρ‖ = 1` on `frontier Ω`), then at every
`x₀ ∈ frontier Ω` with inward normal `ν = ∇ρ(x₀)`:
1. `∇v(x₀) = ⟪∇v(x₀), ν⟫ • ν`;
2. for every `w ⊥ ν`, `D²v(x₀)(w, w) = ⟪∇v(x₀), ν⟫ * D²ρ(x₀)(w, w)`. -/
private lemma boundary_gradient_and_tangential_hessian
    (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {ρ v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_iff : ∀ x, x ∈ Ω ↔ 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_zero : ∀ x ∈ frontier Ω, v x = 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    gradient v x₀ = ⟪gradient v x₀, gradient ρ x₀⟫_ℝ • gradient ρ x₀ ∧
    ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, gradient ρ x₀⟫_ℝ = 0 →
      fderiv ℝ (fderiv ℝ v) x₀ w w =
        ⟪gradient v x₀, gradient ρ x₀⟫_ℝ * fderiv ℝ (fderiv ℝ ρ) x₀ w w := by
  set ν : EuclideanSpace ℝ (Fin d) := gradient ρ x₀
  have hν_norm : ‖ν‖ = 1 := hρ_norm x₀ hx₀
  have hν_ne : ν ≠ 0 := by intro h; rw [h, norm_zero] at hν_norm; norm_num at hν_norm
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -ρ x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hρ_cd.neg
  have hφ_grad : gradient φ x₀ = -ν := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun x ↦ -ρ x) x₀) =
      -((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ρ x₀))
    have : fderiv ℝ (fun x ↦ -ρ x) x₀ = -fderiv ℝ ρ x₀ :=
      (hρ_cd.differentiable (by simp) x₀).hasFDerivAt.neg.fderiv
    rw [this, map_neg]
  have hφ_chart : Set.univ ∩ Ω = Set.univ ∩ {x | φ x < 0} := by
    ext x
    simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, φ, neg_lt_zero]
    exact hρ_iff x
  obtain ⟨e, g, a, b, he0, he_lin, ha, hb, hg_cd, -, hg0, hdg0, -, hgb, -, hmem_fr, -⟩ :=
    exists_smoothGraphChart_of_definingFunction hd hΩ.isOpen isOpen_univ (mem_univ x₀)
      hφ_cd (by simp [φ, hρ_zero x₀ hx₀]) (by rw [hφ_grad]; exact neg_ne_zero.mpr hν_ne) hφ_chart
  have he_ν : e.linear ν = WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
    have h1 : -(‖gradient φ x₀‖⁻¹ • gradient φ x₀) = ν := by
      rw [hφ_grad, norm_neg, hν_norm, inv_one, one_smul, neg_neg]
    rwa [h1] at he_lin
  -- For every tangent vector `w ⊥ ν`, construct a smooth curve `γ(t) ∈ frontier Ω` with
  -- `γ(0) = x₀`, `γ'(0) = w`, and deduce `fderiv v x₀ w = 0` and the second-derivative identity.
  have hcurve : ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, ν⟫_ℝ = 0 →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ (⊤ : ℕ∞) γ ∧ γ 0 = x₀ ∧ deriv γ 0 = w ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω := by
    intro w hw
    let w' : EuclideanSpace ℝ (Fin (d - 1)) := (WithLp.ofLp (e.linear w)).2
    have hw1 : (WithLp.ofLp (e.linear w)).1 = 0 := by
      have hinner : ⟪e.linearIsometryEquiv w, e.linearIsometryEquiv ν⟫_ℝ = ⟪w, ν⟫_ℝ :=
        e.linearIsometryEquiv.inner_map_map w ν
      change ⟪e.linear w, e.linear ν⟫_ℝ = ⟪w, ν⟫_ℝ at hinner
      rw [hw, he_ν] at hinner
      simpa [WithLp.prod_inner_apply] using hinner
    have he_w : e.linear w = WithLp.toLp 2 ((0 : ℝ), w') := by
      apply WithLp.ofLp_injective 2
      ext
      · exact hw1
      · rfl
    let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ e.symm (WithLp.toLp 2 (g (t • w'), t • w'))
    let toLpProd :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).symm
    have hpair_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ WithLp.toLp 2 (g (t • w'), t • w')) := by
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t • w') := contDiff_id.smul contDiff_const
      have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (g (t • w'), t • w')) :=
        (hg_cd.comp hlin).prodMk hlin
      exact toLpProd.contDiff.comp hprod
    have he_aff : (e.symm : _ → _) =
        fun z ↦ e.symm.linearIsometryEquiv.toContinuousLinearMap z + e.symm 0 := funext fun z ↦ by
      have h := e.symm.map_vadd (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
      have he_cd : ContDiff ℝ (⊤ : ℕ∞) e.symm := by
        rw [he_aff]
        exact e.symm.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const
      exact he_cd.comp hpair_cd
    have hγ0 : γ 0 = x₀ := by
      simp only [γ, zero_smul, hg0]
      change e.symm 0 = x₀
      rw [← he0, e.symm_apply_apply]
    have hγ'_0 : HasDerivAt γ w 0 := by
      have htw : HasDerivAt (fun t : ℝ ↦ t • w') w' 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w'
      have hgtw : HasDerivAt (fun t : ℝ ↦ g (t • w')) 0 0 := by
        have hgd0 : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ) ((0 : ℝ) • w') := by
          rw [zero_smul, ← hdg0]
          exact (hg_cd.differentiable (by simp) 0).hasFDerivAt
        exact (hgd0.comp_hasDerivAt (0 : ℝ) htw).congr_deriv (by simp)
      have hprod : HasDerivAt (fun t : ℝ ↦ (g (t • w'), t • w')) ((0 : ℝ), w') 0 :=
        hgtw.prodMk htw
      have hlp : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (g (t • w'), t • w'))
          (WithLp.toLp 2 ((0 : ℝ), w')) 0 :=
        toLpProd.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hprod
      have he_d : HasFDerivAt e.symm e.symm.linearIsometryEquiv.toContinuousLinearMap
          (WithLp.toLp 2 (g ((0 : ℝ) • w'), (0 : ℝ) • w')) := by
        rw [he_aff]
        exact e.symm.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (e.symm 0)
      have hcomp := he_d.comp_hasDerivAt 0 hlp
      have hval : e.symm.linearIsometryEquiv.toContinuousLinearMap
          (WithLp.toLp 2 ((0 : ℝ), w')) = w := by
        change e.symm.linear (WithLp.toLp 2 ((0 : ℝ), w')) = w
        rw [← he_w]
        exact e.linear.symm_apply_apply w
      rw [hval] at hcomp
      exact hcomp
    have hγ_fr : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω := by
      have hcont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (g (t • w'), t • w')) :=
        hpair_cd.continuous
      have h0_mem : WithLp.toLp 2 (g ((0 : ℝ) • w'), (0 : ℝ) • w') ∈ normalCylinder a b := by
        simp only [zero_smul, hg0]
        exact zero_mem_normalCylinder ha hb
      have hopen_cyl : IsOpen (normalCylinder (E := EuclideanSpace ℝ (Fin (d - 1))) a b) :=
        isOpen_normalCylinder a b
      filter_upwards [(hopen_cyl.preimage hcont).mem_nhds h0_mem] with t ht
      exact (hmem_fr _ ht).mpr rfl
    exact ⟨γ, hγ_cd, hγ0, hγ'_0.deriv, hγ_fr⟩
  -- Step 1: `⟪∇ v x₀, w⟫ = 0` for every `w ⊥ ν`, hence `∇ v x₀ = ⟪∇ v x₀, ν⟫ • ν`.
  have hgrad_tan : ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, ν⟫_ℝ = 0 →
      ⟪gradient v x₀, w⟫_ℝ = 0 := by
    intro w hw
    obtain ⟨γ, hγ_cd, hγ0, hγ'0, hγ_fr⟩ := hcurve w hw
    have hvγ : v ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hγ_fr] with t ht
      exact hv_zero (γ t) ht
    have hderiv0 : deriv (v ∘ γ) 0 = 0 := by
      rw [hvγ.deriv_eq, deriv_const]
    have hchain : HasDerivAt (v ∘ γ) (fderiv ℝ v x₀ w) 0 := by
      have hγ' : HasDerivAt γ (deriv γ 0) 0 := (hγ_cd.differentiable (by simp) 0).hasDerivAt
      have hv' : HasFDerivAt v (fderiv ℝ v (γ 0)) (γ 0) :=
        (hv_cd.differentiable (by simp) (γ 0)).hasFDerivAt
      have h1 := hv'.comp_hasDerivAt 0 hγ'
      rw [hγ0, hγ'0] at h1
      exact h1
    have h0 : fderiv ℝ v x₀ w = 0 := hchain.deriv.symm.trans hderiv0
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    exact h0
  have hgrad_eq : gradient v x₀ = ⟪gradient v x₀, ν⟫_ℝ • ν := by
    set u : EuclideanSpace ℝ (Fin d) := gradient v x₀ - ⟪gradient v x₀, ν⟫_ℝ • ν
    have hu_orth : ⟪u, ν⟫_ℝ = 0 := by
      simp only [u, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm,
        one_pow, mul_one, sub_self]
    have hu_self : ⟪u, u⟫_ℝ = 0 := by
      calc ⟪u, u⟫_ℝ = ⟪gradient v x₀, u⟫_ℝ - ⟪gradient v x₀, ν⟫_ℝ * ⟪ν, u⟫_ℝ := by
            simp only [u, inner_sub_left, real_inner_smul_left]
        _ = 0 - ⟪gradient v x₀, ν⟫_ℝ * 0 := by
            rw [hgrad_tan u hu_orth, ← real_inner_comm ν u, hu_orth]
        _ = 0 := by ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hu_self)
  -- Step 2: Differentiate `(f ∘ γ)'(t) = fderiv f (γ t) (deriv γ t)`
  -- at `t = 0` for `f = v` and `ρ`.
  have hsecond : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → (∀ x ∈ frontier Ω, f x = 0) →
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin d)),
        ContDiff ℝ (⊤ : ℕ∞) γ → γ 0 = x₀ →
        (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) →
        fderiv ℝ (fderiv ℝ f) x₀ (deriv γ 0) (deriv γ 0) +
          fderiv ℝ f x₀ (deriv (deriv γ) 0) = 0 := by
    intro f hf_cd hf_zero γ hγ_cd hγ0 hγ_fr
    have hcomp_zero : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hγ_fr] with t ht
      exact hf_zero (γ t) ht
    have hderiv_eq : deriv (f ∘ γ) = fun t ↦ fderiv ℝ f (γ t) (deriv γ t) := by
      ext t
      exact (((hf_cd.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t
        (hγ_cd.differentiable (by simp) t).hasDerivAt).deriv
    have hderiv_ev0 : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hcomp_zero.eventually_nhds] with t ht
      exact (Filter.EventuallyEq.deriv_eq ht).trans (deriv_const t (0 : ℝ))
    have hderiv2_0 : deriv (deriv (f ∘ γ)) 0 = 0 := by
      rw [hderiv_ev0.deriv_eq, deriv_const]
    have h1 : HasDerivAt (fun t ↦ fderiv ℝ f (γ t))
        (fderiv ℝ (fderiv ℝ f) x₀ (deriv γ 0)) 0 := by
      have hd_f : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ 0)) (γ 0) :=
        ((hf_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) (γ 0)).hasFDerivAt
      have hcomp := hd_f.comp_hasDerivAt 0 (hγ_cd.differentiable (by simp) 0).hasDerivAt
      rwa [hγ0] at hcomp
    have h2 : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := by
      have hdg_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := by
        have hEq : deriv γ = fun t ↦ fderiv ℝ γ t 1 := funext fun t ↦
          ((hγ_cd.differentiable (by simp) t).hasFDerivAt.hasDerivAt.deriv).symm
        rw [hEq]
        exact (hγ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
      exact (hdg_cd.differentiable (by simp) 0).hasDerivAt
    have hprod := h1.clm_apply h2
    rw [hγ0] at hprod
    have hval := hprod.deriv
    rw [← hderiv_eq, hderiv2_0] at hval
    linarith
  refine ⟨hgrad_eq, fun w hw ↦ ?_⟩
  obtain ⟨γ, hγ_cd, hγ0, hγ'0, hγ_fr⟩ := hcurve w hw
  have hv2 := hsecond v hv_cd hv_zero γ hγ_cd hγ0 hγ_fr
  have hρ2 := hsecond ρ hρ_cd hρ_zero γ hγ_cd hγ0 hγ_fr
  rw [hγ'0] at hv2 hρ2
  have hfd_v : fderiv ℝ v x₀ (deriv (deriv γ) 0) =
      ⟪gradient v x₀, ν⟫_ℝ * fderiv ℝ ρ x₀ (deriv (deriv γ) 0) := by
    have h1 : fderiv ℝ v x₀ (deriv (deriv γ) 0) = ⟪gradient v x₀, deriv (deriv γ) 0⟫_ℝ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have h2 : fderiv ℝ ρ x₀ (deriv (deriv γ) 0) = ⟪ν, deriv (deriv γ) 0⟫_ℝ := by
      change fderiv ℝ ρ x₀ (deriv (deriv γ) 0) = ⟪gradient ρ x₀, deriv (deriv γ) 0⟫_ℝ
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    calc fderiv ℝ v x₀ (deriv (deriv γ) 0)
        = ⟪gradient v x₀, deriv (deriv γ) 0⟫_ℝ := h1
      _ = ⟪⟪gradient v x₀, ν⟫_ℝ • ν, deriv (deriv γ) 0⟫_ℝ := by conv_lhs => rw [hgrad_eq]
      _ = ⟪gradient v x₀, ν⟫_ℝ * ⟪ν, deriv (deriv γ) 0⟫_ℝ := real_inner_smul_left _ _ _
      _ = ⟪gradient v x₀, ν⟫_ℝ * fderiv ℝ ρ x₀ (deriv (deriv γ) 0) := by rw [h2]
  have hρ_neg : fderiv ℝ ρ x₀ (deriv (deriv γ) 0) = -fderiv ℝ (fderiv ℝ ρ) x₀ w w := by linarith
  calc fderiv ℝ (fderiv ℝ v) x₀ w w
      = -fderiv ℝ v x₀ (deriv (deriv γ) 0) := by linarith
    _ = -(⟪gradient v x₀, ν⟫_ℝ * fderiv ℝ ρ x₀ (deriv (deriv γ) 0)) := by rw [hfd_v]
    _ = -(⟪gradient v x₀, ν⟫_ℝ * -fderiv ℝ (fderiv ℝ ρ) x₀ w w) := by rw [hρ_neg]
    _ = ⟪gradient v x₀, ν⟫_ℝ * fderiv ℝ (fderiv ℝ ρ) x₀ w w := by ring

/-- Reilly vector field `V(x) = (Δ v x) • ∇ v x - (D² v x)(∇ v x)`. -/
private def reillyField (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Laplacian.laplacian v x • gradient v x - fderiv ℝ (gradient v) x (gradient v x)

private lemma contDiff_reillyField {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (reillyField v) := by
  have hgrad : ContDiff ℝ (⊤ : ℕ∞) (gradient v) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ v)
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp
      (hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hlap : ContDiff ℝ (⊤ : ℕ∞) (Laplacian.laplacian v) := by
    have heq : Laplacian.laplacian v = fun x ↦
        ∑ i : Fin d, fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) := by
      ext x
      exact laplacian_eq_sum_sndFDeriv (EuclideanSpace.basisFun (Fin d) ℝ)
        ((hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x)
    rw [heq]
    refine ContDiff.sum fun i _ ↦ ?_
    have hd2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ v)) :=
      (hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (hd2.clm_apply contDiff_const).clm_apply contDiff_const
  exact (hlap.smul hgrad).sub ((hgrad.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hgrad)

/-- Pointwise Reilly divergence identity:
`divVec (reillyField v) x = (Δ v x)^2 - ∑ i, ∑ j, (D² v x e_i e_j)^2`. -/
private lemma divVec_reillyField {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : EuclideanSpace ℝ (Fin d)) :
    divVec (reillyField v) x =
      (Laplacian.laplacian v x) ^ 2 -
        ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j y ↦ fderiv ℝ v y (b j)
  have hf_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) := fun j ↦
    (hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hgrad_cd : ContDiff ℝ (⊤ : ℕ∞) (gradient v) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ v)
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp
      (hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hfd_f : ∀ j y u, fderiv ℝ (f j) y u = fderiv ℝ (fderiv ℝ v) y u (b j) := fun j y u ↦ by
    have h1 : HasFDerivAt (f j)
        ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp (fderiv ℝ (fderiv ℝ v) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp y
        ((hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) y).hasFDerivAt
    simp [h1.fderiv]
  have hlap_eq : Laplacian.laplacian v = fun y ↦ ∑ j : Fin d, fderiv ℝ (f j) y (b j) := by
    ext y
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) y)
  have hlap_cd : ContDiff ℝ (⊤ : ℕ∞) (Laplacian.laplacian v) := by
    rw [hlap_eq]
    exact ContDiff.sum fun j _ ↦
      ((hf_cd j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  -- Split `divVec (reillyField v) = divVec (Δ v • ∇ v) - divVec (D² v (∇ v))`.
  let F₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ Laplacian.laplacian v y • gradient v y
  let F₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ fderiv ℝ (gradient v) y (gradient v y)
  have hF₁_d : DifferentiableAt ℝ F₁ x :=
    (hlap_cd.smul hgrad_cd).differentiable (by simp) x
  have hF₂_d : DifferentiableAt ℝ F₂ x :=
    ((hgrad_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hgrad_cd).differentiable
      (by simp) x
  have hdiv_sub : divVec (reillyField v) x = divVec F₁ x - divVec F₂ x := by
    have hsub : reillyField v = fun y ↦ F₁ y + (-F₂ y) := funext fun y ↦ sub_eq_add_neg _ _
    rw [hsub, divVec_add hF₁_d hF₂_d.fun_neg]
    have hneg : divVec (fun y ↦ -F₂ y) x = -divVec F₂ x := by
      rw [divVec_eq_sum_orthonormalBasis b (fun y ↦ -F₂ y) x,
        divVec_eq_sum_orthonormalBasis b F₂ x, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hF₂_d.hasFDerivAt.fun_neg.fderiv]
      simp [inner_neg_left]
    rw [hneg, sub_eq_add_neg]
  rw [hdiv_sub]
  -- Compute `divVec F₁ x = (Δ v x)^2 + ∑_i ∑_j f_i(x) * D² f_j(x)(b_i, b_j)`.
  have hdiv₁ : divVec F₁ x = (Laplacian.laplacian v x) ^ 2 +
      ∑ i : Fin d, ∑ j : Fin d, f i x * fderiv ℝ (fderiv ℝ (f j)) x (b i) (b j) := by
    rw [divVec_smul_fun (hlap_cd.differentiable (by simp) x) (hgrad_cd.differentiable (by simp) x),
      divVec_gradient_eq_laplacian (hv.contDiffAt.of_le (by simp)), ← sq, add_comm]
    congr 1
    rw [← b.sum_inner_mul_inner (gradient (Laplacian.laplacian v) x) (gradient v x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : ⟪b i, gradient v x⟫_ℝ = f i x := by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    have hi2 : ⟪gradient (Laplacian.laplacian v) x, b i⟫_ℝ =
        ∑ j : Fin d, fderiv ℝ (fderiv ℝ (f j)) x (b i) (b j) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      have hterm : ∀ j : Fin d,
          HasFDerivAt (fun y ↦ fderiv ℝ (f j) y (b j))
            ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp (fderiv ℝ (fderiv ℝ (f j)) x)) x :=
        fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp x
          ((((hf_cd j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x)
            |>.hasFDerivAt)
      have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j
      have hsum' : HasFDerivAt (Laplacian.laplacian v)
          (∑ j : Fin d, (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
            (fderiv ℝ (fderiv ℝ (f j)) x)) x := by
        rw [hlap_eq]
        convert hsum using 1
        ext y; simp
      rw [hsum'.fderiv]
      simp
    rw [hi1, hi2, mul_comm, Finset.mul_sum]
  -- Compute `divVec F₂ x = ∑_i ∑_j (D² v x b_i b_j)^2 + ∑_i ∑_j f_j(x) * D² f_i(x)(b_i, b_j)`.
  have hdiv₂ : divVec F₂ x =
      (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i) (b j)) ^ 2) +
      ∑ i : Fin d, ∑ j : Fin d, f j x * fderiv ℝ (fderiv ℝ (f i)) x (b i) (b j) := by
    rw [divVec_eq_sum_orthonormalBasis b F₂ x]
    have hcomp_i : ∀ i : Fin d,
        ⟪fderiv ℝ F₂ x (b i), b i⟫_ℝ =
          (∑ j : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i) (b j)) ^ 2) +
          ∑ j : Fin d, f j x * fderiv ℝ (fderiv ℝ (f i)) x (b i) (b j) := fun i ↦ by
      -- Scalar function `y ↦ ⟪b i, F₂ y⟫ = ∑ j, f j y * fderiv (f i) y (b j)`.
      have hscal_eq : (fun y ↦ ⟪b i, F₂ y⟫_ℝ) =
          fun y ↦ ∑ j : Fin d, f j y * fderiv ℝ (f i) y (b j) := by
        ext y
        rw [real_inner_comm, inner_fderiv_gradient_eq_fderiv_fderiv hv y (gradient v y) (b i)]
        have hgrad_exp : gradient v y = ∑ j : Fin d, f j y • b j := by
          have := (b.sum_repr' (gradient v y)).symm
          refine this.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
          congr 1
          rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
        rw [hgrad_exp, map_sum, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul, hfd_f i y (b j)]
      have hL : HasFDerivAt (fun y ↦ ⟪b i, F₂ y⟫_ℝ)
          ((innerSL ℝ (b i)).comp (fderiv ℝ F₂ x)) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x hF₂_d.hasFDerivAt
      have hterm : ∀ j : Fin d,
          HasFDerivAt (fun y ↦ f j y * fderiv ℝ (f i) y (b j))
            (f j x • ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp (fderiv ℝ (fderiv ℝ (f i)) x)) +
              fderiv ℝ (f i) x (b j) • fderiv ℝ (f j) x) x := fun j ↦ by
        have h1 := ((hf_cd j).differentiable (by simp) x).hasFDerivAt
        have h2d : HasFDerivAt (fderiv ℝ (f i)) (fderiv ℝ (fderiv ℝ (f i)) x) x :=
          (((hf_cd i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
            (by simp) x).hasFDerivAt
        have h2 := (ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp x h2d
        convert h1.mul h2 using 1
        · ext y; rfl
        · rfl
      have hR : HasFDerivAt (fun y ↦ ⟪b i, F₂ y⟫_ℝ)
          (∑ j : Fin d, (f j x •
            ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp (fderiv ℝ (fderiv ℝ (f i)) x)) +
            fderiv ℝ (f i) x (b j) • fderiv ℝ (f j) x)) x := by
        rw [hscal_eq]
        convert HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j using 1
        ext y; simp
      have heq := congrArg (fun L ↦ L (b i)) (hL.unique hR)
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add,
        Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.apply_apply, smul_eq_mul] at heq
      rw [real_inner_comm, heq, Finset.sum_add_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfd_f i x (b j), hfd_f j x (b i)]
      have hsym : fderiv ℝ (fderiv ℝ v) x (b j) (b i) = fderiv ℝ (fderiv ℝ v) x (b i) (b j) :=
        (ContDiffAt.isSymmSndFDerivAt (hv.contDiffAt (x := x)) (by simp)).eq (b j) (b i)
      rw [hsym, sq]
    simp_rw [hcomp_i]
    rw [Finset.sum_add_distrib]
  -- The two third-derivative double sums cancel by swapping `i ↔ j` and Schwarz symmetry of `f j`!
  have hcancel :
      (∑ i : Fin d, ∑ j : Fin d, f i x * fderiv ℝ (fderiv ℝ (f j)) x (b i) (b j)) =
      (∑ i : Fin d, ∑ j : Fin d, f j x * fderiv ℝ (fderiv ℝ (f i)) x (b i) (b j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym :=
      (ContDiffAt.isSymmSndFDerivAt ((hf_cd j).contDiffAt (x := x)) (by simp)).eq (b i) (b j)
    rw [hsym]
  rw [hdiv₁, hdiv₂, hcancel]
  ring

/-- **Grisvard–Reilly uniform $H^2$ a priori estimate on a smooth bounded domain**: given a global
normalized defining function `ρ` with boundary curvature bound `D²ρ(x)(w, w) ≤ C_curv ‖w‖²` for
`w ⊥ ∇ρ(x)` and a `C¹` vector field `X` with `c₀ ≤ -⟪X x, ∇ρ x⟫` on `frontier Ω`, every
`v ∈ C^∞(ℝ^d)` vanishing on `frontier Ω` satisfies a uniform `H²` bound in terms of
`∫_Ω (Δ v)^2` and `∫_Ω ‖∇ v‖^2`. -/
private lemma grisvard_reilly_h2_bound
    (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_iff : ∀ x, x ∈ Ω ↔ 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX_cd : ContDiff ℝ (⊤ : ℕ∞) X)
    {c₀ C_curv M_X M_divX : ℝ}
    (hc₀ : 0 < c₀) (hC_curv : 0 ≤ C_curv) (hMX : 0 ≤ M_X) (_hMdivX : 0 ≤ M_divX)
    (hstar : ∀ x ∈ frontier Ω, c₀ ≤ -⟪X x, gradient ρ x⟫_ℝ)
    (hcurv : ∀ x ∈ frontier Ω, ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, gradient ρ x⟫_ℝ = 0 → fderiv ℝ (fderiv ℝ ρ) x w w ≤ C_curv * ‖w‖ ^ 2)
    (hX_bd : ∀ x ∈ Ω, ‖X x‖ ≤ M_X ∧ |divVec X x| ≤ M_divX)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_zero : ∀ x ∈ frontier Ω, v x = 0) :
    let K : ℝ := (d : ℝ) * C_curv
    let ε : ℝ := c₀ / (2 * (K + 1))
    ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 ≤
      2 * (∫ x in Ω, (Laplacian.laplacian v x) ^ 2) +
        (2 * (K / c₀) * (M_divX + M_X ^ 2 / ε)) * (∫ x in Ω, ‖gradient v x‖ ^ 2) := by
  intro K ε
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg d) hC_curv
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  -- Smoothness and integrability helpers.
  have hgrad_cd : ContDiff ℝ (⊤ : ℕ∞) (gradient v) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ v)
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp
      (hv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hlap_cd : ContDiff ℝ (⊤ : ℕ∞) (Laplacian.laplacian v) := by
    have heq : Laplacian.laplacian v = fun x ↦
        ∑ i : Fin d, fderiv ℝ (fderiv ℝ v) x (b i) (b i) := by
      ext x
      exact laplacian_eq_sum_sndFDeriv b
        ((hv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x)
    rw [heq]
    have hd2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ v)) :=
      (hv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact ContDiff.sum fun i _ ↦ (hd2.clm_apply contDiff_const).clm_apply contDiff_const
  let hessSq : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i) (b j)) ^ 2
  have hhess_cont : Continuous hessSq := by
    have hd2_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ v)) :=
      (hv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hhess_cd : ContDiff ℝ (⊤ : ℕ∞) hessSq :=
      ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        ((hd2_cd.clm_apply contDiff_const).clm_apply contDiff_const).pow 2
    exact hhess_cd.continuous
  have hint_Ω : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f → IntegrableOn f Ω :=
    fun hf ↦ (hf.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint_surf : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f →
      Integrable f (surfaceMeasure Ω) := fun hf ↦ by
    have hfin : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hd hΩ
    have hfr_cpt : IsCompact (frontier Ω) :=
      hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    exact hC x hx
  -- Step 1: Apply `gaussGreen_smoothDomain` to `reillyField v`.
  have hgg_reilly := gaussGreen_smoothDomain hd hΩ hρ_cd (fun x hx ↦ (hρ_iff x).mp hx)
    hρ_zero hρ_norm ((contDiff_reillyField hv_cd).of_le (by simp))
  have hreilly_int : (∫ x in Ω, (Laplacian.laplacian v x) ^ 2) - (∫ x in Ω, hessSq x) =
      -(∫ x, ⟪reillyField v x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) := by
    have hlap2_cont : Continuous (fun x ↦ (Laplacian.laplacian v x) ^ 2) :=
      hlap_cd.continuous.pow 2
    rw [← integral_sub (hint_Ω hlap2_cont) (hint_Ω hhess_cont)]
    have heq : (fun x ↦ (Laplacian.laplacian v x) ^ 2 - hessSq x) = divVec (reillyField v) :=
      funext fun x ↦ (divVec_reillyField hv_cd x).symm
    rw [heq]
    exact hgg_reilly
  -- Step 2: Pointwise boundary bound `⟪reillyField v x, ∇ ρ x⟫ ≤ K * ‖∇ v x‖^2` on `frontier Ω`.
  have hbdry_pt : ∀ x ∈ frontier Ω,
      ⟪reillyField v x, gradient ρ x⟫_ℝ ≤ K * ‖gradient v x‖ ^ 2 := by
    intro x hx
    set ν : EuclideanSpace ℝ (Fin d) := gradient ρ x
    have hν_norm : ‖ν‖ = 1 := hρ_norm x hx
    obtain ⟨hgrad_eq, htan⟩ :=
      boundary_gradient_and_tangential_hessian hd hΩ hρ_cd hρ_iff hρ_zero hρ_norm hv_cd hv_zero hx
    set a : ℝ := ⟪gradient v x, ν⟫_ℝ
    have hgrad_sq : ‖gradient v x‖ ^ 2 = a ^ 2 := by
      rw [hgrad_eq, norm_smul, Real.norm_eq_abs, hν_norm, mul_one, sq_abs]
    -- Extend `{0 ↦ ν}` to an orthonormal basis `B : OrthonormalBasis (Fin d) ℝ (ℝ^d)`.
    let i₀ : Fin d := ⟨0, by omega⟩
    let s₀ : Set (Fin d) := {i₀}
    have hortho : Orthonormal ℝ (s₀.domRestrict (fun _ : Fin d ↦ ν)) := by
      rw [orthonormal_iff_ite]
      intro p q
      have hpq : p = q := Subtype.ext (by
        have hp := p.2; have hq := q.2
        simp only [s₀, mem_singleton_iff] at hp hq; rw [hp, hq])
      subst hpq
      simp [Set.domRestrict, hν_norm]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
      simp [Fintype.card_fin]
    obtain ⟨B, hB⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
    have hB0 : B i₀ = ν := hB i₀ (mem_singleton i₀)
    have hreilly_val : ⟪reillyField v x, ν⟫_ℝ =
        a * (∑ k ∈ Finset.univ.erase i₀, fderiv ℝ (fderiv ℝ v) x (B k) (B k)) := by
      unfold reillyField
      rw [inner_sub_left, real_inner_smul_left, hgrad_eq, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one,
        inner_fderiv_gradient_eq_fderiv_fderiv hv_cd x (a • ν) ν,
        map_smul, smul_apply, smul_eq_mul,
        laplacian_eq_sum_sndFDeriv B
          ((hv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hB0]
      ring
    rw [hreilly_val, hgrad_sq]
    have hsum_eq : a * (∑ k ∈ Finset.univ.erase i₀, fderiv ℝ (fderiv ℝ v) x (B k) (B k)) =
        a ^ 2 * (∑ k ∈ Finset.univ.erase i₀, fderiv ℝ (fderiv ℝ ρ) x (B k) (B k)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ i₀ := Finset.ne_of_mem_erase hk
      have horth_k : ⟪B k, ν⟫_ℝ = 0 := by
        rw [← hB0]
        exact B.orthonormal.2 hk_ne
      rw [htan (B k) horth_k]
      ring
    rw [hsum_eq]
    have hsum_le : ∑ k ∈ Finset.univ.erase i₀, fderiv ℝ (fderiv ℝ ρ) x (B k) (B k) ≤ K := by
      calc ∑ k ∈ Finset.univ.erase i₀, fderiv ℝ (fderiv ℝ ρ) x (B k) (B k)
          ≤ ∑ k ∈ Finset.univ.erase i₀, C_curv := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ne : k ≠ i₀ := Finset.ne_of_mem_erase hk
            have horth_k : ⟪B k, ν⟫_ℝ = 0 := by rw [← hB0]; exact B.orthonormal.2 hk_ne
            have h1 := hcurv x hx (B k) horth_k
            rw [B.orthonormal.1 k, one_pow, mul_one] at h1
            exact h1
        _ = ((Finset.univ.erase i₀).card : ℝ) * C_curv := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * C_curv := by
            have hcard_le : ((Finset.univ.erase i₀).card : ℝ) ≤ (d : ℝ) := by
              have : (Finset.univ.erase i₀).card ≤ (Finset.univ : Finset (Fin d)).card :=
                Finset.card_le_card (Finset.erase_subset _ _)
              exact_mod_cast this.trans_eq (by simp)
            exact mul_le_mul_of_nonneg_right hcard_le hC_curv
    calc a ^ 2 * (∑ k ∈ Finset.univ.erase i₀, fderiv ℝ (fderiv ℝ ρ) x (B k) (B k))
        ≤ a ^ 2 * K := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg a)
      _ = K * a ^ 2 := mul_comm _ _
  have hreilly_bd : (∫ x in Ω, hessSq x) ≤
      (∫ x in Ω, (Laplacian.laplacian v x) ^ 2) +
        K * (∫ x, ‖gradient v x‖ ^ 2 ∂(surfaceMeasure Ω)) := by
    have hgrad_ρ_cont : Continuous (gradient ρ) := by
      change Continuous ((InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ ρ)
      exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((hρ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous)
    have hsurf_le : (∫ x, ⟪reillyField v x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) ≤
        K * (∫ x, ‖gradient v x‖ ^ 2 ∂(surfaceMeasure Ω)) := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        (hint_surf ((contDiff_reillyField hv_cd).continuous.inner hgrad_ρ_cont))
        (hint_surf (continuous_const.mul (hgrad_cd.continuous.norm.pow 2))) ?_
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      exact hbdry_pt x hx
    linarith
  -- Step 3: Rellich boundary estimate via `gaussGreen_smoothDomain` on `W x = ‖∇ v x‖^2 • X x`.
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ‖gradient v x‖ ^ 2 • X x
  have hnormsq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ‖gradient v x‖ ^ 2) := by
    have h1 : (fun x ↦ ‖gradient v x‖ ^ 2) = fun x ↦ ⟪gradient v x, gradient v x⟫_ℝ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
    rw [h1]
    exact hgrad_cd.inner ℝ hgrad_cd
  have hW_cd : ContDiff ℝ (⊤ : ℕ∞) W := hnormsq_cd.smul hX_cd
  have hgg_W := gaussGreen_smoothDomain hd hΩ hρ_cd (fun x hx ↦ (hρ_iff x).mp hx)
    hρ_zero hρ_norm (hW_cd.of_le (by simp))
  have hgrad_ρ_cont : Continuous (gradient ρ) := by
    change Continuous ((InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ ρ)
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((hρ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous)
  have hsurf_low : c₀ * (∫ x, ‖gradient v x‖ ^ 2 ∂(surfaceMeasure Ω)) ≤
      (∫ x in Ω, divVec W x) := by
    rw [hgg_W, ← integral_neg, ← integral_const_mul]
    refine integral_mono_ae
      (hint_surf (continuous_const.mul (hgrad_cd.continuous.norm.pow 2)))
      (hint_surf ((hW_cd.continuous.inner hgrad_ρ_cont).neg)) ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    change c₀ * ‖gradient v x‖ ^ 2 ≤ -⟪‖gradient v x‖ ^ 2 • X x, gradient ρ x⟫_ℝ
    rw [real_inner_smul_left, ← mul_neg, mul_comm]
    exact mul_le_mul_of_nonneg_left (hstar x hx) (sq_nonneg _)
  -- Pointwise upper bound on `divVec W x` inside `Ω`.
  have hdivW_le : ∀ x ∈ Ω, divVec W x ≤
      ε * hessSq x + (M_divX + M_X ^ 2 / ε) * ‖gradient v x‖ ^ 2 := by
    intro x hx
    rw [divVec_smul_fun (hnormsq_cd.differentiable (by simp) x)
      (hX_cd.differentiable (by simp) x)]
    have hgrad_normsq : ⟪gradient (fun y ↦ ‖gradient v y‖ ^ 2) x, X x⟫_ℝ =
        2 * ⟪fderiv ℝ (gradient v) x (X x), gradient v x⟫_ℝ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      have h1 : HasFDerivAt (fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ)
          (((innerSL ℝ (gradient v x)).comp (fderiv ℝ (gradient v) x)) +
            ((innerSL ℝ (gradient v x)).comp (fderiv ℝ (gradient v) x))) x := by
        have hgd := (hgrad_cd.differentiable (by simp) x).hasFDerivAt
        have hbi := hgd.inner ℝ hgd
        convert hbi using 1
        ext u
        simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
        rw [real_inner_comm (fderiv ℝ (gradient v) x u)]
      have heq : (fun y ↦ ‖gradient v y‖ ^ 2) = fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq, h1.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, real_inner_comm]
      ring
    rw [hgrad_normsq]
    have h1 : ‖gradient v x‖ ^ 2 * divVec X x ≤ M_divX * ‖gradient v x‖ ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hX_bd x hx).2) (sq_nonneg _)
    -- Cauchy–Schwarz: `‖fderiv (∇ v) x (X x)‖² ≤ hessSq x * ‖X x‖² ≤ hessSq x * M_X²`.
    have hDf_sq : ‖fderiv ℝ (gradient v) x (X x)‖ ^ 2 ≤ hessSq x * M_X ^ 2 := by
      have hnorm_sum : ‖fderiv ℝ (gradient v) x (X x)‖ ^ 2 =
          ∑ i : Fin d, ⟪fderiv ℝ (gradient v) x (X x), b i⟫_ℝ ^ 2 :=
        (b.sum_sq_inner_left (fderiv ℝ (gradient v) x (X x))).symm
      rw [hnorm_sum]
      have hX_exp : X x = ∑ j : Fin d, ⟪X x, b j⟫_ℝ • b j := by
        simpa [real_inner_comm] using (b.sum_repr' (X x)).symm
      have hterm_le : ∀ i : Fin d,
          ⟪fderiv ℝ (gradient v) x (X x), b i⟫_ℝ ^ 2 ≤
            (∑ j : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i) (b j)) ^ 2) * ‖X x‖ ^ 2 := fun i ↦ by
        conv_lhs => rw [inner_fderiv_gradient_eq_fderiv_fderiv hv_cd x (X x) (b i), hX_exp, map_sum]
        have hsum_eq : (∑ j : Fin d, fderiv ℝ (fderiv ℝ v) x (⟪X x, b j⟫_ℝ • b j)) (b i) =
            ∑ j : Fin d, fderiv ℝ (fderiv ℝ v) x (b i) (b j) * ⟪X x, b j⟫_ℝ := by
          rw [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
          have hsym :=
            (ContDiffAt.isSymmSndFDerivAt (hv_cd.contDiffAt (x := x)) (by simp)).eq (b j) (b i)
          rw [hsym]
        rw [hsum_eq, ← b.sum_sq_inner_left (X x)]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j ↦ fderiv ℝ (fderiv ℝ v) x (b i) (b j)) (fun j ↦ ⟪X x, b j⟫_ℝ)
      calc ∑ i : Fin d, ⟪fderiv ℝ (gradient v) x (X x), b i⟫_ℝ ^ 2
          ≤ ∑ i : Fin d, (∑ j : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i) (b j)) ^ 2) * ‖X x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = hessSq x * ‖X x‖ ^ 2 := by rw [← Finset.sum_mul]
        _ ≤ hessSq x * M_X ^ 2 := by
            have hhs : 0 ≤ hessSq x :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hX_bd x hx).1 2) hhs
    have h2 : 2 * ⟪fderiv ℝ (gradient v) x (X x), gradient v x⟫_ℝ ≤
        ε * hessSq x + (M_X ^ 2 / ε) * ‖gradient v x‖ ^ 2 := by
      have hcs : ⟪fderiv ℝ (gradient v) x (X x), gradient v x⟫_ℝ ≤
          ‖fderiv ℝ (gradient v) x (X x)‖ * ‖gradient v x‖ := real_inner_le_norm _ _
      by_cases hMX0 : M_X = 0
      · have hzero : ‖fderiv ℝ (gradient v) x (X x)‖ ^ 2 ≤ 0 := by
          simpa [hMX0] using hDf_sq
        have hfn : ‖fderiv ℝ (gradient v) x (X x)‖ = 0 := by
          nlinarith [sq_nonneg ‖fderiv ℝ (gradient v) x (X x)‖,
            norm_nonneg (fderiv ℝ (gradient v) x (X x))]
        have hhs : 0 ≤ hessSq x :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        simp only [hMX0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          zero_mul, add_zero]
        rw [hfn, zero_mul] at hcs
        nlinarith [hcs, hε_pos, hhs]
      · have hMX_pos : 0 < M_X := lt_of_le_of_ne hMX (Ne.symm hMX0)
        have hsq : 0 ≤ (Real.sqrt ε / M_X * ‖fderiv ℝ (gradient v) x (X x)‖ -
            M_X / Real.sqrt ε * ‖gradient v x‖) ^ 2 := sq_nonneg _
        have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
        have hexp : (Real.sqrt ε / M_X * ‖fderiv ℝ (gradient v) x (X x)‖ -
            M_X / Real.sqrt ε * ‖gradient v x‖) ^ 2 =
            ε / M_X ^ 2 * ‖fderiv ℝ (gradient v) x (X x)‖ ^ 2 -
              2 * (‖fderiv ℝ (gradient v) x (X x)‖ * ‖gradient v x‖) +
              (M_X ^ 2 / ε) * ‖gradient v x‖ ^ 2 := by
          have hsqe : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
          field_simp [hMX_pos.ne', hsqrt_pos.ne']
          rw [hsqe]
          ring
        have hterm : ε / M_X ^ 2 * ‖fderiv ℝ (gradient v) x (X x)‖ ^ 2 ≤ ε * hessSq x := by
          have h1 := mul_le_mul_of_nonneg_left hDf_sq (div_nonneg hε_pos.le (sq_nonneg M_X))
          have h2 : ε / M_X ^ 2 * (hessSq x * M_X ^ 2) = ε * hessSq x := by
            field_simp [hMX_pos.ne']
          linarith
        linarith
    linarith
  have hdivW_int : (∫ x in Ω, divVec W x) ≤
      ε * (∫ x in Ω, hessSq x) + (M_divX + M_X ^ 2 / ε) * (∫ x in Ω, ‖gradient v x‖ ^ 2) := by
    have hcont_divW : Continuous (divVec W) := continuous_divVec (hW_cd.of_le (by simp))
    have hI1 : IntegrableOn (fun x ↦ ε * hessSq x) Ω :=
      (hint_Ω hhess_cont).const_mul ε
    have hI2 : IntegrableOn (fun x ↦ (M_divX + M_X ^ 2 / ε) * ‖gradient v x‖ ^ 2) Ω :=
      (hint_Ω (hgrad_cd.continuous.norm.pow 2)).const_mul _
    have hle := setIntegral_mono_on (hint_Ω hcont_divW) (hI1.add hI2) hΩ.isOpen.measurableSet
      hdivW_le
    change (∫ x in Ω, divVec W x) ≤
      ∫ x in Ω, (ε * hessSq x + (M_divX + M_X ^ 2 / ε) * ‖gradient v x‖ ^ 2) at hle
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul] at hle
    exact hle
  -- Step 4: Combine `hreilly_bd`, `hsurf_low`, and `hdivW_int` and absorb `(1/2) ∫ hessSq`!
  have hsurf_bound : (∫ x, ‖gradient v x‖ ^ 2 ∂(surfaceMeasure Ω)) ≤
      (ε / c₀) * (∫ x in Ω, hessSq x) +
        ((M_divX + M_X ^ 2 / ε) / c₀) * (∫ x in Ω, ‖gradient v x‖ ^ 2) := by
    have hcomb := hsurf_low.trans hdivW_int
    have hdiv := (le_div_iff₀' hc₀).mpr hcomb
    convert hdiv using 1
    ring
  have hKε : K * (ε / c₀) ≤ 1 / 2 := by
    dsimp only [ε]
    have h1 : K * (c₀ / (2 * (K + 1)) / c₀) = K / (2 * (K + 1)) := by
      field_simp [hc₀.ne', (show (0 : ℝ) < K + 1 by linarith).ne']
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hhess_nn : 0 ≤ ∫ x in Ω, hessSq x :=
    setIntegral_nonneg hΩ.isOpen.measurableSet fun x _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hK_mul := mul_le_mul_of_nonneg_left hsurf_bound hK_nn
  have hK_abs : K * ((ε / c₀) * (∫ x in Ω, hessSq x)) ≤ (1 / 2) * (∫ x in Ω, hessSq x) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKε hhess_nn
  have hring : K * ((M_divX + M_X ^ 2 / ε) / c₀) = (K / c₀) * (M_divX + M_X ^ 2 / ε) := by ring
  rw [mul_add, ← mul_assoc K ((M_divX + M_X ^ 2 / ε) / c₀), hring] at hK_mul
  change (∫ x in Ω, hessSq x) ≤ _
  linarith


/-- **Smooth strictly convex exhaustion of a curvilinear cube with uniform Grisvard–Reilly $H^2$
bounds**: for every dimension `d ≥ 2` and global `C^∞` diffeomorphism
`F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`, there exist smooth bounded open domains
`Ω_m ⊂⊂ F((0, 1)^d)` exhausting every compact subset of `F((0, 1)^d)` and a uniform constant
`C > 0` (independent of `m`) such that every `v ∈ C^∞(ℝ^d)` vanishing on `frontier Ω_m` satisfies
`∫_{Ω_m} ‖D² v‖_F² ≤ C * ((∫_{Ω_m} (Δ v)²) + (∫_{Ω_m} ‖∇ v‖²))`. -/
theorem exists_curvilinearCube_smooth_exhaustion_with_h2_bound
    {d : ℕ} (hd : 2 ≤ d)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) :
    ∃ (Ω : ℕ → Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < C ∧
      (∀ m, IsSmoothBoundedDomain (Ω m : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ m, closure (Ω m : Set (EuclideanSpace ℝ (Fin d))) ⊆
        F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1}) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        K ⊆ F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1} →
        ∃ M : ℕ, ∀ m ≥ M, K ⊆ (Ω m : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ (m : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) v →
        (∀ x ∈ frontier (Ω m : Set (EuclideanSpace ℝ (Fin d))), v x = 0) →
        (∫ x in (Ω m : Set (EuclideanSpace ℝ (Fin d))),
            ∑ i : Fin d, ∑ j : Fin d,
              (fderiv ℝ (fderiv ℝ v) x
                (EuclideanSpace.basisFun (Fin d) ℝ i)
                (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2) ≤
          C * ((∫ x in (Ω m : Set (EuclideanSpace ℝ (Fin d))), (Laplacian.laplacian v x) ^ 2) +
            (∫ x in (Ω m : Set (EuclideanSpace ℝ (Fin d))), ‖gradient v x‖ ^ 2))) := by
  obtain ⟨Ω, X, c₀, C_curv, hc₀, hC_curv, hX_cd, hΩ_sm, hΩ_sub, hΩ_exh, hgeom⟩ :=
    exists_curvilinearCube_smooth_exhaustion_geometry (by omega : 1 ≤ d) F hF hFinv
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    F '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hF.continuous
  obtain ⟨MX₀, hMX₀⟩ := hK₀_cpt.exists_bound_of_continuousOn hX_cd.continuous.continuousOn
  obtain ⟨Mdiv₀, hMdiv₀⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (continuous_divVec (hX_cd.of_le (by simp))).continuousOn
  set M_X : ℝ := max MX₀ 0
  set M_divX : ℝ := max Mdiv₀ 0
  have hMX_nn : 0 ≤ M_X := le_max_right _ _
  have hMdivX_nn : 0 ≤ M_divX := le_max_right _ _
  let K : ℝ := (d : ℝ) * C_curv
  let ε : ℝ := c₀ / (2 * (K + 1))
  let C : ℝ := max 2 (2 * (K / c₀) * (M_divX + M_X ^ 2 / ε))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Ω, C, hC_pos, hΩ_sm, hΩ_sub, hΩ_exh, fun m v hv_cd hv_zero ↦ ?_⟩
  obtain ⟨ρ, hρ_cd, hρ_iff, hρ_fr⟩ := hgeom m
  have hX_bd : ∀ x ∈ (Ω m : Set (EuclideanSpace ℝ (Fin d))),
      ‖X x‖ ≤ M_X ∧ |divVec X x| ≤ M_divX := fun x hx ↦ by
    have hxK₀ : x ∈ K₀ := by
      obtain ⟨η, hη, rfl⟩ := hΩ_sub m (subset_closure hx)
      exact ⟨η, fun j _ ↦ Set.Ioo_subset_Icc_self (hη j), rfl⟩
    have hdiv_le : |divVec X x| ≤ Mdiv₀ := by
      simpa [Real.norm_eq_abs] using hMdiv₀ x hxK₀
    exact ⟨(hMX₀ x hxK₀).trans (le_max_left MX₀ 0), hdiv_le.trans (le_max_left Mdiv₀ 0)⟩
  have hbd := grisvard_reilly_h2_bound hd (hΩ_sm m) hρ_cd hρ_iff
    (fun x hx ↦ (hρ_fr x hx).1) (fun x hx ↦ (hρ_fr x hx).2.1)
    hX_cd hc₀ hC_curv hMX_nn hMdivX_nn
    (fun x hx ↦ (hρ_fr x hx).2.2.1) (fun x hx ↦ (hρ_fr x hx).2.2.2)
    hX_bd hv_cd hv_zero
  have hlap_nn : 0 ≤ ∫ x in (Ω m : Set _), (Laplacian.laplacian v x) ^ 2 :=
    setIntegral_nonneg (Ω m).isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hgrad_nn : 0 ≤ ∫ x in (Ω m : Set _), ‖gradient v x‖ ^ 2 :=
    setIntegral_nonneg (Ω m).isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hC1 : 2 ≤ C := le_max_left _ _
  have hC2 : 2 * (K / c₀) * (M_divX + M_X ^ 2 / ε) ≤ C := le_max_right _ _
  calc (∫ x in (Ω m : Set _),
        ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.basisFun (Fin d) ℝ i)
            (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2)
      ≤ 2 * (∫ x in (Ω m : Set _), (Laplacian.laplacian v x) ^ 2) +
          (2 * (K / c₀) * (M_divX + M_X ^ 2 / ε)) *
            (∫ x in (Ω m : Set _), ‖gradient v x‖ ^ 2) := hbd
    _ ≤ C * (∫ x in (Ω m : Set _), (Laplacian.laplacian v x) ^ 2) +
          C * (∫ x in (Ω m : Set _), ‖gradient v x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hlap_nn)
          (mul_le_mul_of_nonneg_right hC2 hgrad_nn)
    _ = C * ((∫ x in (Ω m : Set _), (Laplacian.laplacian v x) ^ 2) +
          (∫ x in (Ω m : Set _), ‖gradient v x‖ ^ 2)) := by ring

end GrisvardReilly

end PaperLib
