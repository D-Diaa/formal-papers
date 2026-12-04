/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers
import PaperLib.Analysis.PDE.MongeAmpere.LinearizedMollify
import PaperLib.Analysis.PDE.MongeAmpere.SectionNormalize
import PaperLib.LinearAlgebra.Matrix.SpectralPart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Exhaustion Subdomain Geometry, AM–GM Subsolution, and Concave Boundary Barrier

Geometric and barrier estimates on sublevel exhaustion subdomains `Ω_t = {x ∈ Ω | ρ x < -t}`
(`0 < t < t₀`) of a bounded uniformly convex `C³` domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`):

* **Preliminary geometric and Hessian lemmas**: Householder unit-vector reflection
  (`householder_map_unit`), Euclidean slab volume bound (`volume_slab_le`), second-order Taylor
  upper bound (`second_order_upper_bound`), affine invariance of the Monge–Ampère determinant
  (`mongeAmpereDet_sub_affine`), and strict tangent separation for positive-definite Hessians
  (`strict_tangent_pos_of_posDef`).
* **Barrier estimates**: AM–GM strict subsolution lower bound
  (`linearizedMongeAmpereDriftOp_ge_of_hess_lower`) and concave boundary-power supersolution
  (`linearizedMongeAmpereDriftOp_concave_power_nonpos`).
* **Exhaustion subdomain geometry** (`exists_exhaustion_subdomain_geometry`): uniform defining
  function, section balancing, inward-normal linear bounds, slab-volume section height bounds, and
  interior frontier ray points on `Ω_t` with constants depending only on `Ω`, `lam`, and `Lam`.

## Main results

* `PaperLib.PDE.householder_map_unit`
* `PaperLib.PDE.volume_slab_le`
* `PaperLib.PDE.second_order_upper_bound`
* `PaperLib.PDE.mongeAmpereDet_sub_affine`
* `PaperLib.PDE.strict_tangent_pos_of_posDef`
* `PaperLib.PDE.linearizedMongeAmpereDriftOp_ge_of_hess_lower`
* `PaperLib.PDE.linearizedMongeAmpereDriftOp_concave_power_nonpos`
* `PaperLib.PDE.exists_exhaustion_subdomain_geometry`

## References

* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, `doi:10.4171/170`, `ISBN 978-3-03719-170-5`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.
* N. Q. Le, *Boundary Harnack inequality for the linearized Monge–Ampère equations and
  applications*, Trans. Amer. Math. Soc. **369** (2017), no. 9, 6583–6611,
  `doi:10.1090/tran/7220`.
* N. Q. Le and T. Nguyen, *Global `W^{2,p}` estimates for solutions to the linearized
  Monge–Ampère equations*, Math. Ann. **358** (2014), no. 3–4, 629–700,
  `doi:10.1007/s00208-013-0974-6`.

## Tags

Monge–Ampère equation, linearized Monge–Ampère operator, exhaustion subdomains, concave barrier,
section geometry
-/

public section

noncomputable section

namespace PaperLib.PDE

open TauCeti.PDE (convexOn_of_mongeAmpereHessian_posDef exists_ray_mem_frontier
  exists_uniformlyConvex_domain_geometry linearizedMongeAmpereDriftOp
  linearizedMongeAmpereDriftOp_eq_sum_add_inner linearizedMongeAmpereDriftOp_eq_trace_add_inner
  ln_maMeas_bds_of_det_bds mongeAmpereSectionMap mongeAmpereSectionMap_apply
  mongeAmpere_interior_section_normalize)
open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section PreliminaryLemmas

/-- Householder orthogonal reflection mapping a unit vector `u` to a unit vector `w`. -/
theorem householder_map_unit {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R u = w := by
  by_cases huw : u = w
  · exact ⟨LinearIsometryEquiv.refl ℝ _, huw⟩
  let a := u - w
  have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huw)
  let fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fn
      map_add' := fun x y ↦ by
        simp only [fn, inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [fn, RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]
        congr 2; ring }
  have hfx : ∀ x, f x = fn x := fun _ ↦ rfl
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    have hinner : ⟪a, fn x⟫_ℝ = -⟪a, x⟫_ℝ := by
      simp only [fn, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_ne]; ring
    rw [hfx, hfx]
    simp only [fn, hinner]
    rw [show 2 * -⟪a, x⟫_ℝ / ‖a‖ ^ 2 = -(2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) by ring,
      neg_smul, sub_neg_eq_add]
    exact sub_add_cancel x _
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖fn x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [fn]
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x a, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ha_ne]; ring
    rw [hfx]
    nlinarith [norm_nonneg (fn x), norm_nonneg x]
  refine ⟨LinearIsometryEquiv.mk
    { toLinearMap := f, invFun := f, left_inv := hinv, right_inv := hinv } hnorm, ?_⟩
  change fn u = w
  have hnum : 2 * ⟪a, u⟫_ℝ = ‖a‖ ^ 2 := by
    dsimp only [a]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm w u]
    ring
  simp only [fn, hnum, div_self (pow_ne_zero 2 ha_ne), one_smul]
  dsimp only [a]; abel

/-- Volume of a slab `{x ∈ ℝⁿ | 0 ≤ ⟪ν, x - x₀⟫ < r ∧ ‖x - x₀‖ ≤ R}` is bounded by
`r * (2 R)^{n - 1}` for any unit vector `ν` (`n ≥ 1`). -/
theorem volume_slab_le {n : ℕ} (hn : 0 < n)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1)
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    volume {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ ⟪ν, x - x₀⟫_ℝ ∧ ⟪ν, x - x₀⟫_ℝ < r ∧ ‖x - x₀‖ ≤ R} ≤
      ENNReal.ofReal (r * (2 * R) ^ (n - 1)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have he₀ : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  obtain ⟨Q, hQ⟩ := householder_map_unit hν he₀
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | 0 ≤ ⟪ν, x - x₀⟫_ℝ ∧ ⟪ν, x - x₀⟫_ℝ < r ∧ ‖x - x₀‖ ≤ R}
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ if i = i₀ then Icc 0 r else Icc (-R) R
  have hsub : (fun x ↦ (Q (x - x₀)).ofLp) '' S ⊆ box := by
    rintro y ⟨x, hx, rfl⟩ i _
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true, mem_Icc]
      have hcoord : (Q (x - x₀)).ofLp i₀ = ⟪ν, x - x₀⟫_ℝ := by
        have h1 : ⟪EuclideanSpace.single i₀ (1 : ℝ), Q (x - x₀)⟫_ℝ =
            (Q (x - x₀)).ofLp i₀ := by
          simp [EuclideanSpace.inner_single_left]
        rw [← h1, ← hQ, Q.inner_map_map]
      rw [hcoord]
      exact ⟨hx.1, hx.2.1.le⟩
    · simp only [hi, ite_false, mem_Icc]
      have hnorm : |(Q (x - x₀)).ofLp i| ≤ ‖Q (x - x₀)‖ :=
        PiLp.norm_apply_le (Q (x - x₀)) i
      rw [Q.norm_map] at hnorm
      exact abs_le.mp (hnorm.trans hx.2.2)
  have hmp_trans : MeasurePreserving (fun x ↦ x - x₀) volume volume :=
    measurePreserving_sub_right volume x₀
  have hmp_Q : MeasurePreserving Q volume volume := Q.measurePreserving
  have hmp_ofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hmp : MeasurePreserving (fun x ↦ (Q (x - x₀)).ofLp) volume volume :=
    (hmp_ofLp.comp hmp_Q).comp hmp_trans
  have hinj : Function.Injective (fun x ↦ (Q (x - x₀)).ofLp) := by
    intro a b hab
    have h1 : Q (a - x₀) = Q (b - x₀) := by ext i; exact congrFun hab i
    exact sub_left_inj.mp (Q.injective h1)
  have hvol_eq : volume S = volume ((fun x ↦ (Q (x - x₀)).ofLp) '' S) := by
    have hmeas : MeasurableEmbedding (fun x ↦ (Q (x - x₀)).ofLp) := by
      have h1 : MeasurableEmbedding (fun x ↦ x - x₀) :=
        (Homeomorph.subRight x₀).measurableEmbedding
      have h2 : MeasurableEmbedding Q := Q.toHomeomorph.measurableEmbedding
      have h3 : MeasurableEmbedding (@WithLp.ofLp 2 (Fin n → ℝ)) :=
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      exact (h3.comp h2).comp h1
    rw [← hmp.measure_preimage_emb hmeas, preimage_image_eq _ hinj]
  rw [hvol_eq]
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  have hprod : ∏ i : Fin n, volume (if i = i₀ then Icc (0 : ℝ) r else Icc (-R) R) =
      ENNReal.ofReal r * (ENNReal.ofReal (2 * R)) ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [ite_true, Real.volume_Icc, sub_zero]
    congr 1
    have hrem : ∀ i ∈ Finset.univ.erase i₀,
        volume (if i = i₀ then Icc (0 : ℝ) r else Icc (-R) R) = ENNReal.ofReal (2 * R) := by
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [hne, Real.volume_Icc, show R - -R = 2 * R by ring]
    rw [Finset.prod_congr rfl hrem, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [hprod, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hr.le]

/-- Second-order Taylor upper bound along a segment for a `C²` function with bounded Hessian. -/
theorem second_order_upper_bound {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W) {C_ρ : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x₀ x ⊆ W)
    (hhess : ∀ z ∈ segment ℝ x₀ x, ‖fderiv ℝ (∇ ρ) z‖ ≤ C_ρ) :
    ρ x ≤ ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (C_ρ / 2) * ‖x - x₀‖ ^ 2 := by
  set d := x - x₀
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x₀ x := fun t ht ↦ by
    refine ⟨1 - t, t, by linarith only [ht.2], ht.1, by ring, ?_⟩
    simp only [γ, d, sub_smul, one_smul, smul_sub]; abel
  have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := by
    have hfd := hρ2.fderiv_of_isOpen hW (m := 1) (by norm_num)
    have heq : ∇ ρ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ ρ :=
      funext fun _ ↦ rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ρ (γ s)) ⟪∇ ρ (γ t), d⟫_ℝ t := fun t ht ↦ by
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x₀
    have hdiff : DifferentiableAt ℝ ρ (γ t) :=
      (hρ2.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt two_ne_zero
    simpa [Function.comp_def] using hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ⟪∇ ρ (γ s), d⟫_ℝ) ⟪fderiv ℝ (∇ ρ) (γ t) d, d⟫_ℝ t := fun t ht ↦ by
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x₀
    have hdg : DifferentiableAt ℝ (∇ ρ) (γ t) :=
      (hgrad_cd.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt one_ne_zero
    have hcomp := hdg.hasFDerivAt.comp_hasDerivAt t hline
    have hinner := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hcomp
    simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hinner
  have hslope_le : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪∇ ρ (γ t), d⟫_ℝ ≤ ⟪∇ ρ x₀, d⟫_ℝ + (C_ρ * ‖d‖ ^ 2) * t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [γ]
    · have hcont : ContinuousOn (fun s ↦ ⟪∇ ρ (γ s), d⟫_ℝ) (Icc 0 t) :=
        fun s hs ↦ (hg_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
      have hder : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt (fun r ↦ ⟪∇ ρ (γ r), d⟫_ℝ) ⟪fderiv ℝ (∇ ρ) (γ s) d, d⟫_ℝ s :=
        fun s hs ↦ hg_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ⟪∇ ρ (γ s), d⟫_ℝ)
        (fun s ↦ ⟪fderiv ℝ (∇ ρ) (γ s) d, d⟫_ℝ) ht_pos hcont hder
      have hξ_mem : γ ξ ∈ segment ℝ x₀ x := hγ_mem ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩
      have hbd : ⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ ≤ C_ρ * ‖d‖ ^ 2 := by
        calc ⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ
            ≤ |⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ| := le_abs_self _
          _ ≤ ‖fderiv ℝ (∇ ρ) (γ ξ) d‖ * ‖d‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖fderiv ℝ (∇ ρ) (γ ξ)‖ * ‖d‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (C_ρ * ‖d‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hhess _ hξ_mem) (norm_nonneg _)) (norm_nonneg _)
          _ = C_ρ * ‖d‖ ^ 2 := by ring
      have hdiff : ⟪∇ ρ (γ t), d⟫_ℝ - ⟪∇ ρ x₀, d⟫_ℝ = ⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ * t := by
        have h0 : γ 0 = x₀ := by simp [γ]
        rw [← h0, show ⟪∇ ρ (γ t), d⟫_ℝ - ⟪∇ ρ (γ 0), d⟫_ℝ =
            ((⟪∇ ρ (γ t), d⟫_ℝ - ⟪∇ ρ (γ 0), d⟫_ℝ) / (t - 0)) * t by
              rw [sub_zero, div_mul_cancel₀ _ ht_pos.ne'], ← hmv]
      have hmul := mul_le_mul_of_nonneg_right hbd ht_pos.le
      linarith only [hdiff, hmul]
  let g : ℝ → ℝ := fun t ↦ ρ (γ t) - (ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ * t + (C_ρ / 2) * ‖d‖ ^ 2 * t ^ 2)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    intro t ht
    exact ((hψ_deriv t ht).continuousAt.sub
      (by fun_prop : Continuous fun s : ℝ ↦
        ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ * s + (C_ρ / 2) * ‖d‖ ^ 2 * s ^ 2).continuousAt).continuousWithinAt
  have hg_der : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g (⟪∇ ρ (γ t), d⟫_ℝ - (⟪∇ ρ x₀, d⟫_ℝ + C_ρ * ‖d‖ ^ 2 * t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ * s) ⟪∇ ρ x₀, d⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).const_mul ⟪∇ ρ x₀, d⟫_ℝ).const_add (ρ x₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ (C_ρ / 2) * ‖d‖ ^ 2 * s ^ 2)
        (C_ρ * ‖d‖ ^ 2 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul ((C_ρ / 2) * ‖d‖ ^ 2)
      convert hp using 1; ring
    exact (hψ_deriv t ⟨ht.1.le, ht.2.le⟩).sub (h1.add h2)
  have hanti : AntitoneOn g (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont
      (fun t ht ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht
        exact (hg_der t ht').differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht
        rw [(hg_der t ht').deriv]
        linarith only [hslope_le t ⟨ht'.1.le, ht'.2.le⟩])
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = ρ x - (ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ + (C_ρ / 2) * ‖d‖ ^ 2) := by
    simp [g, γ, d]
  rw [hg0, hg1] at hle
  linarith only [hle]

/-- Subtracting an affine function leaves `mongeAmpereDet` unchanged on an open set. -/
theorem mongeAmpereDet_sub_affine {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    mongeAmpereDet (fun y ↦ u y - (⟪v, y⟫_ℝ + c)) x = mongeAmpereDet u x := by
  have hH : mongeAmpereHessian (fun y ↦ u y - (⟪v, y⟫_ℝ + c)) x = mongeAmpereHessian u x := by
    have hfd_eq : ∀ y ∈ Ω,
        fderiv ℝ (fun z ↦ u z - (⟪v, z⟫_ℝ + c)) y = fderiv ℝ u y - innerSL ℝ v := fun y hy ↦ by
      have hdu : HasFDerivAt u (fderiv ℝ u y) y :=
        (hu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero |>.hasFDerivAt
      have hdl : HasFDerivAt (fun z ↦ ⟪v, z⟫_ℝ + c) (innerSL ℝ v) y :=
        (innerSL ℝ v).hasFDerivAt.add_const c
      exact (hdu.sub hdl).fderiv
    have hev : fderiv ℝ (fun z ↦ u z - (⟪v, z⟫_ℝ + c)) =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ u y - innerSL ℝ v) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) hfd_eq
    have hfd2 : fderiv ℝ (fderiv ℝ (fun z ↦ u z - (⟪v, z⟫_ℝ + c))) x =
        fderiv ℝ (fderiv ℝ u) x := by
      rw [hev.fderiv_eq, fderiv_sub_const]
    ext i j
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hfd2]
  rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian, hH]

/-- Strict tangent separation: if `u ∈ C²(U)` has positive-definite Hessian everywhere on an open
set `U` and `segment ℝ x₀ p ⊆ U` with `p ≠ x₀`, then `u p > u x₀ + ⟪∇ u x₀, p - x₀⟫_ℝ`. -/
theorem strict_tangent_pos_of_posDef {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hpd : ∀ x ∈ U, (mongeAmpereHessian u x).PosDef)
    {x₀ p : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x₀ p ⊆ U) (hne : p ≠ x₀) :
    0 < u p - (u x₀ + ⟪∇ u x₀, p - x₀⟫_ℝ) := by
  set d := p - x₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_ofLp_ne : d.ofLp ≠ 0 := fun h ↦ hd_ne (by ext i; exact congrFun h i)
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x₀ p := fun t ht ↦ by
    refine ⟨1 - t, t, by linarith only [ht.2], ht.1, by ring, ?_⟩
    simp only [γ, d, sub_smul, one_smul, smul_sub]; abel
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) U := by
    have hfd := hu.fderiv_of_isOpen hUo (m := 1) (by norm_num)
    have heq : ∇ u =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ u :=
      funext fun _ ↦ rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  let φ : ℝ → ℝ := fun t ↦ u (γ t) - (u x₀ + t * ⟪∇ u x₀, d⟫_ℝ)
  let φ' : ℝ → ℝ := fun t ↦ ⟪∇ u (γ t), d⟫_ℝ - ⟪∇ u x₀, d⟫_ℝ
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x₀
    have hdiff : DifferentiableAt ℝ u (γ t) :=
      (hu.contDiffAt (hUo.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt two_ne_zero
    have h1 : HasDerivAt (fun s ↦ u (γ s)) ⟪∇ u (γ t), d⟫_ℝ t := by
      simpa [Function.comp_def] using hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ u x₀ + s * ⟪∇ u x₀, d⟫_ℝ) ⟪∇ u x₀, d⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪∇ u x₀, d⟫_ℝ).const_add (u x₀)
    exact h1.sub h2
  have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ' ⟪fderiv ℝ (∇ u) (γ t) d, d⟫_ℝ t := fun t ht ↦ by
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x₀
    have hdg : DifferentiableAt ℝ (∇ u) (γ t) :=
      (hgrad_cd.contDiffAt (hUo.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt one_ne_zero
    have hcomp := hdg.hasFDerivAt.comp_hasDerivAt t hline
    have hinner := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hcomp
    have h1 : HasDerivAt (fun s ↦ ⟪∇ u (γ s), d⟫_ℝ) ⟪fderiv ℝ (∇ u) (γ t) d, d⟫_ℝ t := by
      simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hinner
    exact h1.sub_const _
  have hφ'_mono : StrictMonoOn φ' (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hφ'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht
        rw [(hφ'_deriv t ⟨ht'.1.le, ht'.2.le⟩).deriv]
        rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
          ← dotProduct_mongeAmpereHessian_mulVec u (γ t) d d]
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
          (hpd (γ t) (hseg (hγ_mem t ⟨ht'.1.le, ht'.2.le⟩)))).2 hd_ofLp_ne
        simpa [star_trivial] using hpos)
  have hφ_mono : StrictMonoOn φ (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht
        rw [(hφ_deriv t ⟨ht'.1.le, ht'.2.le⟩).deriv]
        have h0 : φ' 0 = 0 := by simp [φ', γ]
        rw [← h0]
        exact hφ'_mono ⟨le_rfl, zero_le_one⟩ ⟨ht'.1.le, ht'.2.le⟩ ht'.1)
  have h01 := hφ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = u p - (u x₀ + ⟪∇ u x₀, p - x₀⟫_ℝ) := by simp [φ, γ, d]
  linarith only [h01, hφ0, hφ1]

/-- Lower volume bound of a section containing the image of a ball under a unimodular
section normalization map `mongeAmpereSectionMap y h A`. -/
private lemma volume_ge_of_ball_subset_preimage_sectionMap {n : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {h r₁ : ℝ} (hh : 0 < h)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ mongeAmpereSectionMap y h A ⁻¹' S) :
    ENNReal.ofReal ((Real.sqrt h) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ≤
      volume S := by
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt h) hs_pos.ne'))
  have hdetA_symm : A.symm.toLinearMap.det = 1 := by
    have hmul : A.toLinearMap.det * A.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by
        ext v; simp, LinearMap.det_id]
    rwa [hdetA, one_mul] at hmul
  have hdetL : L.toLinearMap.det = (Real.sqrt h) ^ n := by
    rw [show L.toLinearMap = Real.sqrt h • A.symm.toLinearMap from
        LinearMap.ext fun _ ↦ rfl,
      LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, hdetA_symm, mul_one]
  have hT_eq : ∀ z, mongeAmpereSectionMap y h A z = y + L z := fun z ↦
    mongeAmpereSectionMap_apply y h A z
  have himg_sub : (fun w ↦ y + w) '' (L.toLinearMap '' ball 0 r₁) ⊆ S := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hmem := hsub hz
    rw [Set.mem_preimage, hT_eq] at hmem
    exact hmem
  calc ENNReal.ofReal ((Real.sqrt h) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₁)
      = ENNReal.ofReal |L.toLinearMap.det| * volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) := by
          rw [hdetL, abs_of_pos (pow_pos hs_pos n)]
    _ = volume (L.toLinearMap '' ball (0 : EuclideanSpace ℝ (Fin n)) r₁) :=
          (Measure.addHaar_image_linearMap volume L.toLinearMap (ball 0 r₁)).symm
    _ = volume ((fun w ↦ y + w) '' (L.toLinearMap '' ball (0 : EuclideanSpace ℝ (Fin n)) r₁)) := by
          rw [image_add_left, measure_preimage_add]
    _ ≤ volume S := measure_mono himg_sub

end PreliminaryLemmas

/-! ### Section 2: AM–GM strict subsolution and concave boundary barrier -/

section Barriers

/-- **AM–GM strict subsolution lower bound**: if `u ∈ C²(U)` has positive-definite Hessian at
`x ∈ U` with `lam ≤ mongeAmpereDet u x` (`0 < lam`), and `ρ ∈ C²(U)` satisfies
`c_ρ * ‖v‖² ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ` (`0 < c_ρ`), then
`n * c_ρ * lam ^ ((n - 1) / n) ≤ linearizedMongeAmpereDriftOp u 0 ρ x`. -/
theorem linearizedMongeAmpereDriftOp_ge_of_hess_lower {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ} {lam c_ρ : ℝ}
    (hlam : 0 < lam) (hc : 0 < c_ρ)
    (hρ_cd : ContDiffOn ℝ 2 ρ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hH_pd : (mongeAmpereHessian u x).PosDef)
    (hdet : lam ≤ mongeAmpereDet u x)
    (hhess : ∀ v : EuclideanSpace ℝ (Fin n), c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    (n : ℝ) * c_ρ * lam ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      linearizedMongeAmpereDriftOp u 0 ρ x := by
  have hρ_at : ContDiffAt ℝ 2 ρ x := hρ_cd.contDiffAt (hUo.mem_nhds hx)
  rw [linearizedMongeAmpereDriftOp_eq_trace_add_inner u 0 hρ_at, Pi.zero_apply,
    inner_zero_left, add_zero]
  set A := mongeAmpereCofactor u x
  set B := mongeAmpereHessian ρ x
  have hA_psd : A.PosSemidef := (mongeAmpereCofactor_posDef hH_pd).posSemidef
  have hB_symm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact mongeAmpereHessian_isSymm hρ_at
  have hdiff_psd : (B - c_ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hB_symm.eq,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    · set e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      have hsub : star v ⬝ᵥ ((B - c_ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
          v ⬝ᵥ (B *ᵥ v) - c_ρ * (v ⬝ᵥ v) := by
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, star_trivial]
      rw [hsub]
      have hdot : v ⬝ᵥ (B *ᵥ v) = ⟪fderiv ℝ (∇ ρ) x e, e⟫_ℝ := by
        rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
        exact dotProduct_mongeAmpereHessian_mulVec ρ x e e
      have hnorm : v ⬝ᵥ v = ‖e‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, e, sq]
      rw [hdot, hnorm]
      linarith only [hhess e]
  have hcI_psd : (c_ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun v ↦ ?_⟩
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, star_trivial, smul_eq_mul]
    exact mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
  have hB_eq : B = c_ρ • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (B - c_ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by abel
  have hB_psd : B.PosSemidef := hB_eq ▸ hcI_psd.add hdiff_psd
  have hdetB : c_ρ ^ n ≤ B.det := by
    have h1 := hcI_psd.det_le_det_add hdiff_psd
    rw [← hB_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
    exact h1
  have hdetA : lam ^ (n - 1) ≤ A.det := by
    have h1 : A.det = (mongeAmpereDet u x) ^ (n - 1) := by
      simp [A]
    rw [h1]
    exact pow_le_pow_left₀ hlam.le hdet (n - 1)
  have hmix := hA_psd.det_mul_det_le_trace_mul_div_card_pow hB_psd
  rw [Fintype.card_fin] at hmix
  have htr_nn : 0 ≤ (A * B).trace := Matrix.trace_mul_nonneg_of_posSemidef hA_psd hB_psd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlhs_pow : (c_ρ * lam ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n = lam ^ (n - 1) * c_ρ ^ n := by
    rw [mul_pow, ← Real.rpow_natCast (lam ^ (((n : ℝ) - 1) / (n : ℝ))) n,
      ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hn_pos.ne',
      show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      Real.rpow_natCast, mul_comm]
  have hpow_le : (c_ρ * lam ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n ≤ ((A * B).trace / (n : ℝ)) ^ n := by
    rw [hlhs_pow]
    exact (mul_le_mul hdetA hdetB (pow_nonneg hc.le n)
      ((pow_nonneg hlam.le (n - 1)).trans hdetA)).trans hmix
  have hbase : c_ρ * lam ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ (A * B).trace / (n : ℝ) :=
    le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (div_nonneg htr_nn hn_pos.le) hpow_le
  have hmul := (le_div_iff₀' hn_pos).mp hbase
  linarith only [hmul, (show (n : ℝ) * c_ρ * lam ^ (((n : ℝ) - 1) / (n : ℝ)) =
    (n : ℝ) * (c_ρ * lam ^ (((n : ℝ) - 1) / (n : ℝ))) by ring)]

/-- **Concave boundary-power supersolution**: for `θ ∈ (0, 1)`, `δ > 0`, `ν, p₀ ∈ ℝⁿ`, and
`B x = (⟪ν, x - p₀⟫_ℝ + δ) ^ θ` on an open set `U` where `⟪ν, x - p₀⟫_ℝ + δ > 0`, `B` is
`C²` on `U` and `L_{u, 0} B ≤ 0` wherever `mongeAmpereHessian u x` is positive definite. -/
theorem linearizedMongeAmpereDriftOp_concave_power_nonpos {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (ν p₀ : EuclideanSpace ℝ (Fin n)) {δ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hpos : ∀ x ∈ U, 0 < ⟪ν, x - p₀⟫_ℝ + δ) :
    let B : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (⟪ν, x - p₀⟫_ℝ + δ) ^ θ
    ContDiffOn ℝ 2 B U ∧
    ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      (mongeAmpereHessian u x).PosDef →
      linearizedMongeAmpereDriftOp u 0 B x ≤ 0 := by
  intro B
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪ν, x - p₀⟫_ℝ + δ
  have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
    ((innerSL ℝ ν).contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hf_deriv : ∀ y, HasFDerivAt f (innerSL ℝ ν) y := fun y ↦ by
    have h1 : HasFDerivAt (fun z ↦ z - p₀) (ContinuousLinearMap.id ℝ _) y :=
      (hasFDerivAt_id y).sub_const p₀
    simpa [f] using ((innerSL ℝ ν).hasFDerivAt.comp y h1).add_const δ
  have hB_cd : ContDiffOn ℝ 2 B U :=
    (hf_cd.contDiffOn.of_le (by simp)).rpow_const_of_ne fun x hx ↦ (hpos x hx).ne'
  refine ⟨hB_cd, fun {u x} hx hH_pd ↦ ?_⟩
  have hfd_B : ∀ y ∈ U,
      fderiv ℝ B y = (θ * (f y) ^ (θ - 1)) • innerSL ℝ ν := fun y hy ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ θ) (θ * (f y) ^ (θ - 1)) (f y) :=
      Real.hasDerivAt_rpow_const (Or.inl (hpos y hy).ne')
    have hcomp := hpow.comp_hasFDerivAt y (hf_deriv y)
    exact hcomp.fderiv
  have hev : fderiv ℝ B =ᶠ[𝓝 x] fun y ↦ (θ * (f y) ^ (θ - 1)) • innerSL ℝ ν :=
    Filter.eventually_of_mem (hUo.mem_nhds hx) hfd_B
  have hscalar : HasFDerivAt (fun y ↦ θ * (f y) ^ (θ - 1))
      ((θ * (θ - 1) * (f x) ^ (θ - 2)) • innerSL ℝ ν) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (θ - 1)) ((θ - 1) * (f x) ^ (θ - 2)) (f x) := by
      rw [show θ - 2 = θ - 1 - 1 by ring]
      exact Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne')
    have hcomp := (hpow.const_mul θ).comp_hasFDerivAt x (hf_deriv x)
    rw [← mul_assoc] at hcomp
    exact hcomp
  have hfd2 : HasFDerivAt (fun y ↦ (θ * (f y) ^ (θ - 1)) • innerSL ℝ ν)
      (((θ * (θ - 1) * (f x) ^ (θ - 2)) • innerSL ℝ ν).smulRight (innerSL ℝ ν)) x :=
    hscalar.smul_const (innerSL ℝ ν)
  have hH_entry : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ B) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (θ * (θ - 1) * (f x) ^ (θ - 2)) * (ν.ofLp i * ν.ofLp j) := fun i j ↦ by
    rw [hev.fderiv_eq, hfd2.fderiv]
    simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, mul_assoc]
  rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left, add_zero]
  have hsum_eq :
      ∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor u x i j *
          fderiv ℝ (fderiv ℝ B) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(θ * (1 - θ) * (f x) ^ (θ - 2)) *
          (ν.ofLp ⬝ᵥ (mongeAmpereCofactor u x *ᵥ ν.ofLp)) := by
    simp_rw [hH_entry]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq]
  have hc_nn : 0 ≤ θ * (1 - θ) * (f x) ^ (θ - 2) := by
    have hfx : 0 < f x := hpos x hx
    exact mul_nonneg (mul_nonneg hθ0.le (sub_nonneg.mpr hθ1.le)) (Real.rpow_pos_of_pos hfx _).le
  have hq_nn : 0 ≤ ν.ofLp ⬝ᵥ (mongeAmpereCofactor u x *ᵥ ν.ofLp) := by
    simpa [star_trivial] using
      (mongeAmpereCofactor_posDef hH_pd).posSemidef.dotProduct_mulVec_nonneg ν.ofLp
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_nn) hq_nn

end Barriers

/-! ### Section 3: Uniform exhaustion subdomain geometry -/

section Exhaustion

private lemma exhaustion_section_balance {n : ℕ}
    {Ω W Ω_t : Set (EuclideanSpace ℝ (Fin n))} {ρ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c_ρ C_ρ g_min g_max t t_bal h₀ : ℝ} {x₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hc_ρ : 0 < c_ρ) (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hg_max : 0 < g_max)
    (htbal_pos : 0 < t_bal) (hh₀_pos : 0 < h₀)
    (hΩ_conv : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hΩt_sub : Ω_t ⊆ Ω) (hΩt_open : IsOpen Ω_t) (hΩt_conv : Convex ℝ Ω_t)
    (hcl_sub_Ω : closure Ω_t ⊆ Ω)
    (hgrad_ρ : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ g_max ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    (hquad_ρ : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω,
      ρ a + ⟪∇ ρ a, b - a⟫_ℝ + (c_ρ / 2) * ‖b - a‖ ^ 2 ≤ ρ b)
    (hρ_conv : ConvexOn ℝ (closure Ω) ρ)
    (hcl_le : ∀ x ∈ closure Ω_t, ρ x + t ≤ 0)
    (hΩt_neg : ρ x₀ + t < 0)
    (hx₀ : x₀ ∈ Ω_t) (hp₀_fr : p₀ ∈ frontier Ω_t)
    (hp₀_ρ : ρ p₀ + t = 0 ∧ g_min / 2 ≤ ‖∇ ρ p₀‖ ∧ ‖∇ ρ p₀‖ ≤ g_max)
    (hh₀_eq : u p₀ - (u x₀ + ⟪∇ u x₀, p₀ - x₀⟫_ℝ) = h₀)
    (hut_conv_cl : ConvexOn ℝ (closure Ω_t) (fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)))
    (hρt_le_gℓ : ∀ z ∈ closure Ω_t,
      0 ≤ -(ρ z + t) ∧ -(ρ z + t) ≤ g_max * ⟪-(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀), z - p₀⟫_ℝ)
    (hbal : ∀ z ∈ TauCeti.convexSection Ω_t u x₀
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀,
      x₀ + t_bal • (x₀ - z) ∈ TauCeti.convexSection Ω_t u x₀
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀) :
    let S₀ := TauCeti.convexSection Ω_t u x₀
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
    let C₄ : ℝ := (1 + t_bal) / t_bal
    let C₆ : ℝ := (1 + (C_ρ / 2) * (8 * C₄ / c_ρ)) / (g_min / 2)
    let ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
    let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
    (∀ s_c ∈ Ico (0 : ℝ) 1, (1 - s_c) • x₀ + s_c • p₀ ∈ S₀) ∧
    (∀ z ∈ closure S₀, -(ρ z + t) ≤ C₄ * (-(ρ x₀ + t))) ∧
    ℓ x₀ ≤ C₆ * (-(ρ x₀ + t)) ∧
    (∀ z ∈ closure S₀, ℓ z ≤ C₄ * C₆ * (-(ρ x₀ + t))) := by
  intro S₀ C₄ C₆ ν ℓ
  set ρ_t : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ x + t
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
  set d₀ : ℝ := -ρ_t x₀
  have hd₀_pos : 0 < d₀ := neg_pos.mpr hΩt_neg
  have hS₀_sub : S₀ ⊆ Ω_t := TauCeti.convexSection_subset
  have hgp₀_pos : 0 < ‖∇ ρ p₀‖ := by linarith only [hp₀_ρ.2.1, hg_min]
  have hC₄_ge1 : 1 ≤ C₄ := by
    simp only [C₄]; rw [one_le_div htbal_pos]; linarith only [htbal_pos]
  have hC₄_pos : 0 < C₄ := by linarith only [hC₄_ge1]
  have hcomb_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      x₀ = (t_bal / (1 + t_bal)) • z + (1 / (1 + t_bal)) • (x₀ + t_bal • (x₀ - z)) := fun z ↦ by
    have h1 : (1 + t_bal : ℝ) ≠ 0 := by positivity
    simp only [smul_add, smul_sub, smul_smul]
    calc x₀ = ((1 / (1 + t_bal)) * (1 + t_bal)) • x₀ := by
          rw [one_div_mul_cancel h1, one_smul]
      _ = (1 / (1 + t_bal)) • x₀ + (1 / (1 + t_bal) * t_bal) • x₀ := by
          rw [mul_add, mul_one, add_smul]
      _ = (t_bal / (1 + t_bal)) • z + ((1 / (1 + t_bal)) • x₀ +
            ((1 / (1 + t_bal) * t_bal) • x₀ - (1 / (1 + t_bal) * t_bal) • z)) := by
          rw [show t_bal / (1 + t_bal) = 1 / (1 + t_bal) * t_bal by ring]; abel
  have hρt_S₀_le : ∀ z ∈ closure S₀, -ρ_t z ≤ C₄ * d₀ := by
    have hopen : ∀ z ∈ S₀, -ρ_t z ≤ C₄ * d₀ := fun z hz ↦ by
      set z' := x₀ + t_bal • (x₀ - z)
      have hz' : z' ∈ S₀ := hbal z hz
      have hcv := hρ_conv.2 (subset_closure (hΩt_sub (hS₀_sub hz)))
        (subset_closure (hΩt_sub (hS₀_sub hz')))
        (show (0 : ℝ) ≤ t_bal / (1 + t_bal) by positivity)
        (show (0 : ℝ) ≤ 1 / (1 + t_bal) by positivity)
        (by field_simp [show (1 + t_bal : ℝ) ≠ 0 by positivity]; ring)
      rw [← hcomb_eq z, smul_eq_mul, smul_eq_mul] at hcv
      have hz'_le : ρ_t z' ≤ 0 := hcl_le z' (subset_closure (hS₀_sub hz'))
      have h1 : (t_bal / (1 + t_bal)) * (-ρ_t z) ≤ d₀ := by
        have hcoef : t_bal / (1 + t_bal) + 1 / (1 + t_bal) = 1 := by
          field_simp [show (1 + t_bal : ℝ) ≠ 0 by positivity]; ring
        have hnp := mul_nonpos_of_nonneg_of_nonpos
          (show (0 : ℝ) ≤ 1 / (1 + t_bal) by positivity) hz'_le
        have ht_eq : (t_bal / (1 + t_bal)) * t + (1 / (1 + t_bal)) * t = t := by
          rw [← add_mul, hcoef, one_mul]
        simp only [d₀, ρ_t] at hnp ⊢
        linarith only [hcv, hnp, ht_eq]
      have h2 := mul_le_mul_of_nonneg_left h1 hC₄_pos.le
      have hcancel : C₄ * (t_bal / (1 + t_bal)) = 1 := by
        simp only [C₄]; field_simp [htbal_pos.ne', (show (1 + t_bal : ℝ) ≠ 0 by positivity)]
      rw [← mul_assoc, hcancel, one_mul] at h2
      exact h2
    intro z hz
    obtain ⟨sz, hsz_mem, hsz_lim⟩ := mem_closure_iff_seq_limit.mp hz
    have hcont : ContinuousAt (fun w ↦ -ρ_t w) z :=
      ((hρ2.continuousOn.add continuousOn_const).neg).continuousAt
        (hWo.mem_nhds (hclW (subset_closure (hcl_sub_Ω (closure_mono hS₀_sub hz)))))
    exact le_of_tendsto (hcont.tendsto.comp hsz_lim)
      (Eventually.of_forall fun k ↦ hopen (sz k) (hsz_mem k))
  have hseg_S₀ : ∀ s_c ∈ Ico (0 : ℝ) 1, (1 - s_c) • x₀ + s_c • p₀ ∈ S₀ := fun s_c hs ↦ by
    have hmemΩ : (1 - s_c) • x₀ + s_c • p₀ ∈ Ω_t := by
      have hmem := hΩt_conv.combo_closure_interior_mem_interior
        (frontier_subset_closure hp₀_fr) (hΩt_open.interior_eq.symm ▸ hx₀)
        hs.1 (show (0 : ℝ) < 1 - s_c by linarith only [hs.2]) (by ring)
      rw [hΩt_open.interior_eq, add_comm] at hmem
      exact hmem
    have hcv := hut_conv_cl.2 (subset_closure hx₀) (frontier_subset_closure hp₀_fr)
      (show (0 : ℝ) ≤ 1 - s_c by linarith only [hs.2]) hs.1 (by ring)
    have hut0 : ut x₀ = 0 := by simp [ut]
    have hutp : ut p₀ = h₀ := hh₀_eq
    rw [hut0, hutp, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
    refine TauCeti.mem_convexSection_iff.mpr ⟨hmemΩ, ?_⟩
    have hlt : ut ((1 - s_c) • x₀ + s_c • p₀) < h₀ :=
      lt_of_le_of_lt hcv (by nlinarith only [hs.2, hh₀_pos])
    simp only [innerₗ_apply_apply, ut] at hlt ⊢
    linarith only [hlt]
  have hmid_mem : ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • p₀) ∈ S₀ := by
    have := hseg_S₀ (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at this; exact this
  have hsq_dist : ‖x₀ - p₀‖ ^ 2 ≤ (8 * C₄ / c_ρ) * d₀ := by
    set mid := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • p₀
    have hmid_cl : mid ∈ closure Ω := subset_closure (hΩt_sub (hS₀_sub hmid_mem))
    have hq1 := hquad_ρ mid hmid_cl x₀ (subset_closure (hΩt_sub hx₀))
    have hq2 := hquad_ρ mid hmid_cl p₀
      (subset_closure (hcl_sub_Ω (frontier_subset_closure hp₀_fr)))
    have hdiff1 : x₀ - mid = (1 / 2 : ℝ) • (x₀ - p₀) := by simp only [mid, smul_sub]; module
    have hdiff2 : p₀ - mid = -((1 / 2 : ℝ) • (x₀ - p₀)) := by simp only [mid, smul_sub]; module
    have hadd_in : ⟪∇ ρ mid, x₀ - mid⟫_ℝ + ⟪∇ ρ mid, p₀ - mid⟫_ℝ = 0 := by
      rw [hdiff1, hdiff2, inner_neg_right, add_neg_cancel]
    have hnorm1 : ‖x₀ - mid‖ ^ 2 = (1 / 4) * ‖x₀ - p₀‖ ^ 2 := by
      rw [hdiff1, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
    have hnorm2 : ‖p₀ - mid‖ ^ 2 = (1 / 4) * ‖x₀ - p₀‖ ^ 2 := by
      rw [hdiff2, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
    have hmid_bd : -ρ_t mid ≤ C₄ * d₀ := hρt_S₀_le mid (subset_closure hmid_mem)
    have hρp₀_eq : ρ p₀ = -t := by linarith only [hp₀_ρ.1]
    have hsum : 2 * ρ_t mid + (c_ρ / 4) * ‖x₀ - p₀‖ ^ 2 ≤ ρ_t x₀ := by
      rw [hnorm1] at hq1; rw [hnorm2] at hq2
      simp only [ρ_t]; linarith only [hq1, hq2, hadd_in, hρp₀_eq]
    have h1 : (c_ρ / 4) * ‖x₀ - p₀‖ ^ 2 ≤ 2 * (C₄ * d₀) := by
      simp only [d₀] at hmid_bd ⊢; linarith only [hsum, hmid_bd, hd₀_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / c_ρ by positivity)
    rwa [show 4 / c_ρ * (c_ρ / 4 * ‖x₀ - p₀‖ ^ 2) = ‖x₀ - p₀‖ ^ 2 by field_simp [hc_ρ.ne'],
      show 4 / c_ρ * (2 * (C₄ * d₀)) = (8 * C₄ / c_ρ) * d₀ by field_simp [hc_ρ.ne']; ring] at h2
  have hℓx₀_le : ℓ x₀ ≤ C₆ * d₀ := by
    have hseg_cl : segment ℝ p₀ x₀ ⊆ closure Ω :=
      hΩ_conv.closure.segment_subset
        (subset_closure (hcl_sub_Ω (frontier_subset_closure hp₀_fr)))
        (subset_closure (hΩt_sub hx₀))
    have hup := second_order_upper_bound hWo hρ2 (hseg_cl.trans hclW)
      (fun z hz ↦ (hgrad_ρ z (hseg_cl hz)).2)
    have hρp₀_eq : ρ p₀ = -t := by linarith only [hp₀_ρ.1]
    have hℓ_eq : ‖∇ ρ p₀‖ * ℓ x₀ = -⟪∇ ρ p₀, x₀ - p₀⟫_ℝ := by
      simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hgp₀_pos.ne', one_mul]
    have hℓ_nn : 0 ≤ ℓ x₀ :=
      nonneg_of_mul_nonneg_right (hd₀_pos.le.trans (hρt_le_gℓ x₀ (subset_closure hx₀)).2) hg_max
    have h1 : (g_min / 2) * ℓ x₀ ≤ ‖∇ ρ p₀‖ * ℓ x₀ :=
      mul_le_mul_of_nonneg_right hp₀_ρ.2.1 hℓ_nn
    have hmul : (g_min / 2) * ℓ x₀ ≤ (1 + (C_ρ / 2) * (8 * C₄ / c_ρ)) * d₀ := by
      have hterm : (C_ρ / 2) * ‖x₀ - p₀‖ ^ 2 ≤ (C_ρ / 2) * ((8 * C₄ / c_ρ) * d₀) :=
        mul_le_mul_of_nonneg_left hsq_dist (by positivity)
      simp only [d₀, ρ_t] at hterm ⊢
      linarith only [hup, hρp₀_eq, hℓ_eq, h1, hterm]
    rw [show C₆ * d₀ = ((1 + (C_ρ / 2) * (8 * C₄ / c_ρ)) * d₀) / (g_min / 2) by
        simp only [C₆]; ring,
      le_div_iff₀' (half_pos hg_min)]
    exact hmul
  have hℓ_S₀_le : ∀ z ∈ closure S₀, ℓ z ≤ C₄ * C₆ * d₀ := by
    have hopen : ∀ z ∈ S₀, ℓ z ≤ C₄ * ℓ x₀ := fun z hz ↦ by
      set z' := x₀ + t_bal • (x₀ - z)
      have hz' : z' ∈ S₀ := hbal z hz
      have hℓ_z'_nn : 0 ≤ ℓ z' :=
        nonneg_of_mul_nonneg_right ((hρt_le_gℓ z' (subset_closure (hS₀_sub hz'))).1.trans
          (hρt_le_gℓ z' (subset_closure (hS₀_sub hz'))).2) hg_max
      have haff : ℓ x₀ = (t_bal / (1 + t_bal)) * ℓ z + (1 / (1 + t_bal)) * ℓ z' := by
        have hcoef : t_bal / (1 + t_bal) + 1 / (1 + t_bal) = 1 := by
          field_simp [show (1 + t_bal : ℝ) ≠ 0 by positivity]; ring
        have hdiff : x₀ - p₀ = (t_bal / (1 + t_bal)) • (z - p₀) +
            (1 / (1 + t_bal)) • (z' - p₀) := by
          conv_lhs => rw [hcomb_eq z]
          have : (t_bal / (1 + t_bal)) • p₀ + (1 / (1 + t_bal)) • p₀ = p₀ := by
            rw [← add_smul, hcoef, one_smul]
          calc (t_bal / (1 + t_bal)) • z + (1 / (1 + t_bal)) • z' - p₀
              = (t_bal / (1 + t_bal)) • z + (1 / (1 + t_bal)) • z' -
                  ((t_bal / (1 + t_bal)) • p₀ + (1 / (1 + t_bal)) • p₀) := by rw [this]
            _ = (t_bal / (1 + t_bal)) • (z - p₀) + (1 / (1 + t_bal)) • (z' - p₀) := by
                simp only [smul_sub]; abel
        simp only [ℓ, hdiff, inner_add_right, real_inner_smul_right]
      have h1 : (t_bal / (1 + t_bal)) * ℓ z ≤ ℓ x₀ := by
        have := mul_nonneg (show (0 : ℝ) ≤ 1 / (1 + t_bal) by positivity) hℓ_z'_nn
        linarith only [haff, this]
      have h2 := mul_le_mul_of_nonneg_left h1 hC₄_pos.le
      have hcancel : C₄ * (t_bal / (1 + t_bal)) = 1 := by
        simp only [C₄]; field_simp [htbal_pos.ne', (show (1 + t_bal : ℝ) ≠ 0 by positivity)]
      rw [← mul_assoc, hcancel, one_mul] at h2
      exact h2
    intro z hz
    obtain ⟨sz, hsz_mem, hsz_lim⟩ := mem_closure_iff_seq_limit.mp hz
    have hcont : Continuous ℓ :=
      (innerSL ℝ ν).continuous.comp (continuous_id.sub continuous_const)
    have hle : ℓ z ≤ C₄ * ℓ x₀ := le_of_tendsto (hcont.continuousAt.tendsto.comp hsz_lim)
      (Eventually.of_forall fun k ↦ hopen (sz k) (hsz_mem k))
    exact hle.trans (by
      have := mul_le_mul_of_nonneg_left hℓx₀_le hC₄_pos.le
      linarith only [this, (show C₄ * (C₆ * d₀) = C₄ * C₆ * d₀ by ring)])
  exact ⟨hseg_S₀, hρt_S₀_le, hℓx₀_le, hℓ_S₀_le⟩

private lemma exhaustion_slab_height_bound {n : ℕ} (hn_pos : 0 < n)
    {Ω Ω_t : Set (EuclideanSpace ℝ (Fin n))} {ρ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c_ρ g_max R_ρ t r₁ C₄ C₆ h₀ : ℝ} {x₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hc_ρ : 0 < c_ρ) (hg_max : 0 < g_max) (ht_pos : 0 < t)
    (hC₄_pos : 0 < C₄) (hC₆_pos : 0 < C₆) (hr₁_pos : 0 < r₁) (hh₀_pos : 0 < h₀)
    (hΩt_sub : Ω_t ⊆ Ω) (hcl_sub_Ω : closure Ω_t ⊆ Ω)
    (hx₀ : x₀ ∈ Ω_t) (hp₀_fr : p₀ ∈ frontier Ω_t)
    (hρ_bd_cl : ∀ x ∈ closure Ω, ρ x ≤ 0 ∧ -ρ x ≤ R_ρ)
    (hquad_ρ : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω,
      ρ a + ⟪∇ ρ a, b - a⟫_ℝ + (c_ρ / 2) * ‖b - a‖ ^ 2 ≤ ρ b)
    (hcl_le : ∀ x ∈ closure Ω_t, ρ x + t ≤ 0)
    (hΩt_neg : ρ x₀ + t < 0)
    (hp₀_ρ : ρ p₀ + t = 0 ∧ 0 < ‖∇ ρ p₀‖ ∧ ‖∇ ρ p₀‖ ≤ g_max)
    (hρt_le_gℓ : ∀ z ∈ closure Ω_t,
      0 ≤ -(ρ z + t) ∧ -(ρ z + t) ≤ g_max * ⟪-(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀), z - p₀⟫_ℝ)
    (hℓ_S₀_le : ∀ z ∈ closure (TauCeti.convexSection Ω_t u x₀
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀),
      ⟪-(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀), z - p₀⟫_ℝ ≤ C₄ * C₆ * (-(ρ x₀ + t)))
    {A : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : LinearMap.det A.toLinearMap = 1)
    (hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
      mongeAmpereSectionMap x₀ (h₀ / 2) A ⁻¹'
        TauCeti.convexSection Ω_t u x₀
          (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / 2)) :
    let K_r : ℝ := 2 * C₄ * C₆
    let C_rad : ℝ := Real.sqrt (2 * g_max / c_ρ)
    let C_slab : ℝ := K_r * (2 * C_rad * Real.sqrt K_r) ^ (n - 1)
    let V_r₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁)
    let C_pow : ℝ := (C_slab / V_r₁) ^ (2 / (n : ℝ))
    h₀ ≤ 2 * C_pow * R_ρ ^ (1 / (n : ℝ)) * (-(ρ x₀ + t)) := by
  intro K_r C_rad C_slab V_r₁ C_pow
  set S₀ := TauCeti.convexSection Ω_t u x₀
    (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
  set S_half := TauCeti.convexSection Ω_t u x₀
    (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / 2)
  have hS₀_sub : S₀ ⊆ Ω_t := TauCeti.convexSection_subset
  set d₀ : ℝ := -(ρ x₀ + t)
  have hd₀_pos : 0 < d₀ := neg_pos.mpr hΩt_neg
  set ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
  have hgp₀_pos : 0 < ‖∇ ρ p₀‖ := hp₀_ρ.2.1
  have hν_unit : ‖ν‖ = 1 := by
    simp only [ν, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgp₀_pos.le)]
    exact inv_mul_cancel₀ hgp₀_pos.ne'
  have hKr_pos : 0 < K_r := by positivity
  have hCrad_pos : 0 < C_rad := Real.sqrt_pos.mpr (by positivity)
  have hCslab_pos : 0 < C_slab := by positivity
  have hVr₁_pos : 0 < V_r₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr₁_pos).ne' measure_ball_lt_top.ne
  have hCpow_pos : 0 < C_pow := Real.rpow_pos_of_pos (div_pos hCslab_pos hVr₁_pos) _
  have hvol_lo : ENNReal.ofReal ((Real.sqrt (h₀ / 2)) ^ n) *
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ≤ volume S_half :=
    volume_ge_of_ball_subset_preimage_sectionMap (half_pos hh₀_pos) hdetA hball₁
  set r_s : ℝ := K_r * d₀
  have hrs_pos : 0 < r_s := mul_pos hKr_pos hd₀_pos
  set R_s : ℝ := C_rad * Real.sqrt r_s
  have hRs_nn : 0 ≤ R_s := by positivity
  have hhalf_sub_slab : S_half ⊆
      {z : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪ν, z - p₀⟫_ℝ ∧ ⟪ν, z - p₀⟫_ℝ < r_s ∧
        ‖z - p₀‖ ≤ R_s} := fun z hz ↦ by
    have hz_S₀ : z ∈ S₀ := by
      have hmem := TauCeti.mem_convexSection_iff.mp hz
      exact TauCeti.mem_convexSection_iff.mpr ⟨hmem.1, by linarith only [hmem.2, hh₀_pos]⟩
    have hz_clt : z ∈ closure Ω_t := subset_closure (hS₀_sub hz_S₀)
    have hℓ_nn : 0 ≤ ℓ z :=
      nonneg_of_mul_nonneg_right ((hρt_le_gℓ z hz_clt).1.trans (hρt_le_gℓ z hz_clt).2) hg_max
    have hℓ_lt : ℓ z < r_s := by
      have hle := hℓ_S₀_le z (subset_closure hz_S₀)
      have hpos_m : 0 < C₄ * C₆ * d₀ := by positivity
      have heq : r_s = 2 * (C₄ * C₆ * d₀) := by simp only [r_s, K_r]; ring
      linarith only [hle, hpos_m, heq]
    have hnorm_le : ‖z - p₀‖ ≤ R_s := by
      have hq := hquad_ρ p₀ (subset_closure (hcl_sub_Ω (frontier_subset_closure hp₀_fr)))
        z (subset_closure (hΩt_sub (hS₀_sub hz_S₀)))
      have hρp₀_eq : ρ p₀ = -t := by linarith only [hp₀_ρ.1]
      have hρz_le : ρ z ≤ -t := by linarith only [hcl_le z hz_clt]
      have hℓ_eq : ‖∇ ρ p₀‖ * ℓ z = -⟪∇ ρ p₀, z - p₀⟫_ℝ := by
        simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hgp₀_pos.ne', one_mul]
      have hbd1 : (c_ρ / 2) * ‖z - p₀‖ ^ 2 ≤ g_max * r_s := by
        have hm1 : ‖∇ ρ p₀‖ * ℓ z ≤ g_max * ℓ z :=
          mul_le_mul_of_nonneg_right hp₀_ρ.2.2 hℓ_nn
        have hm2 : g_max * ℓ z ≤ g_max * r_s :=
          mul_le_mul_of_nonneg_left hℓ_lt.le hg_max.le
        linarith only [hq, hρp₀_eq, hρz_le, hℓ_eq, hm1, hm2]
      have hsq : ‖z - p₀‖ ^ 2 ≤ (2 * g_max / c_ρ) * r_s := by
        have hm := mul_le_mul_of_nonneg_left hbd1 (show 0 ≤ 2 / c_ρ by positivity)
        rwa [show 2 / c_ρ * (c_ρ / 2 * ‖z - p₀‖ ^ 2) = ‖z - p₀‖ ^ 2 by field_simp [hc_ρ.ne'],
          show 2 / c_ρ * (g_max * r_s) = (2 * g_max / c_ρ) * r_s by
            field_simp [hc_ρ.ne']] at hm
      rw [← Real.sqrt_sq (norm_nonneg (z - p₀))]
      calc Real.sqrt (‖z - p₀‖ ^ 2)
          ≤ Real.sqrt ((2 * g_max / c_ρ) * r_s) := Real.sqrt_le_sqrt hsq
        _ = R_s := by simp only [R_s, C_rad]; rw [Real.sqrt_mul (by positivity)]
    exact ⟨hℓ_nn, hℓ_lt, hnorm_le⟩
  have hvol_hi : volume S_half ≤ ENNReal.ofReal (r_s * (2 * R_s) ^ (n - 1)) :=
    (measure_mono hhalf_sub_slab).trans (volume_slab_le hn_pos p₀ ν hν_unit hrs_pos hRs_nn)
  have hvol_chain : ENNReal.ofReal ((Real.sqrt (h₀ / 2)) ^ n) *
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ≤
      ENNReal.ofReal (r_s * (2 * R_s) ^ (n - 1)) := hvol_lo.trans hvol_hi
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_chain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hrhs_eq : r_s * (2 * R_s) ^ (n - 1) = C_slab * d₀ ^ (((n : ℝ) + 1) / 2) := by
    have hsqrt_rs : Real.sqrt r_s = Real.sqrt K_r * Real.sqrt d₀ :=
      Real.sqrt_mul hKr_pos.le d₀
    have hpow_d : d₀ * (Real.sqrt d₀) ^ (n - 1) = d₀ ^ (((n : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d₀ ^ (1 / 2 : ℝ)) (n - 1),
        ← Real.rpow_mul hd₀_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one d₀]
      rw [← Real.rpow_add hd₀_pos]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    simp only [R_s, C_slab, hsqrt_rs]
    calc r_s * (2 * (C_rad * (Real.sqrt K_r * Real.sqrt d₀))) ^ (n - 1)
        = (K_r * d₀) * ((2 * C_rad * Real.sqrt K_r) * Real.sqrt d₀) ^ (n - 1) := by
            simp only [r_s]; ring
      _ = (K_r * (2 * C_rad * Real.sqrt K_r) ^ (n - 1)) * (d₀ * (Real.sqrt d₀) ^ (n - 1)) := by
            rw [mul_pow]; ring
      _ = (K_r * (2 * C_rad * Real.sqrt K_r) ^ (n - 1)) * d₀ ^ (((n : ℝ) + 1) / 2) := by
            rw [hpow_d]
  rw [hrhs_eq] at hreal
  have hlhs_eq : (Real.sqrt (h₀ / 2)) ^ n = (h₀ / 2) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hlhs_eq] at hreal
  have hdiv : (h₀ / 2) ^ ((n : ℝ) / 2) ≤ (C_slab / V_r₁) * d₀ ^ (((n : ℝ) + 1) / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hVr₁_pos]
    change V_r₁ * (h₀ / 2) ^ ((n : ℝ) / 2) ≤ C_slab * d₀ ^ (((n : ℝ) + 1) / 2)
    rw [mul_comm]; exact hreal
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity)
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [← Real.rpow_mul (by positivity),
    show (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 by field_simp [hn_r_pos.ne'],
    Real.rpow_one, Real.mul_rpow (div_nonneg hCslab_pos.le hVr₁_pos.le) (by positivity),
    ← Real.rpow_mul hd₀_pos.le,
    show ((n : ℝ) + 1) / 2 * (2 / (n : ℝ)) = 1 + 1 / (n : ℝ) by field_simp [hn_r_pos.ne'],
    Real.rpow_add hd₀_pos, Real.rpow_one] at hrpow
  have hd₀_le_R : d₀ ≤ R_ρ := by
    have hbd := (hρ_bd_cl x₀ (subset_closure (hΩt_sub hx₀))).2
    simp only [d₀]; linarith only [hbd, ht_pos]
  have hd_rpow : d₀ ^ (1 / (n : ℝ)) ≤ R_ρ ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow hd₀_pos.le hd₀_le_R (by positivity)
  have hhalf_le : h₀ / 2 ≤ C_pow * (d₀ * R_ρ ^ (1 / (n : ℝ))) :=
    hrpow.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_rpow hd₀_pos.le)
      hCpow_pos.le)
  linarith only [hhalf_le]

private lemma exhaustion_section_ray_point {n : ℕ}
    {Ω_t U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ p₀ ν : EuclideanSpace ℝ (Fin n)} {h₀ τ : ℝ}
    (hΩt_open : IsOpen Ω_t) (hclU : closure Ω_t ⊆ U) (hu_cd : ContDiffOn ℝ 2 u U)
    (hx₀ : x₀ ∈ Ω_t) (hp₀_fr : p₀ ∈ frontier Ω_t)
    (hh₀_pos : 0 < h₀) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hh₀_eq : u p₀ - (u x₀ + ⟪∇ u x₀, p₀ - x₀⟫_ℝ) = h₀)
    (hut_conv_cl : ConvexOn ℝ (closure Ω_t) (fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)))
    (hseg_Ωt : ∀ s_c ∈ Ico (0 : ℝ) 1, (1 - s_c) • x₀ + s_c • p₀ ∈ Ω_t)
    (hsub_cl : closure (TauCeti.convexSection Ω_t u x₀
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) ((1 - τ) * h₀)) ⊆ Ω_t)
    (hℓx₀_nn : 0 ≤ ⟪ν, x₀ - p₀⟫_ℝ) :
    let Sτ := TauCeti.convexSection Ω_t u x₀
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) ((1 - τ) * h₀)
    closure Sτ ⊆ Ω_t ∧ ∃ qτ ∈ frontier Sτ, ⟪ν, qτ - p₀⟫_ℝ ≤ τ * ⟪ν, x₀ - p₀⟫_ℝ := by
  intro Sτ
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
  have h1mτ_pos : 0 < 1 - τ := by linarith only [hτ.2]
  refine ⟨hsub_cl, ?_⟩
  have hSτ_open : IsOpen Sτ :=
    TauCeti.isOpen_convexSection hΩt_open (hu_cd.continuousOn.mono (subset_closure.trans hclU))
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)).continuous_of_finiteDimensional
  set ray : ℝ → EuclideanSpace ℝ (Fin n) := fun s_c ↦ (1 - s_c) • x₀ + s_c • p₀
  set A_s : Set ℝ := {s_c ∈ Icc (0 : ℝ) 1 | ray s_c ∈ Sτ}
  have hA_ne : A_s.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩,
    TauCeti.mem_convexSection_iff.mpr ⟨by simpa [ray] using hx₀, by
      simpa [ray] using mul_pos h1mτ_pos hh₀_pos⟩⟩
  have hA_bdd : BddAbove A_s := ⟨1, fun _ hs ↦ hs.1.2⟩
  set sτ : ℝ := sSup A_s
  have hsτ_ge : 1 - τ ≤ sτ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set s' : ℝ := max 0 (1 - τ - ε / 2)
    have hs'_lt : s' < 1 - τ := max_lt h1mτ_pos (by linarith only [hε])
    have hs'_memΩ : ray s' ∈ Ω_t :=
      hseg_Ωt s' ⟨le_max_left _ _, hs'_lt.trans (by linarith only [hτ.1])⟩
    have hcv := hut_conv_cl.2 (subset_closure hx₀) (frontier_subset_closure hp₀_fr)
      (show (0 : ℝ) ≤ 1 - s' by linarith only [hs'_lt, hτ.1])
      (show (0 : ℝ) ≤ s' from le_max_left _ _) (by ring)
    have hut0 : ut x₀ = 0 := by simp [ut]
    have hutp : ut p₀ = h₀ := hh₀_eq
    rw [hut0, hutp, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
    have hs'_in : s' ∈ A_s := by
      refine ⟨⟨le_max_left _ _, (hs'_lt.trans (by linarith only [hτ.1])).le⟩,
        TauCeti.mem_convexSection_iff.mpr ⟨hs'_memΩ, ?_⟩⟩
      have hlt : ut (ray s') < (1 - τ) * h₀ :=
        lt_of_le_of_lt hcv (by nlinarith only [hs'_lt, hh₀_pos])
      simp only [innerₗ_apply_apply, ut] at hlt ⊢
      linarith only [hlt]
    have hle := le_csSup hA_bdd hs'_in
    have hgt : 1 - τ < s' + ε := by linarith only [le_max_right (0 : ℝ) (1 - τ - ε / 2), hε]
    linarith only [hle, hgt]
  have hsτ_le1 : sτ ≤ 1 := csSup_le hA_ne fun _ hs ↦ hs.1.2
  have hsτ_fr : ray sτ ∈ frontier Sτ := by
    have hcont_ray : Continuous ray := by simp only [ray]; fun_prop
    have hcl : ray sτ ∈ closure Sτ := by
      have hmem_clA : sτ ∈ closure A_s := csSup_mem_closure hA_ne hA_bdd
      have himg : ray '' A_s ⊆ Sτ := by rintro _ ⟨s_c, hs, rfl⟩; exact hs.2
      exact closure_mono himg ((image_closure_subset_closure_image hcont_ray) ⟨sτ, hmem_clA, rfl⟩)
    have hnot : ray sτ ∉ Sτ := by
      intro hmem
      have hsτ_lt1 : sτ < 1 := by
        rcases eq_or_lt_of_le hsτ_le1 with h1 | hlt
        · rw [h1] at hmem
          have hp₀_in : p₀ ∈ Ω_t := by
            have := TauCeti.convexSection_subset hmem
            simpa [ray] using this
          exact (hp₀_fr.2 (hΩt_open.interior_eq.symm ▸ hp₀_in)).elim
        · exact hlt
      obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp (hSτ_open.preimage hcont_ray) sτ hmem
      set s_next := min 1 (sτ + δ' / 2)
      have hs_next_in : s_next ∈ A_s := by
        refine ⟨⟨le_min (by norm_num) (by linarith only [hsτ_ge, h1mτ_pos, hδ']),
            min_le_left _ _⟩, hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hsn_le : s_next ≤ sτ + δ' / 2 := min_le_right _ _
        have hsn_gt : sτ < s_next := lt_min hsτ_lt1 (by linarith only [hδ'])
        exact ⟨by linarith only [hsn_gt, hδ'], by linarith only [hsn_le, hδ']⟩
      have hle := le_csSup hA_bdd hs_next_in
      have hlt_next : sτ < s_next := lt_min hsτ_lt1 (by linarith only [hδ'])
      linarith only [hle, hlt_next]
    exact ⟨hcl, by rwa [hSτ_open.interior_eq]⟩
  refine ⟨ray sτ, hsτ_fr, ?_⟩
  have hℓ_ray : ℓ (ray sτ) = (1 - sτ) * ℓ x₀ := by
    have hsub : ray sτ - p₀ = (1 - sτ) • (x₀ - p₀) := by
      simp only [ray, sub_smul, one_smul, smul_sub]; abel
    simp only [ℓ, hsub, real_inner_smul_right]
  change ℓ (ray sτ) ≤ τ * ℓ x₀
  rw [hℓ_ray]
  exact mul_le_mul_of_nonneg_right (by linarith only [hsτ_ge]) hℓx₀_nn

/-- **Uniform exhaustion subdomain geometry**: on a bounded uniformly convex `C³` domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), there exist a defining function `ρ` on an open neighborhood `W ⊇ closure Ω`,
a threshold `t₀ > 0`, and uniform constants depending only on `Ω`, `lam`, and `Lam` such that
every sublevel exhaustion subdomain `Ω_t = {x ∈ Ω | ρ x < -t}` (`0 < t < t₀`) satisfies uniform
section balancing, inward-normal linear bounds, slab-volume section height bounds, and interior
frontier section ray bounds for every `C²` potential with positive-definite Hessian and determinant
in `[lam, Lam]`. -/
theorem exists_exhaustion_subdomain_geometry {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
      (c_ρ C_ρ g_min g_max c_d R_ρ t₀ C_bal C_nrm C_h : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 3 ρ W ∧
      0 < c_ρ ∧ 0 < C_ρ ∧ 0 < g_min ∧ g_min ≤ g_max ∧
      0 < c_d ∧ 1 ≤ R_ρ ∧ 0 < t₀ ∧ 1 ≤ C_bal ∧ 0 < C_nrm ∧ 0 < C_h ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ closure Ω, ρ x ≤ 0 ∧ -ρ x ≤ R_ρ) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ g_min ≤ ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ g_max) ∧
      (∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ g_max ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ) ∧
      (∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) ∧
      (∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
        ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x) ∧
      (∀ x ∈ closure Ω,
        c_d * infDist x (frontier Ω) ≤ -ρ x ∧ -ρ x ≤ g_max * infDist x (frontier Ω)) ∧
      (∀ t ∈ Ioo (0 : ℝ) t₀,
        let Ω_t : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | ρ x < -t}
        let ρ_t : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ x + t
        IsOpen Ω_t ∧ Bornology.IsBounded Ω_t ∧ Convex ℝ Ω_t ∧ Ω_t.Nonempty ∧
        closure Ω_t ⊆ Ω ∧
        (∀ x ∈ closure Ω_t, ρ_t x ≤ 0) ∧
        (∀ x ∈ Ω_t, ρ_t x < 0) ∧
        (∀ x ∈ frontier Ω_t, ρ_t x = 0 ∧ g_min / 2 ≤ ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ g_max) ∧
        (∀ {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ},
          IsOpen U → closure Ω_t ⊆ U → ContDiffOn ℝ 2 u U →
          (∀ x ∈ U, (mongeAmpereHessian u x).PosDef) →
          (∀ x ∈ Ω_t, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
          ∀ x₀ ∈ Ω_t,
            let ut : EuclideanSpace ℝ (Fin n) → ℝ :=
              fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
            let h₀ : ℝ := sInf (ut '' frontier Ω_t)
            let S₀ := TauCeti.convexSection Ω_t u x₀
              (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
            0 < h₀ ∧ h₀ ≤ C_h * (-ρ_t x₀) ∧
            ∃ p₀ ∈ frontier Ω_t, ut p₀ = h₀ ∧ (∀ z ∈ frontier Ω_t, h₀ ≤ ut z) ∧
              let ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
              let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
              (∀ z ∈ closure Ω_t, 0 ≤ -ρ_t z ∧ -ρ_t z ≤ g_max * ℓ z) ∧
              (∀ z ∈ closure S₀, -ρ_t z ≤ C_bal * (-ρ_t x₀)) ∧
              (∀ z ∈ closure S₀, ℓ z ≤ C_bal * C_nrm * (-ρ_t x₀)) ∧
              ℓ x₀ ≤ C_nrm * (-ρ_t x₀) ∧
              (∀ τ ∈ Ioo (0 : ℝ) 1,
                let Sτ := TauCeti.convexSection Ω_t u x₀
                  (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) ((1 - τ) * h₀)
                closure Sτ ⊆ Ω_t ∧ ∃ qτ ∈ frontier Sτ, ℓ qτ ≤ τ * ℓ x₀))) := by
  have hn_pos : 0 < n := by omega
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, c_d, -, -, hWo, hclW, hρ3,
    hc_ρ, hC_ρ, hg_min, hg_min_le, hc_d, -, -, hmem_ρ, hρ_le0, hfr_ρ, hgrad_ρ,
    hhess_ρ, hquad_ρ, hdist_ρ, -⟩ :=
    exists_uniformlyConvex_domain_geometry hΩ
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hg_max : 0 < g_max := hg_min.trans_le hg_min_le
  have hρ_cont_cl : ContinuousOn ρ (closure Ω) := hρ2.continuousOn.mono hclW
  obtain ⟨R₀, hR₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hρ_cont_cl
  set R_ρ : ℝ := max 1 R₀
  have hR_ρ_ge1 : 1 ≤ R_ρ := le_max_left _ _
  have hR_ρ_pos : 0 < R_ρ := by linarith only [hR_ρ_ge1]
  have hρ_bd_cl : ∀ x ∈ closure Ω, ρ x ≤ 0 ∧ -ρ x ≤ R_ρ := fun x hx ↦ by
    refine ⟨hρ_le0 x hx, ?_⟩
    have h1 := hR₀ x hx
    rw [Real.norm_eq_abs] at h1
    exact (neg_le_abs (ρ x)).trans (h1.trans (le_max_right _ _))
  -- Convexity of `ρ` on `closure Ω`.
  have hρ_lin : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ρ a + ⟪∇ ρ a, b - a⟫_ℝ ≤ ρ b := fun a ha b hb ↦ by
    have hq := hquad_ρ a ha b hb
    have hnn : 0 ≤ (c_ρ / 2) * ‖b - a‖ ^ 2 := by positivity
    linarith only [hq, hnn]
  have hρ_conv : ConvexOn ℝ (closure Ω) ρ := by
    refine ⟨hΩ.convex.closure, fun a ha b hb s t hs ht hst ↦ ?_⟩
    set z := s • a + t • b
    have hz : z ∈ closure Ω := hΩ.convex.closure ha hb hs ht hst
    have h1 := hρ_lin z hz a ha
    have h2 := hρ_lin z hz b hb
    have hlin : s • (a - z) + t • (b - z) = 0 := by
      have ha' : a - z = t • (a - b) := by
        calc a - (s • a + t • b) = (s + t) • a - (s • a + t • b) := by rw [hst, one_smul]
          _ = t • (a - b) := by rw [add_smul, smul_sub]; abel
      have hb' : b - z = -(s • (a - b)) := by
        calc b - (s • a + t • b) = (s + t) • b - (s • a + t • b) := by rw [hst, one_smul]
          _ = -(s • (a - b)) := by rw [add_smul, smul_sub]; abel
      rw [ha', hb', smul_neg, smul_smul, smul_smul, mul_comm s t, add_neg_cancel]
    have hin : s * ⟪∇ ρ z, a - z⟫_ℝ + t * ⟪∇ ρ z, b - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
        inner_zero_right]
    simp only [smul_eq_mul]
    have hsum : s * ρ z + t * ρ z = ρ z := by rw [← add_mul, hst, one_mul]
    have hm1 := mul_le_mul_of_nonneg_left h1 hs
    have hm2 := mul_le_mul_of_nonneg_left h2 ht
    linarith only [hm1, hm2, hin, hsum]
  -- Pick `t₀ > 0` so `Ω_t` is nonempty and `‖∇ ρ‖ ≥ g_min / 2` on `{z ∈ closure Ω | -t₀ ≤ ρ z}`.
  obtain ⟨x_in, hx_in⟩ := hΩ.nonempty
  have hxin_neg : ρ x_in < 0 := (hmem_ρ x_in (hclW (subset_closure hx_in))).mp hx_in
  have hgrad_cont : ContinuousOn (fun z ↦ ‖∇ ρ z‖) (closure Ω) := by
    have hfd := hρ2.fderiv_of_isOpen hWo (m := 1) (by norm_num)
    have hgcd : ContDiffOn ℝ 1 (∇ ρ) W := by
      have heq : ∇ ρ =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ ρ :=
        funext fun _ ↦ rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
        hfd
    exact (hgcd.continuousOn.mono hclW).norm
  set K_sm : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ closure Ω | ‖∇ ρ z‖ ≤ g_min / 2}
  have hK_cl : IsClosed K_sm :=
    hgrad_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hK_comp : IsCompact K_sm :=
    hΩ.isCompact_closure.of_isClosed_subset hK_cl fun _ hz ↦ hz.1
  have hK_sub_Ω : K_sm ⊆ Ω := fun z hz ↦ by
    by_contra hnot
    have hfr : z ∈ frontier Ω := hΩ.isOpen.frontier_eq.symm ▸ ⟨hz.1, hnot⟩
    linarith only [(hfr_ρ z hfr).2.1, hz.2, hg_min]
  have hex_t₀ : ∃ t₀ : ℝ, 0 < t₀ ∧ ρ x_in < -t₀ ∧
      ∀ z ∈ closure Ω, -t₀ ≤ ρ z → g_min / 2 ≤ ‖∇ ρ z‖ := by
    by_cases hKne : K_sm.Nonempty
    · obtain ⟨z_m, hz_m, hz_max⟩ := hK_comp.exists_isMaxOn hKne
        (hρ_cont_cl.mono fun _ hz ↦ hz.1)
      have hzm_neg : ρ z_m < 0 :=
        (hmem_ρ z_m (hclW (subset_closure (hK_sub_Ω hz_m)))).mp (hK_sub_Ω hz_m)
      set t₀ : ℝ := min (-ρ x_in / 2) (-ρ z_m / 2)
      have ht₀_pos : 0 < t₀ := lt_min (by linarith only [hxin_neg]) (by linarith only [hzm_neg])
      refine ⟨t₀, ht₀_pos, by
        simp only [t₀]; linarith only [min_le_left (-ρ x_in / 2) (-ρ z_m / 2), hxin_neg], ?_⟩
      intro z hz hρz
      by_contra hlt
      push Not at hlt
      have hzK : z ∈ K_sm := ⟨hz, hlt.le⟩
      have hle : ρ z ≤ ρ z_m := hz_max hzK
      have hm := min_le_right (-ρ x_in / 2) (-ρ z_m / 2)
      simp only [t₀] at hρz
      linarith only [hρz, hle, hm, hzm_neg]
    · set t₀ : ℝ := -ρ x_in / 2
      have ht₀_pos : 0 < t₀ := by simp only [t₀]; linarith only [hxin_neg]
      refine ⟨t₀, ht₀_pos, by simp only [t₀]; linarith only [hxin_neg], fun z hz _ ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      exact hKne ⟨z, hz, hlt.le⟩
  obtain ⟨t₀, ht₀_pos, hxin_lt, hgrad_near⟩ := hex_t₀
  -- Balancing and normalization constants (independent of `t` and `φ_u`).
  obtain ⟨C_eng, hC_eng⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume
      (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨r₁, _r₂, hr₁_pos, -, hnorm⟩ := mongeAmpere_interior_section_normalize hn_pos hlam hlamLam
  set V_r₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁)
  have hVr₁_pos : 0 < V_r₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr₁_pos).ne' measure_ball_lt_top.ne
  set t_bal : ℝ := lam / (2 * ((C_eng : ℝ) + 1) * Lam)
  have htbal_pos : 0 < t_bal := by positivity
  set C₄ : ℝ := (1 + t_bal) / t_bal
  have hC₄_ge1 : 1 ≤ C₄ := by
    simp only [C₄]; rw [one_le_div htbal_pos]; linarith only [htbal_pos]
  have hC₄_pos : 0 < C₄ := by linarith only [hC₄_ge1]
  set C₆ : ℝ := (1 + (C_ρ / 2) * (8 * C₄ / c_ρ)) / (g_min / 2)
  have hC₆_pos : 0 < C₆ := by positivity
  -- Slab-vs-John height constant `C_h`.
  set K_r : ℝ := 2 * C₄ * C₆
  have hKr_pos : 0 < K_r := by positivity
  set C_rad : ℝ := Real.sqrt (2 * g_max / c_ρ)
  have hCrad_pos : 0 < C_rad := Real.sqrt_pos.mpr (by positivity)
  set C_slab : ℝ := K_r * (2 * C_rad * Real.sqrt K_r) ^ (n - 1)
  have hCslab_pos : 0 < C_slab := by positivity
  set C_pow : ℝ := (C_slab / V_r₁) ^ (2 / (n : ℝ))
  have hCpow_pos : 0 < C_pow := Real.rpow_pos_of_pos (div_pos hCslab_pos hVr₁_pos) _
  set C_h : ℝ := 2 * C_pow * R_ρ ^ (1 / (n : ℝ))
  have hCh_pos : 0 < C_h := by positivity
  refine ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, c_d, R_ρ, t₀, C₄, C₆, C_h,
    hWo, hclW, hρ3, hc_ρ, hC_ρ, hg_min, hg_min_le, hc_d, hR_ρ_ge1, ht₀_pos, hC₄_ge1, hC₆_pos,
    hCh_pos, hmem_ρ, hρ_bd_cl, hfr_ρ, hgrad_ρ, hhess_ρ, hquad_ρ, hdist_ρ, ?_⟩
  intro t ht
  set Ω_t : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | ρ x < -t}
  set ρ_t : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ x + t
  have hΩt_sub : Ω_t ⊆ Ω := fun _ hx ↦ hx.1
  have hΩt_open : IsOpen Ω_t :=
    (hρ2.continuousOn.mono (subset_closure.trans hclW)).isOpen_inter_preimage hΩ.isOpen isOpen_Iio
  have hΩt_bdd : Bornology.IsBounded Ω_t := hΩ.isBounded.subset hΩt_sub
  have hΩt_conv : Convex ℝ Ω_t := by
    intro a ha b hb c d hc hd hcd
    refine ⟨hΩ.convex ha.1 hb.1 hc hd hcd, ?_⟩
    have hcv := hρ_conv.2 (subset_closure ha.1) (subset_closure hb.1) hc hd hcd
    simp only [smul_eq_mul] at hcv
    rcases eq_or_lt_of_le hc with rfl | hc'
    · have hd1 : d = 1 := by linarith only [hcd]
      subst hd1; rw [zero_mul, zero_add, one_mul] at hcv; linarith only [hcv, hb.2]
    · have h1 : c * ρ a < c * (-t) := mul_lt_mul_of_pos_left ha.2 hc'
      have h2 : d * ρ b ≤ d * (-t) := mul_le_mul_of_nonneg_left hb.2.le hd
      have heq : c * (-t) + d * (-t) = -t := by rw [← add_mul, hcd, one_mul]
      linarith only [hcv, h1, h2, heq]
  have hΩt_ne : Ω_t.Nonempty := ⟨x_in, hx_in, by linarith only [hxin_lt, ht.2]⟩
  have hcl_le : ∀ x ∈ closure Ω_t, ρ_t x ≤ 0 := fun x hx ↦ by
    have hsub : closure Ω_t ⊆ closure Ω := closure_mono hΩt_sub
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    have hcont : ContinuousAt ρ x := hρ2.continuousOn.continuousAt (hWo.mem_nhds (hclW (hsub hx)))
    have hle : ρ x ≤ -t := le_of_tendsto (hcont.tendsto.comp hlim)
      (Eventually.of_forall fun k ↦ (hseq k).2.le)
    simp only [ρ_t]; linarith only [hle]
  have hcl_sub_Ω : closure Ω_t ⊆ Ω := fun x hx ↦ by
    have hmemW : x ∈ W := hclW (closure_mono hΩt_sub hx)
    rw [hmem_ρ x hmemW]
    have := hcl_le x hx
    simp only [ρ_t] at this
    linarith only [this, ht.1]
  have hΩt_neg : ∀ x ∈ Ω_t, ρ_t x < 0 := fun x hx ↦ by simp only [ρ_t]; linarith only [hx.2]
  have hfr_props : ∀ x ∈ frontier Ω_t, ρ_t x = 0 ∧ g_min / 2 ≤ ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ g_max := by
    intro x hx
    have hx_cl : x ∈ closure Ω_t := hx.1
    have hx_Ω : x ∈ Ω := hcl_sub_Ω hx_cl
    have hx_not : x ∉ Ω_t := (hΩt_open.frontier_eq.symm ▸ hx).2
    have hρt_eq : ρ_t x = 0 := by
      refine le_antisymm (hcl_le x hx_cl) ?_
      by_contra hlt
      push Not at hlt
      simp only [ρ_t] at hlt
      exact hx_not ⟨hx_Ω, by linarith only [hlt]⟩
    have hρ_eq : ρ x = -t := by simp only [ρ_t] at hρt_eq; linarith only [hρt_eq]
    have hge : g_min / 2 ≤ ‖∇ ρ x‖ :=
      hgrad_near x (subset_closure hx_Ω) (by linarith only [hρ_eq, ht.2])
    exact ⟨hρt_eq, hge, (hgrad_ρ x (subset_closure hx_Ω)).1⟩
  refine ⟨hΩt_open, hΩt_bdd, hΩt_conv, hΩt_ne, hcl_sub_Ω, hcl_le, hΩt_neg, hfr_props, ?_⟩
  intro U u hUo hclU hu_cd hu_pd hdet x₀ hx₀
  classical
  have hu_conv_Ωt : ConvexOn ℝ Ω_t u :=
    convexOn_of_mongeAmpereHessian_posDef hΩt_open hΩt_conv
      (hu_cd.mono (subset_closure.trans hclU)) fun z hz ↦ hu_pd z (hclU (subset_closure hz))
  have hu_lin_cl : ∀ a ∈ closure Ω_t, ∀ b ∈ closure Ω_t,
      u a + ⟪∇ u a, b - a⟫_ℝ ≤ u b := fun a ha b hb ↦ by
    by_cases hab : b = a
    · subst hab; simp
    · linarith only [strict_tangent_pos_of_posDef hUo hu_cd hu_pd
        ((hΩt_conv.closure.segment_subset ha hb).trans hclU) hab]
  have hu_conv_cl : ConvexOn ℝ (closure Ω_t) u := by
    refine ⟨hΩt_conv.closure, fun a ha b hb s_c t_c hs ht' hst ↦ ?_⟩
    set z := s_c • a + t_c • b
    have hz : z ∈ closure Ω_t := hΩt_conv.closure ha hb hs ht' hst
    have h1 := hu_lin_cl z hz a ha
    have h2 := hu_lin_cl z hz b hb
    have hcomb : s_c • (a - z) + t_c • (b - z) = 0 := by
      simp only [z, smul_sub]
      calc s_c • a - s_c • (s_c • a + t_c • b) + (t_c • b - t_c • (s_c • a + t_c • b))
          = (s_c • a + t_c • b) - (s_c + t_c) • (s_c • a + t_c • b) := by rw [add_smul]; abel
        _ = 0 := by rw [hst, one_smul, sub_self]
    have hlin : s_c * ⟪∇ u z, a - z⟫_ℝ + t_c * ⟪∇ u z, b - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
        inner_zero_right]
    change u z ≤ s_c • u a + t_c • u b
    simp only [smul_eq_mul]
    have hsum : s_c * u z + t_c * u z = u z := by rw [← add_mul, hst, one_mul]
    have hm1 := mul_le_mul_of_nonneg_left h1 hs
    have hm2 := mul_le_mul_of_nonneg_left h2 ht'
    linarith only [hm1, hm2, hlin, hsum]
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
  have hut_cont : ContinuousOn ut (closure Ω_t) :=
    (hu_cd.continuousOn.mono hclU).sub (continuousOn_const.add
      ((innerSL ℝ (∇ u x₀)).continuous.continuousOn.comp
        (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))
  have hfr_ne : (frontier Ω_t).Nonempty := by
    have hv_ne : EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ) ≠ 0 := by
      rw [ne_eq, PiLp.ext_iff]; push Not; exact ⟨⟨0, hn_pos⟩, by simp⟩
    obtain ⟨_, _, hp_fr, _⟩ := exists_ray_mem_frontier hΩt_open hΩt_bdd hΩt_conv hx₀ hv_ne
    exact ⟨_, hp_fr⟩
  have hfr_comp : IsCompact (frontier Ω_t) :=
    hΩt_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨p₀, hp₀_fr, hp₀_min⟩ := hfr_comp.exists_isMinOn hfr_ne
    (hut_cont.mono frontier_subset_closure)
  set h₀ : ℝ := sInf (ut '' frontier Ω_t)
  have hh₀_eq : ut p₀ = h₀ := by
    refine le_antisymm ?_ ?_
    · exact le_csInf (hfr_ne.image ut) fun _ ⟨z, hz, hzu⟩ ↦ hzu ▸ hp₀_min hz
    · exact csInf_le ⟨ut p₀, fun _ ⟨z, hz, hzu⟩ ↦ hzu ▸ hp₀_min hz⟩ ⟨p₀, hp₀_fr, rfl⟩
  have hh₀_le_fr : ∀ z ∈ frontier Ω_t, h₀ ≤ ut z := fun z hz ↦ hh₀_eq ▸ hp₀_min hz
  have hp₀_ne : p₀ ≠ x₀ := fun h ↦ by
    rw [h] at hp₀_fr; exact (hΩt_open.frontier_eq.symm ▸ hp₀_fr).2 hx₀
  have hh₀_pos : 0 < h₀ := by
    rw [← hh₀_eq]
    exact strict_tangent_pos_of_posDef hUo hu_cd hu_pd
      ((hΩt_conv.closure.segment_subset (subset_closure hx₀) (frontier_subset_closure hp₀_fr)).trans
        hclU) hp₀_ne
  set S₀ := TauCeti.convexSection Ω_t u x₀ (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
  have hS₀_open : IsOpen S₀ :=
    TauCeti.isOpen_convexSection hΩt_open (hu_cd.continuousOn.mono (subset_closure.trans hclU))
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)).continuous_of_finiteDimensional
  have hS₀_sub : S₀ ⊆ Ω_t := TauCeti.convexSection_subset
  have hS₀_bdd : Bornology.IsBounded S₀ := hΩt_bdd.subset hS₀_sub
  have hS₀_conv : Convex ℝ S₀ := TauCeti.convex_convexSection hu_conv_Ωt
  have hx₀_S₀ : x₀ ∈ S₀ := TauCeti.mem_convexSection_iff.mpr ⟨hx₀, by simp [hh₀_pos]⟩
  have hut_conv_cl : ConvexOn ℝ (closure Ω_t) ut := by
    refine ⟨hΩt_conv.closure, fun a ha b hb s_c t_c hs ht' hst ↦ ?_⟩
    have hcv := hu_conv_cl.2 ha hb hs ht' hst
    have hsub : (s_c • a + t_c • b) - x₀ = s_c • (a - x₀) + t_c • (b - x₀) := by
      calc (s_c • a + t_c • b) - x₀ = (s_c • a + t_c • b) - (s_c + t_c) • x₀ := by
              rw [hst, one_smul]
        _ = s_c • (a - x₀) + t_c • (b - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [ut, hsub, inner_add_right, real_inner_smul_right, smul_eq_mul] at hcv ⊢
    linear_combination hcv + u x₀ * hst
  have hut_nn : ∀ z ∈ closure Ω_t, 0 ≤ ut z := fun z hz ↦ by
    by_cases hzx : z = x₀
    · simp [ut, hzx]
    · exact (strict_tangent_pos_of_posDef hUo hu_cd hu_pd
        ((hΩt_conv.closure.segment_subset (subset_closure hx₀) hz).trans hclU) hzx).le
  -- `ut z = h₀` on `frontier S₀`, and `closure S_s ⊆ Ω_t` for `0 < s < h₀`.
  have hmax_fr : ∀ z ∈ frontier S₀, ut z = h₀ := fun z hz ↦ by
    have hz_cl : z ∈ closure Ω_t := closure_mono hS₀_sub hz.1
    have hz_le : ut z ≤ h₀ := by
      obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hz.1
      have hcont : ContinuousAt ut z :=
        ((hu_cd.continuousOn.sub (continuousOn_const.add
          ((innerSL ℝ (∇ u x₀)).continuous.continuousOn.comp
            (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))).continuousAt
          (hUo.mem_nhds (hclU hz_cl)))
      refine le_of_tendsto (hcont.tendsto.comp hlim) (Eventually.of_forall fun k ↦ ?_)
      have hmem := (TauCeti.mem_convexSection_iff.mp (hseq k)).2
      simp only [Function.comp_apply, innerₗ_apply_apply, ut] at hmem ⊢
      linarith only [hmem]
    have hz_ge : h₀ ≤ ut z := by
      by_cases hzΩ : z ∈ Ω_t
      · by_contra hlt; push Not at hlt
        have hzS₀ : z ∈ S₀ := TauCeti.mem_convexSection_iff.mpr ⟨hzΩ, by
          simp only [innerₗ_apply_apply, ut] at hlt ⊢; linarith only [hlt]⟩
        exact (hS₀_open.frontier_eq.symm ▸ hz).2 hzS₀
      · exact hh₀_le_fr z (hΩt_open.frontier_eq.symm ▸ ⟨hz_cl, hzΩ⟩)
    exact le_antisymm hz_le hz_ge
  have hsub_cl : ∀ s_h : ℝ, 0 < s_h → s_h < h₀ →
      closure (TauCeti.convexSection Ω_t u x₀
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) s_h) ⊆ Ω_t := fun s_h _ hlt z hz ↦ by
    have hz_cl : z ∈ closure Ω_t := closure_mono TauCeti.convexSection_subset hz
    have hz_le : ut z ≤ s_h := by
      obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hz
      have hcont : ContinuousAt ut z :=
        ((hu_cd.continuousOn.sub (continuousOn_const.add
          ((innerSL ℝ (∇ u x₀)).continuous.continuousOn.comp
            (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))).continuousAt
          (hUo.mem_nhds (hclU hz_cl)))
      refine le_of_tendsto (hcont.tendsto.comp hlim) (Eventually.of_forall fun k ↦ ?_)
      have hmem := (TauCeti.mem_convexSection_iff.mp (hseq k)).2
      simp only [Function.comp_apply, innerₗ_apply_apply, ut] at hmem ⊢
      linarith only [hmem]
    by_contra hnot
    have hfr : z ∈ frontier Ω_t := hΩt_open.frontier_eq.symm ▸ ⟨hz_cl, hnot⟩
    linarith only [hz_le, hh₀_le_fr z hfr, hlt]
  -- Define `ν` and `ℓ` at `p₀ ∈ frontier Ω_t`.
  set ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
  have hp₀_ρ := hfr_props p₀ hp₀_fr
  have hgp₀_pos : 0 < ‖∇ ρ p₀‖ := by linarith only [hp₀_ρ.2.1, hg_min]
  have hν_unit : ‖ν‖ = 1 := by
    simp only [ν, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgp₀_pos.le)]
    exact inv_mul_cancel₀ hgp₀_pos.ne'
  have hρt_le_gℓ : ∀ z ∈ closure Ω_t, 0 ≤ -ρ_t z ∧ -ρ_t z ≤ g_max * ℓ z := fun z hz ↦ by
    refine ⟨neg_nonneg.mpr (hcl_le z hz), ?_⟩
    have hlin := hρ_lin p₀ (subset_closure (hcl_sub_Ω (frontier_subset_closure hp₀_fr)))
      z (subset_closure (hcl_sub_Ω hz))
    have hρp₀_eq : ρ p₀ = -t := by simp only [ρ_t] at hp₀_ρ; linarith only [hp₀_ρ.1]
    have hℓ_eq : ‖∇ ρ p₀‖ * ℓ z = -⟪∇ ρ p₀, z - p₀⟫_ℝ := by
      simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hgp₀_pos.ne', one_mul]
    have h1 : -ρ_t z ≤ -⟪∇ ρ p₀, z - p₀⟫_ℝ := by simp only [ρ_t]; linarith only [hlin, hρp₀_eq]
    have hℓ_nn : 0 ≤ ℓ z :=
      nonneg_of_mul_nonneg_right (by linarith only [hcl_le z hz, h1, hℓ_eq]) hgp₀_pos
    calc -ρ_t z ≤ -⟪∇ ρ p₀, z - p₀⟫_ℝ := h1
      _ = ‖∇ ρ p₀‖ * ℓ z := hℓ_eq.symm
      _ ≤ g_max * ℓ z := mul_le_mul_of_nonneg_right hp₀_ρ.2.2 hℓ_nn
  -- Balancing on `S₀`.
  have hbal : ∀ z ∈ S₀, x₀ + t_bal • (x₀ - z) ∈ S₀ := by
    set v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ut w - h₀
    have hv₀_eq : v₀ = fun w ↦ u w - (⟪∇ u x₀, w⟫_ℝ + (u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h₀)) := by
      ext w; simp only [v₀, ut, inner_sub_right]; ring
    have hv₀_cd : ContDiffOn ℝ 2 v₀ S₀ := by
      rw [hv₀_eq]
      have haff : ContDiff ℝ 2 (fun w ↦ ⟪∇ u x₀, w⟫_ℝ + (u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h₀)) :=
        ((innerSL ℝ (∇ u x₀)).contDiff.of_le le_top).add contDiff_const
      exact (hu_cd.mono (hS₀_sub.trans (subset_closure.trans hclU))).sub haff.contDiffOn
    have hv₀_conv : ConvexOn ℝ S₀ v₀ :=
      (hut_conv_cl.subset (hS₀_sub.trans subset_closure) hS₀_conv).add
        (convexOn_const (-h₀) hS₀_conv)
    have hv₀_c : ContinuousOn v₀ (closure S₀) :=
      (hut_cont.mono (closure_mono hS₀_sub)).sub continuousOn_const
    have hv₀_fr : ∀ z ∈ frontier S₀, v₀ z = 0 := fun z hz ↦ sub_eq_zero.mpr (hmax_fr z hz)
    have hv₀_det : ∀ x ∈ S₀, lam ≤ mongeAmpereDet v₀ x ∧ mongeAmpereDet v₀ x ≤ Lam := fun x hx ↦ by
      rw [hv₀_eq, mongeAmpereDet_sub_affine hUo hu_cd _ _ (hclU (subset_closure (hS₀_sub hx)))]
      exact hdet x (hS₀_sub hx)
    obtain ⟨hMA_lo, hMA_hi⟩ := ln_maMeas_bds_of_det_bds hS₀_open hv₀_cd hv₀_conv
      hlam.le hLam.le hv₀_det
    have hMA_hi_S₀ : TauCeti.mongeAmpereMeasure volume
        (fun w ↦ if w ∈ S₀ then (v₀ w : EReal) else ⊤) S₀ ≤ Lam.toNNReal * volume S₀ := by
      simpa [Measure.restrict_apply_self] using Measure.le_iff'.1 hMA_hi S₀
    have hlt : (C_eng : ℝ) * (Lam.toNNReal : ℝ) * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) *
        t_bal < (lam.toNNReal : ℝ) * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Real.coe_toNNReal Lam hLam.le, Real.coe_toNNReal lam hlam.le]
      have hpow : 0 < h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := pow_pos hh₀_pos _
      have h1 : (C_eng : ℝ) * Lam * t_bal < lam := by
        have hsimp : (C_eng : ℝ) * Lam * t_bal =
            ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * lam := by
          simp only [t_bal]; field_simp [hLam.ne', (show (C_eng : ℝ) + 1 ≠ 0 by positivity)]
        rw [hsimp]
        have hfrac : (C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith only [C_eng.coe_nonneg]
        nlinarith only [hfrac, hlam]
      calc (C_eng : ℝ) * Lam * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t_bal
          = ((C_eng : ℝ) * Lam * t_bal) * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by ring
        _ < lam * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := mul_lt_mul_of_pos_right h1 hpow
    intro z hz
    exact hC_eng S₀ v₀ lam.toNNReal Lam.toNNReal h₀ h₀ hS₀_open hS₀_bdd hv₀_conv hv₀_c hv₀_fr
      (fun w hw ↦ by linarith only [hut_nn w (subset_closure (hS₀_sub hw))])
      hMA_lo hMA_hi_S₀ x₀ hx₀_S₀ hh₀_pos.le (by simp [v₀, ut]) z hz t_bal htbal_pos.le hlt
  obtain ⟨hseg_S₀, hρt_S₀_le, hℓx₀_le, hℓ_S₀_le⟩ :=
    exhaustion_section_balance hc_ρ hC_ρ hg_min hg_max htbal_pos hh₀_pos hΩ.convex hWo hclW hρ2
      hΩt_sub hΩt_open hΩt_conv hcl_sub_Ω hgrad_ρ hquad_ρ hρ_conv hcl_le (hΩt_neg x₀ hx₀) hx₀
      hp₀_fr hp₀_ρ hh₀_eq hut_conv_cl hρt_le_gℓ hbal
  have hh₀_le_Ch : h₀ ≤ C_h * (-ρ_t x₀) := by
    set S_half := TauCeti.convexSection Ω_t u x₀
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / 2)
    have hcl_half : closure S_half ⊆ Ω_t :=
      hsub_cl (h₀ / 2) (half_pos hh₀_pos) (half_lt_self hh₀_pos)
    obtain ⟨A, hdetA, hball₁, -⟩ :=
      hnorm hΩt_open hΩt_bdd hΩt_conv (hu_cd.mono (subset_closure.trans hclU))
        hu_conv_Ωt hdet hx₀ (half_pos hh₀_pos) hcl_half
    exact exhaustion_slab_height_bound hn_pos hc_ρ hg_max ht.1 hC₄_pos hC₆_pos hr₁_pos hh₀_pos
      hΩt_sub hcl_sub_Ω hx₀ hp₀_fr hρ_bd_cl hquad_ρ hcl_le (hΩt_neg x₀ hx₀)
      ⟨hp₀_ρ.1, hgp₀_pos, hp₀_ρ.2.2⟩ hρt_le_gℓ hℓ_S₀_le hdetA hball₁
  have hℓx₀_nn : 0 ≤ ℓ x₀ :=
    nonneg_of_mul_nonneg_right
      ((neg_pos.mpr (hΩt_neg x₀ hx₀)).le.trans (hρt_le_gℓ x₀ (subset_closure hx₀)).2) hg_max
  refine ⟨hh₀_pos, hh₀_le_Ch, p₀, hp₀_fr, hh₀_eq, hh₀_le_fr, hρt_le_gℓ, hρt_S₀_le, hℓ_S₀_le,
    hℓx₀_le, fun τ hτ ↦ ?_⟩
  have h1mτ_pos : 0 < 1 - τ := by linarith only [hτ.2]
  have hlt_h₀ : (1 - τ) * h₀ < h₀ := by nlinarith only [hτ.1, hh₀_pos]
  exact exhaustion_section_ray_point hΩt_open hclU hu_cd hx₀ hp₀_fr hh₀_pos hτ hh₀_eq hut_conv_cl
    (fun s_c hs ↦ hS₀_sub (hseg_S₀ s_c hs))
    (hsub_cl ((1 - τ) * h₀) (mul_pos h1mτ_pos hh₀_pos) hlt_h₀) hℓx₀_nn

end Exhaustion

end PaperLib.PDE
