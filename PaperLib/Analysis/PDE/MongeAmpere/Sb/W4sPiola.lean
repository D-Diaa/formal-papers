/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.Calculus.FDeriv.Hessian.Piola
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# `C³` Piola Integration by Parts for `W^{4,s}` Monge–Ampère Weak Form

Standalone standard Lean axioms `C³` Piola integration-by-parts helper for
`PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sContinuation`, avoiding any import cycle through
`BoundaryRegularity.lean`.
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereCofactor mongeAmpereCofactor_apply mongeAmpereCofactor_def
  mongeAmpereHessian mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

private lemma contDiff_mul_of_tsupport_subset_sb {n : ℕ}
    {G₀ : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀)
    {φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ G₀)
    (hg : ContDiffOn ℝ 1 g G₀) :
    ContDiff ℝ 1 (fun x ↦ φ x * g x) ∧ HasCompactSupport (fun x ↦ φ x * g x) ∧
      tsupport (fun x ↦ φ x * g x) ⊆ tsupport φ := by
  have hts : tsupport (fun x ↦ φ x * g x) ⊆ tsupport φ :=
    closure_mono fun x hx ↦ by
      simp only [Function.mem_support] at hx ⊢
      exact fun h0 ↦ hx (by simp [h0])
  have hsupp : HasCompactSupport (fun x ↦ φ x * g x) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ((subset_tsupport _).trans hts)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, hsupp, hts⟩
  by_cases hx : x ∈ G₀
  · exact hφ.contDiffAt.mul (hg.contDiffAt (hG₀.mem_nhds hx))
  · have hx_not : x ∉ tsupport φ := fun h ↦ hx (hφ_sub h)
    have hev : (fun y ↦ φ y * g y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx_not] with y hy
      have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hφ0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma integrableOn_of_continuousOn_zero_outside_compact_sb {n : ℕ}
    {G₀ K : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀) (hK : IsCompact K) (hKG : K ⊆ G₀)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContinuousOn F G₀)
    (hzero : ∀ x ∉ K, F x = 0) :
    IntegrableOn F G₀ := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ G₀
    · exact hF.continuousAt (hG₀.mem_nhds hx)
    · have hxK : x ∉ K := fun h ↦ hx (hKG h)
      have hev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact hzero y hy
      exact continuousAt_const.congr hev.symm
  have hsupp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hxK; exact hx (hzero x hxK)
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma gradient_eq_zero_of_notMem_tsupport_sb {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport φ) :
    ∇ φ x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

private lemma continuousOn_mongeAmpereHessian_entry_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (i j : Fin n) :
    ContinuousOn (fun x ↦ mongeAmpereHessian u x i j) Ω := fun x hx ↦ by
  have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hc2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x :=
    (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have hcomp : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x :=
    (hc2.clm_apply continuousAt_const).clm_apply continuousAt_const
  simpa only [mongeAmpereHessian_apply] using hcomp.continuousWithinAt

/-- `C³` Piola integration by parts: for `u ∈ C³(Ω)`, `w ∈ C²(G₀)`, and `φ ∈ C¹_c(G₀)`
(`G₀ ⊆ Ω` open), `∫_{G₀} φ tr(cof(D²u) D²w) = -∫_{G₀} ∇φ ⬝ᵥ (cof(D²u) *ᵥ ∇w)`. -/
theorem piola_ibp_c3_sb {n : ℕ}
    {Ω G₀ : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀) (hG₀Ω : G₀ ⊆ Ω)
    {u w φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 3 u Ω) (hw : ContDiffOn ℝ 2 w G₀)
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ G₀) :
    ∫ x in G₀, φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace =
      -∫ x in G₀, WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hu3 : ContDiffOn ℝ 3 u G₀ := hu.mono hG₀Ω
  have hu2 : ContDiffOn ℝ 2 u G₀ := hu3.of_le (by norm_num)
  have hgrad_w : ContDiffOn ℝ 1 (∇ w) G₀ := fun x hx ↦
    ((hw.contDiffAt (hG₀.mem_nhds hx)).gradient_right (m := 1) le_rfl).contDiffWithinAt
  have hu_hess_cd : ∀ i j : Fin n,
      ContDiffOn ℝ 1 (fun x ↦ mongeAmpereHessian u x i j) G₀ := fun i j ↦ fun x hx ↦ by
    have hcd3 : ContDiffAt ℝ 3 u x := hu3.contDiffAt (hG₀.mem_nhds hx)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) x :=
      (hcd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    have h1 := (h2.clm_apply (contDiffAt_const (c := EuclideanSpace.single i 1))).clm_apply
      (contDiffAt_const (c := EuclideanSpace.single j 1))
    have h1' : ContDiffAt ℝ 1 (fun y ↦ mongeAmpereHessian u y i j) x := by
      simpa only [mongeAmpereHessian_apply] using h1
    exact h1'.contDiffWithinAt
  have hu_cof_cd : ∀ i j : Fin n,
      ContDiffOn ℝ 1 (fun x ↦ mongeAmpereCofactor u x i j) G₀ := fun i j ↦ by
    have hrew : (fun x ↦ mongeAmpereCofactor u x i j) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n,
            (if σ k = j then (Pi.single i (1 : ℝ) k) else mongeAmpereHessian u x (σ k) k) := by
      funext x
      rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : σ k = j <;> simp [Matrix.updateRow_apply, hk]
    rw [hrew]
    refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun k _ ↦ ?_)
    by_cases hk : σ k = j
    · simpa [hk] using contDiffOn_const
    · simpa [hk] using hu_hess_cd (σ k) k
  let flux : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    WithLp.toLp 2 (mongeAmpereCofactor u y *ᵥ WithLp.ofLp (∇ w y))
  have hflux_comp : ∀ i : Fin n, ContDiffOn ℝ 1 (fun y ↦ flux y i) G₀ := fun i ↦ by
    have hrew : (fun y ↦ flux y i) =
        fun y ↦ ∑ j : Fin n, mongeAmpereCofactor u y i j * (∇ w y) j := by
      funext y; simp [flux, Matrix.mulVec, dotProduct]
    rw [hrew]
    refine ContDiffOn.sum fun j _ ↦ (hu_cof_cd i j).mul ?_
    change ContDiffOn ℝ 1 ((EuclideanSpace.proj j) ∘ ∇ w) G₀
    exact (EuclideanSpace.proj j).contDiff.comp_contDiffOn hgrad_w
  have hF : ∀ i : Fin n,
      ContDiff ℝ 1 (fun x ↦ φ x * flux x i) ∧
      HasCompactSupport (fun x ↦ φ x * flux x i) ∧
      tsupport (fun x ↦ φ x * flux x i) ⊆ tsupport φ := fun i ↦
    contDiff_mul_of_tsupport_subset_sb hG₀ hφ hφ_supp hφ_sub (hflux_comp i)
  have hsum_zero : ∫ x, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF i).1 (hF i).2.1 _]
    exact Finset.sum_eq_zero fun i _ ↦
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF i).1 (hF i).2.1 _
  have hsum_set : ∫ x in G₀, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    · exact hsum_zero
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : x ∉ tsupport (fun y ↦ φ y * flux y i) := fun h ↦ hx (hφ_sub ((hF i).2.2 h))
      simp [fderiv_of_notMem_tsupport ℝ hnot]
  have hHu_mat : ∀ y ∈ G₀,
      LinearMap.toMatrix b.toBasis b.toBasis (TauCeti.hessianOperator u y).toLinearMap =
        mongeAmpereHessian u y := fun y hy ↦ by
    ext i j
    rw [b.toMatrix_hessianOperator_apply, mongeAmpereHessian_apply]
    simpa [b, EuclideanSpace.basisFun_apply] using
      (hu2.contDiffAt (hG₀.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hflux_eq : ∀ y ∈ G₀, flux y =
      Matrix.toLin b.toBasis b.toBasis
        (LinearMap.toMatrix b.toBasis b.toBasis
          (TauCeti.hessianOperator u y).toLinearMap).adjugate (∇ w y) := fun y hy ↦ by
    ext i
    rw [hHu_mat y hy]
    simp only [flux, Matrix.toLin_apply, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, mongeAmpereCofactor_def]
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  have hpt : ∀ x ∈ G₀,
      ∑ i : Fin n, fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) =
        WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) +
          φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace := fun x hx ↦ by
    have hflux_diff : DifferentiableAt ℝ flux x := by
      have hcoord : ∀ i, DifferentiableAt ℝ (fun y ↦ flux y i) x := fun i ↦
        ((hflux_comp i).contDiffAt (hG₀.mem_nhds hx)).differentiableAt one_ne_zero
      exact (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp x
        (differentiableAt_pi.mpr hcoord)
    have hterm : ∀ i : Fin n,
        fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) =
          (∇ φ x) i * (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) i +
            φ x * fderiv ℝ (fun y ↦ flux y i) x (EuclideanSpace.single i 1) := fun i ↦ by
      have hd1 : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ (fun y ↦ flux y i) x :=
        ((hflux_comp i).contDiffAt (hG₀.mem_nhds hx)).differentiableAt one_ne_zero
      rw [fderiv_fun_mul hd1 hd2]
      change φ x * fderiv ℝ (fun y ↦ flux y i) x (EuclideanSpace.single i 1) +
        flux x i * fderiv ℝ φ x (EuclideanSpace.single i 1) = _
      have h1 : fderiv ℝ φ x (EuclideanSpace.single i 1) = (∇ φ x) i := by
        rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]; simp
      rw [h1]; simp only [flux]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    have htr_flux : ∑ i : Fin n, fderiv ℝ (fun y ↦ flux y i) x (EuclideanSpace.single i 1) =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ flux x).toLinearMap := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := ((EuclideanSpace.proj i).hasFDerivAt.comp x hflux_diff.hasFDerivAt).fderiv
      rw [show (fun y ↦ flux y i) = (EuclideanSpace.proj i) ∘ flux from rfl, hc]
      simp [Matrix.diag, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr]
    have hflux_ev : flux =ᶠ[𝓝 x] fun y ↦
        Matrix.toLin b.toBasis b.toBasis
          (LinearMap.toMatrix b.toBasis b.toBasis
            (TauCeti.hessianOperator u y).toLinearMap).adjugate (∇ w y) := by
      filter_upwards [hG₀.mem_nhds hx] with y hy
      exact hflux_eq y hy
    rw [htr_flux, hflux_ev.fderiv_eq,
      b.trace_fderiv_adjugate_hessianOperator_gradient
        (hu3.contDiffAt (hG₀.mem_nhds hx)) (hw.contDiffAt (hG₀.mem_nhds hx)),
      hHu_mat x hx, ← mongeAmpereCofactor_def]
    congr 2
    ext i j
    rw [b.toMatrix_hessianOperator_apply, mongeAmpereHessian_apply]
    simpa [b, EuclideanSpace.basisFun_apply] using
      (hw.contDiffAt (hG₀.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hint_inner : IntegrableOn (fun x ↦
      WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x))) G₀ := by
    refine integrableOn_of_continuousOn_zero_outside_compact_sb hG₀ hφ_supp.isCompact hφ_sub ?_
      fun x hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport_sb hx]; simp
    have hgrad_φ : Continuous (∇ φ) := (hφ.gradient_right (m := 0) (by norm_num)).continuous
    have hrew : (fun x ↦ WithLp.ofLp (∇ φ x) ⬝ᵥ
        (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x))) =
        fun x ↦ ∑ i : Fin n, (∇ φ x) i * ∑ j : Fin n, mongeAmpereCofactor u x i j * (∇ w x) j := by
      funext x; simp [dotProduct, Matrix.mulVec]
    rw [hrew]
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    refine ((EuclideanSpace.proj i).continuous.comp hgrad_φ).continuousOn.mul
      (continuousOn_finsetSum _ fun j _ ↦ ?_)
    exact (hu_cof_cd i j).continuousOn.mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hgrad_w.continuousOn)
  have hint_tr : IntegrableOn (fun x ↦
      φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) G₀ := by
    refine integrableOn_of_continuousOn_zero_outside_compact_sb hG₀ hφ_supp.isCompact hφ_sub ?_
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hrew : (fun x ↦ φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) =
        fun x ↦ φ x * ∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor u x i j * mongeAmpereHessian w x j i := by
      funext x; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hrew]
    exact hφ.continuous.continuousOn.mul (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ (hu_cof_cd i j).continuousOn.mul
        (continuousOn_mongeAmpereHessian_entry_sb hG₀ hw j i))
  have heq_int : ∫ x in G₀,
      (WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) +
        φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) = 0 := by
    rw [← hsum_set]
    exact setIntegral_congr_fun hG₀.measurableSet fun x hx ↦ (hpt x hx).symm
  rw [integral_add hint_inner hint_tr] at heq_int
  linarith

/-- Uniform entrywise bound on `mongeAmpereCofactor u` on `Ω` from `C³` bounds on `u`. -/
theorem cof_entry_bound_of_c3_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {M_ap : ℝ} (hc3 : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap) :
    ∀ x ∈ Ω, ∀ i j : Fin (m + 1),
      |mongeAmpereCofactor u x i j| ≤
        (Nat.factorial (m + 1) : ℝ) * (max M_ap 1) ^ (m + 1) := by
  have hM_H_nn : 0 ≤ max M_ap 1 := le_trans zero_le_one (le_max_right _ _)
  intro x hx i j
  rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hperm : ∀ σ : Equiv.Perm (Fin (m + 1)),
      |Equiv.Perm.sign σ • ∏ k : Fin (m + 1),
        Matrix.updateRow (mongeAmpereHessian u x) j (Pi.single i 1) (σ k) k| ≤
        (max M_ap 1) ^ (m + 1) := fun σ ↦ by
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
    rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
    have hfac : ∀ k : Fin (m + 1),
        |Matrix.updateRow (mongeAmpereHessian u x) j (Pi.single i 1) (σ k) k| ≤
          max M_ap 1 := fun k ↦ by
      by_cases hk : σ k = j
      · rw [hk, Matrix.updateRow_self]
        by_cases hki : k = i
        · rw [hki, Pi.single_eq_same, abs_one]; exact le_max_right _ _
        · rw [Pi.single_eq_of_ne hki, abs_zero]; exact hM_H_nn
      · rw [Matrix.updateRow_ne hk, mongeAmpereHessian_apply]
        have h2 := hc3 2 (by omega) x hx
        have hnorm := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 2 u x) ![EuclideanSpace.single (σ k) 1, EuclideanSpace.single k 1]
        have h1 : |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (σ k) 1)
            (EuclideanSpace.single k 1)| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
          have heq : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (σ k) 1)
              (EuclideanSpace.single k 1) =
              iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single (σ k) 1,
                EuclideanSpace.single k 1] := by
            rw [iteratedFDeriv_two_apply]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [heq, ← Real.norm_eq_abs]
          refine hnorm.trans ?_
          have hp : ∏ l : Fin 2, ‖![EuclideanSpace.single (σ k) (1 : ℝ),
              EuclideanSpace.single k (1 : ℝ)] l‖ = 1 := by
            rw [Fin.prod_univ_two]
            simp [PiLp.norm_single]
          rw [hp, mul_one]
        exact (h1.trans h2).trans (le_max_left _ _)
    calc ∏ k : Fin (m + 1),
          |Matrix.updateRow (mongeAmpereHessian u x) j (Pi.single i 1) (σ k) k|
        ≤ ∏ _k : Fin (m + 1), max M_ap 1 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hfac k
      _ = (max M_ap 1) ^ (m + 1) := by simp [Finset.prod_const, Finset.card_univ]
  calc ∑ σ : Equiv.Perm (Fin (m + 1)),
        |Equiv.Perm.sign σ • ∏ k : Fin (m + 1),
          Matrix.updateRow (mongeAmpereHessian u x) j (Pi.single i 1) (σ k) k|
      ≤ ∑ _σ : Equiv.Perm (Fin (m + 1)), (max M_ap 1) ^ (m + 1) :=
        Finset.sum_le_sum fun σ _ ↦ hperm σ
    _ = (Nat.factorial (m + 1) : ℝ) * (max M_ap 1) ^ (m + 1) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]

end TauCeti.PDE

end
