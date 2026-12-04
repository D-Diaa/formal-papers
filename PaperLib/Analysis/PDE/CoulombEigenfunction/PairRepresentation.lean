/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.AnalyticStructure
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.LocalAnalytic
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.NuclearGeometry

import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Pair-Coalescence Real-Analytic Representation, Symmetry, and Kato Cusp Condition

This module establishes the global pair-coalescence and electron–nucleus real-analyticity and
representation theorems for weak Coulomb eigenfunctions `IsWeakCoulombEigenfunction R Z E ψ`:

1. **Glued electron–electron and electron–nucleus representations (`prop:repr`)**:
   `IsWeakCoulombEigenfunction.exists_pairRepresentation` (with uniqueness and
   $(j \leftrightarrow k)$ swap-invariance) and
   `IsWeakCoulombEigenfunction.exists_nuclearRepresentation` (for $x_j = R_l$, with uniqueness)
   plus their continuous pointwise versions.
2. **Particle-swap symmetry (`rem:sym`) and Kato cusp**:
   `pairRepresentation_swap_smul`, `pairRepresentation_permConfig_swap`,
   `pairRepresentation_eq_zero_of_antisymm`, and `pairRepresentation_kato_cusp` ($4\eta = \xi$ on
   $\Omega \cap \{x_j = x_k\}$).
-/

@[expose] public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 3: Global Glued Pair-Coalescence Real-Analytic Representation (`prop:repr`) -/

section GlobalRepresentation

private lemma exists_local_pairRepresentation_real {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℝ}
    (hψ : IsWeakCoulombEigenfunction R Z E (fun x ↦ (ψ x : ℂ)))
    {j k : Fin N} (hjk : j ≠ k) {x₀ : Config N} (hx₀ : x₀ ∈ pairDiagonalSet R j k) :
    ∃ r > 0, ball x₀ r ⊆ pairRegularSet R j k ∧
      ∃ ξ η : Config N → ℝ,
        AnalyticOnNhd ℝ ξ (ball x₀ r) ∧ AnalyticOnNhd ℝ η (ball x₀ r) ∧
        (ψ =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ ξ x + ‖x j - x k‖ * η x) := by
  obtain ⟨u, hu_ae⟩ := hψ.exists_wkp_two_real
  let u1 : W1p (volume : Measure (Config N)) ⊤ 2 := Wkp.lowerOrder 1 u
  have hu1_ae : (W1p.value u1 : Config N → ℝ) =ᵐ[volume] ψ := by
    rw [Wkp.value_lowerOrder_one]; exact hu_ae
  have hu1_eig : IsWeakCoulombEigenfunction R Z E (fun x ↦ (W1p.value u1 x : ℂ)) :=
    hψ.congr_ae (hu1_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hvar := (isWeakCoulombEigenfunction_w1p_iff R Z E u1).mp hu1_eig
  let e : Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) := pairIsoEquiv hjk
  let Upair : Opens (Config N) := ⟨pairRegularSet R j k, isOpen_pairRegularSet R j k⟩
  let Ωiso : Opens (EuclideanSpace ℝ (Fin (3 + 3 * (N - 1)))) :=
    ⟨e '' pairRegularSet R j k, e.toHomeomorph.isOpenMap _ (isOpen_pairRegularSet R j k)⟩
  have h_pre : (Ωiso : Set (EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))))) =
      e.symm ⁻¹' (Upair : Set _) := by
    ext y; simp [Ωiso, Upair, e.image_eq_preimage_symm]
  let uPair : W1p (volume : Measure (Config N)) Upair 2 := W1p.restrictL (le_top : Upair ≤ ⊤) u1
  let w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))))) Ωiso 2 :=
    W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv h_pre uPair
  let c_iso : ℝ := (Real.sqrt 2)⁻¹
  let W_iso : EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) → ℝ :=
    fun y ↦ coulombPotentialSmoothPair R Z j k (e.symm y) - E
  have hx₀_pair : x₀ ∈ pairRegularSet R j k := (mem_pairDiagonalSet R j k x₀).mp hx₀ |>.1
  have hy₀_mem : e x₀ ∈ (Ωiso : Set _) := mem_image_of_mem e hx₀_pair
  let y₀ : EuclideanSpace ℝ (Fin (3 * (N - 1))) := projY (e x₀)
  have hy₀_eq : pair3d 0 y₀ = e x₀ := by
    rw [← pair3d_proj (e x₀)]
    have hp0 : proj3 (e x₀) = 0 := ((pairIsoEquiv_mem_pairDiagonalSet_iff R hjk x₀).mp hx₀).1
    rw [hp0]
  have hy₀_in : pair3d 0 y₀ ∈ (Ωiso : Set _) := hy₀_eq ▸ hy₀_mem
  have hW_an : AnalyticAt ℝ W_iso (pair3d 0 y₀) := by
    rw [hy₀_eq]
    have hsm := analyticOnNhd_coulombPotentialSmoothPair R Z j k x₀ hx₀_pair
    exact ((hsm.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt (e x₀))
      (e.symm_apply_apply x₀)).sub analyticAt_const)
  have hw_pde : ∀ φ : 𝓓(Ωiso, ℝ),
      (∫ y in Ωiso, ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ) +
        (∫ y in Ωiso, (c_iso / ‖proj3 y‖ + W_iso y) * W1p.value w y * φ y) = 0 := by
    intro φ
    let ψt : 𝓓(Upair, ℝ) :=
      e.symm.toContinuousLinearEquiv.transportTestFunction
        (mapsTo_iff_subset_preimage.mpr h_pre.subset) φ
    have hgrad_transport : (∫ y in Ωiso, ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ) =
        ∫ x in Upair, ⟪W1p.gradient uPair x, ∇ (ψt : Config N → ℝ) x⟫_ℝ :=
      W1p.setIntegral_inner_gradient_compAffineIsometryEquivL e.symm h_pre uPair φ
    have hmass_transport : (∫ y in Ωiso, (c_iso / ‖proj3 y‖ + W_iso y) * W1p.value w y * φ y) =
        ∫ x in Upair, (coulombPotential R Z x - E) * W1p.value uPair x * ψt x := by
      have hval_w := W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv h_pre uPair
      have heq1 : (∫ y in Ωiso, (c_iso / ‖proj3 y‖ + W_iso y) * W1p.value w y * φ y) =
          ∫ y in Ωiso, (coulombPotential R Z (e.symm y) - E) *
            W1p.value uPair (e.symm y) * ψt (e.symm y) := by
        refine setIntegral_congr_ae Ωiso.isOpen.measurableSet ?_
        filter_upwards [(ae_restrict_iff' Ωiso.isOpen.measurableSet).mp hval_w] with y hy hyΩ
        have hψt_y : ψt (e.symm y) = φ y := by
          simp [ψt, ContinuousLinearEquiv.transportTestFunction_apply]
        have hpot : c_iso / ‖proj3 y‖ + W_iso y = coulombPotential R Z (e.symm y) - E := by
          have h1 : ‖proj3 y‖ = (Real.sqrt 2)⁻¹ * ‖(e.symm y) j - (e.symm y) k‖ := by
            simpa [e] using norm_proj3_pairIsoEquiv hjk (e.symm y)
          have h2 : c_iso / ‖proj3 y‖ = 1 / ‖(e.symm y) j - (e.symm y) k‖ := by
            rw [h1]
            dsimp only [c_iso]
            by_cases hnorm0 : ‖(e.symm y) j - (e.symm y) k‖ = 0
            · simp [hnorm0]
            · have hs2 : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
              field_simp [hs2, hnorm0]
          rw [h2, coulombPotential_eq_smoothPair_add R Z hjk (e.symm y)]
          dsimp only [W_iso]; ring
        rw [hy hyΩ, hψt_y, hpot]; rfl
      rw [heq1, h_pre, ← e.symm.measurePreserving.setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding
        (fun x ↦ (coulombPotential R Z x - E) * W1p.value uPair x * ψt x) (Upair : Set _)]
    rw [hgrad_transport, hmass_transport]
    let ψ_top : 𝓓((⊤ : Opens (Config N)), ℝ) :=
      ⟨ψt, ψt.contDiff, ψt.hasCompactSupport, subset_univ _⟩
    let v_top := W1p.ofTestFunctionₗ volume (⊤ : Opens (Config N)) 2 ψ_top
    have hvar_ψ := hvar v_top
    have hv_top_val : (W1p.value v_top : Config N → ℝ) =ᵐ[volume] ψt := by
      change (W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens (Config N)) 2 ψ_top) :
        Config N → ℝ) =ᵐ[volume] (ψ_top : Config N → ℝ)
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.value_ofTestFunctionₗ_top_ae (p := 2) ψ_top
    have hv_top_grad :
        (W1p.gradient v_top : Config N → Config N) =ᵐ[volume]
          ∇ (ψt : Config N → ℝ) := by
      change (W1p.gradient (W1p.ofTestFunctionₗ volume (⊤ : Opens (Config N)) 2 ψ_top) :
        Config N → Config N) =ᵐ[volume] ∇ (ψ_top : Config N → ℝ)
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ_top
    have huPair_val : (W1p.value uPair : Config N → ℝ) =ᵐ[volume.restrict Upair] W1p.value u1 :=
      W1p.value_restrictL_ae (le_top : Upair ≤ ⊤) u1
    have huPair_grad : (W1p.gradient uPair : Config N → Config N) =ᵐ[volume.restrict Upair]
        W1p.gradient u1 :=
      W1p.gradient_restrictL_ae (le_top : Upair ≤ ⊤) u1
    have h_univ_grad : (∫ x in Upair, ⟪W1p.gradient uPair x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
        ∫ x : Config N, ⟪W1p.gradient u1 x, W1p.gradient v_top x⟫_ℝ := by
      have h1 : (∫ x in Upair, ⟪W1p.gradient uPair x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
          ∫ x in Upair, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ :=
        setIntegral_congr_ae Upair.isOpen.measurableSet
          ((ae_restrict_iff' Upair.isOpen.measurableSet).mp huPair_grad |>.mono
            fun x hx hxU ↦ by rw [hx hxU])
      have h2 : (∫ x in Upair, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
          ∫ x : Config N, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hx_supp : x ∉ tsupport (ψt : Config N → ℝ) := fun hs ↦ hx (ψt.tsupport_subset hs)
        have hgr0 : ∇ (ψt : Config N → ℝ) x = 0 := by
          have hev : (ψt : Config N → ℝ) =ᶠ[𝓝 x] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp hx_supp
          rw [gradient, hev.fderiv_eq]; simp
        simp [hgr0]
      rw [h1, h2]
      exact integral_congr_ae (hv_top_grad.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    have h_univ_mass : (∫ x in Upair, (coulombPotential R Z x - E) * W1p.value uPair x * ψt x) =
        (∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * W1p.value v_top x) -
          E * ∫ x : Config N, W1p.value u1 x * W1p.value v_top x := by
      have h1 : (∫ x in Upair, (coulombPotential R Z x - E) * W1p.value uPair x * ψt x) =
          ∫ x in Upair, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x :=
        setIntegral_congr_ae Upair.isOpen.measurableSet
          ((ae_restrict_iff' Upair.isOpen.measurableSet).mp huPair_val |>.mono
            fun x hx hxU ↦ by rw [hx hxU])
      have h2 : (∫ x in Upair, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x) =
          ∫ x : Config N, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hx_supp : x ∉ tsupport (ψt : Config N → ℝ) := fun hs ↦ hx (ψt.tsupport_subset hs)
        rw [image_eq_zero_of_notMem_tsupport hx_supp, mul_zero]
      rw [h1, h2]
      have hI_VC := integrable_coulombPotential_mul_of_memLp R Z
        (Complex.ofRealCLM.comp_memLp' (W1p.memLp_value u1))
        (Complex.continuous_ofReal.comp ψt.contDiff.continuous)
        (ψt.hasCompactSupport.comp_left Complex.ofReal_zero)
      have hI_V : Integrable (fun x : Config N ↦ coulombPotential R Z x * W1p.value u1 x * ψt x)
          volume := by
        simpa [Complex.ofReal_mul] using Complex.reCLM.integrable_comp hI_VC
      have hI_E : Integrable (fun x : Config N ↦ W1p.value u1 x * ψt x) volume :=
        (W1p.memLp_value u1).integrable_mul
          (ψt.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) ψt.hasCompactSupport)
      have hsub : (∫ x : Config N, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x) =
          (∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * ψt x) -
            E * ∫ x : Config N, W1p.value u1 x * ψt x := by
        rw [← integral_const_mul, ← integral_sub hI_V (hI_E.const_mul E)]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hsub]
      congr 1
      · exact integral_congr_ae (hv_top_val.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      · congr 1; exact integral_congr_ae (hv_top_val.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h_univ_grad, h_univ_mass]
    linarith
  obtain ⟨r, hr, hsub_Om, ξ_iso, η_iso, hξ_an, hη_an, hw_ae⟩ :=
    exists_local_pairRepresentation_euc3d_real hy₀_in hW_an hw_pde
  rw [hy₀_eq] at hsub_Om hξ_an hη_an hw_ae
  let ξ : Config N → ℝ := fun x ↦ ξ_iso (e x)
  let η : Config N → ℝ := fun x ↦ (Real.sqrt 2)⁻¹ * η_iso (e x)
  refine ⟨r, hr, fun x hx ↦ ?_, ξ, η, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hex : e x ∈ ball (e x₀) r := by simpa using hx
    have he_mem : e x ∈ (Ωiso : Set _) := hsub_Om hex
    simpa [h_pre, Upair] using he_mem
  · exact (hξ_an (e x) (by simpa using hx)).comp (e.toContinuousLinearMap.analyticAt x)
  · exact analyticAt_const.mul
      ((hη_an (e x) (by simpa using hx)).comp (e.toContinuousLinearMap.analyticAt x))
  · have hw_uPair : (W1p.value w : EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) → ℝ) =ᵐ[
          volume.restrict Ωiso] fun y ↦ W1p.value uPair (e.symm y) :=
      W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv h_pre uPair
    have h1 : (fun y ↦ W1p.value uPair (e.symm y)) =ᵐ[volume.restrict (ball (e x₀) r)]
        fun y ↦ ξ_iso y + ‖proj3 y‖ * η_iso y :=
      EventuallyEq.trans
        (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub_Om hw_uPair)) hw_ae
    have h2 : (fun x ↦ W1p.value uPair x) =ᵐ[volume.restrict (ball x₀ r)]
        fun x ↦ ξ x + ‖x j - x k‖ * η x := by
      have hq0 := e.measurePreserving.quasiMeasurePreserving.ae
        ((ae_restrict_iff' isOpen_ball.measurableSet).mp h1)
      refine (ae_restrict_iff' isOpen_ball.measurableSet).mpr ?_
      filter_upwards [hq0] with x hx hx_ball
      have hex_ball : e x ∈ ball (e x₀) r := by simpa using hx_ball
      have hxv := hx hex_ball
      rw [e.symm_apply_apply] at hxv
      rw [hxv, norm_proj3_pairIsoEquiv hjk x]
      dsimp only [ξ, η]
      ring
    have hsub_x : ball x₀ r ⊆ (Upair : Set _) := fun x hx ↦ by
      have hex : e x ∈ ball (e x₀) r := by simpa using hx
      simpa [h_pre, Upair] using hsub_Om hex
    have hu_res : (W1p.value uPair : Config N → ℝ) =ᵐ[volume.restrict (ball x₀ r)] ψ :=
      EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset
          hsub_x (W1p.value_restrictL_ae (le_top : Upair ≤ ⊤) u1))
        (ae_restrict_of_ae hu1_ae)
    exact hu_res.symm.trans h2

private lemma exists_pairRepresentation_real {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℝ}
    (hψ : IsWeakCoulombEigenfunction R Z E (fun x ↦ (ψ x : ℂ)))
    {j k : Fin N} (hjk : j ≠ k) :
    ∃ Ω : Set (Config N), IsOpen Ω ∧ IsPreconnected Ω ∧
      pairDiagonalSet R j k ⊆ Ω ∧ Ω ⊆ pairRegularSet R j k ∧
      (∀ x, permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω) ∧
      ∃ ξ η : Config N → ℝ, AnalyticOnNhd ℝ ξ Ω ∧ AnalyticOnNhd ℝ η Ω ∧
        (ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + ‖x j - x k‖ * η x) := by
  classical
  have hloc : ∀ x₀ : pairDiagonalSet R j k,
      ∃ r > 0, ball x₀.1 r ⊆ pairRegularSet R j k ∧
        ∃ ξ η : Config N → ℝ, AnalyticOnNhd ℝ ξ (ball x₀.1 r) ∧
          AnalyticOnNhd ℝ η (ball x₀.1 r) ∧
          (ψ =ᵐ[volume.restrict (ball x₀.1 r)] fun x ↦ ξ x + ‖x j - x k‖ * η x) :=
    fun x₀ ↦ exists_local_pairRepresentation_real hψ hjk x₀.2
  choose r hr hsub ξ_loc η_loc hξ_an hη_an hrep using hloc
  let Ω : Set (Config N) := ⋃ x₀ : pairDiagonalSet R j k, ball x₀.1 (r x₀)
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun _ ↦ isOpen_ball
  have hΩ_diag : pairDiagonalSet R j k ⊆ Ω := fun x₀ hx₀ ↦
    mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, mem_ball_self (hr ⟨x₀, hx₀⟩)⟩
  have hΩ_pair : Ω ⊆ pairRegularSet R j k := iUnion_subset fun x₀ ↦ hsub x₀
  have hΩ_conn : IsPreconnected Ω := by
    have hdiag_pc := isPreconnected_pairDiagonalSet R hjk
    have hall : ∀ x₀ : pairDiagonalSet R j k,
        IsPreconnected (pairDiagonalSet R j k ∪ ball x₀.1 (r x₀)) := fun x₀ ↦
      hdiag_pc.union' ⟨x₀.1, x₀.2, mem_ball_self (hr x₀)⟩ (convex_ball x₀.1 (r x₀)).isPreconnected
    rw [show Ω = ⋃ x₀ : pairDiagonalSet R j k, (pairDiagonalSet R j k ∪ ball x₀.1 (r x₀)) by
      ext y; simp only [Ω, mem_iUnion, mem_union]; constructor
      · rintro ⟨x₀, hx₀⟩; exact ⟨x₀, Or.inr hx₀⟩
      · rintro ⟨x₀, hx₀ | hx₀⟩
        · exact ⟨⟨y, hx₀⟩, mem_ball_self (hr ⟨y, hx₀⟩)⟩
        · exact ⟨x₀, hx₀⟩]
    obtain ⟨x_base, hx_base⟩ := (isPathConnected_pairDiagonalSet R hjk).nonempty
    exact isPreconnected_iUnion ⟨x_base, mem_iInter.mpr fun _ ↦ Or.inl hx_base⟩ hall
  have hΩ_swap : ∀ x, permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω := fun x ↦ by
    have hfix : ∀ x₀ : pairDiagonalSet R j k, permConfig (Equiv.swap j k) x₀.1 = x₀.1 := fun x₀ ↦ by
      have hjk_eq := (mem_pairDiagonalSet R j k x₀.1).mp x₀.2 |>.2
      ext i c
      simp only [permConfig_apply]
      by_cases hij : i = j
      · subst hij; simp [Equiv.swap_apply_left, hjk_eq]
      · by_cases hik : i = k
        · subst hik; simp [Equiv.swap_apply_right, hjk_eq]
        · simp [Equiv.swap_apply_of_ne_of_ne hij hik]
    have hball_swap : ∀ x₀ : pairDiagonalSet R j k,
        permConfig (Equiv.swap j k) x ∈ ball x₀.1 (r x₀) ↔ x ∈ ball x₀.1 (r x₀) := fun x₀ ↦ by
      simp only [mem_ball, dist_eq_norm]
      conv_lhs => rw [← hfix x₀, ← map_sub, (permConfig (Equiv.swap j k)).norm_map]
    simp only [Ω, mem_iUnion, hball_swap]
  have hoverlap : ∀ (x₀ x₁ : pairDiagonalSet R j k),
      EqOn (ξ_loc x₀) (ξ_loc x₁) (ball x₀.1 (r x₀) ∩ ball x₁.1 (r x₁)) ∧
      EqOn (η_loc x₀) (η_loc x₁) (ball x₀.1 (r x₀) ∩ ball x₁.1 (r x₁)) := fun x₀ x₁ ↦ by
    let V := ball x₀.1 (r x₀) ∩ ball x₁.1 (r x₁)
    by_cases hV : V.Nonempty
    · have hV_open : IsOpen V := isOpen_ball.inter isOpen_ball
      have hV_conn : IsPreconnected V :=
        ((convex_ball x₀.1 (r x₀)).inter (convex_ball x₁.1 (r x₁))).isPreconnected
      have hV_diag : (V ∩ pairCoincidenceSet j k).Nonempty := by
        rcases hV with ⟨z, hz0, hz1⟩
        refine ⟨pairDiagProj j k z, ⟨?_, ?_⟩, pairDiagProj_mem j k z⟩
        · exact (dist_pairDiagProj_le hjk
            ((mem_pairCoincidenceSet j k _).mpr ((mem_pairDiagonalSet R j k x₀.1).mp x₀.2).2)
            z).trans_lt (mem_ball.mp hz0)
        · exact (dist_pairDiagProj_le hjk
            ((mem_pairCoincidenceSet j k _).mpr ((mem_pairDiagonalSet R j k x₁.1).mp x₁.2).2)
            z).trans_lt (mem_ball.mp hz1)
      have hae0 : (fun x ↦ ξ_loc x₀ x + ‖x j - x k‖ * η_loc x₀ x) =ᵐ[volume.restrict V] ψ :=
        EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_left (hrep x₀))
      have hae1 : (fun x ↦ ξ_loc x₁ x + ‖x j - x k‖ * η_loc x₁ x) =ᵐ[volume.restrict V] ψ :=
        EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_right (hrep x₁))
      exact pairRepresentation_unique_real hjk hV_open hV_conn hV_diag
        ((hξ_an x₀).mono inter_subset_left) ((hη_an x₀).mono inter_subset_left)
        ((hξ_an x₁).mono inter_subset_right) ((hη_an x₁).mono inter_subset_right)
        (hae0.trans hae1.symm)
    · rw [not_nonempty_iff_eq_empty] at hV
      exact ⟨by simp [V, hV], by simp [V, hV]⟩
  let ξ : Config N → ℝ := fun x ↦
    if hx : x ∈ Ω then ξ_loc (mem_iUnion.mp hx).choose x else 0
  let η : Config N → ℝ := fun x ↦
    if hx : x ∈ Ω then η_loc (mem_iUnion.mp hx).choose x else 0
  have hξ_agree : ∀ (x₀ : pairDiagonalSet R j k), EqOn ξ (ξ_loc x₀) (ball x₀.1 (r x₀)) :=
    fun x₀ x hx ↦ by
      have hxΩ : x ∈ Ω := mem_iUnion.mpr ⟨x₀, hx⟩
      dsimp only [ξ]
      simp only [hxΩ, ↓reduceDIte]
      exact (hoverlap _ x₀).1 ⟨(mem_iUnion.mp hxΩ).choose_spec, hx⟩
  have hη_agree : ∀ (x₀ : pairDiagonalSet R j k), EqOn η (η_loc x₀) (ball x₀.1 (r x₀)) :=
    fun x₀ x hx ↦ by
      have hxΩ : x ∈ Ω := mem_iUnion.mpr ⟨x₀, hx⟩
      dsimp only [ξ, η]
      simp only [hxΩ, ↓reduceDIte]
      exact (hoverlap _ x₀).2 ⟨(mem_iUnion.mp hxΩ).choose_spec, hx⟩
  have hξ_Ω : AnalyticOnNhd ℝ ξ Ω := fun x hx ↦ by
    obtain ⟨x₀, hx₀⟩ := mem_iUnion.mp hx
    have hev : ξ =ᶠ[𝓝 x] ξ_loc x₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀.1 (r x₀), isOpen_ball.mem_nhds hx₀,
        hξ_agree x₀⟩
    exact ((hξ_an x₀) x hx₀).congr hev.symm
  have hη_Ω : AnalyticOnNhd ℝ η Ω := fun x hx ↦ by
    obtain ⟨x₀, hx₀⟩ := mem_iUnion.mp hx
    have hev : η =ᶠ[𝓝 x] η_loc x₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀.1 (r x₀), isOpen_ball.mem_nhds hx₀,
        hη_agree x₀⟩
    exact ((hη_an x₀) x hx₀).congr hev.symm
  have h_ae_Ω : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + ‖x j - x k‖ * η x := by
    obtain ⟨t, ht_cnt, ht_eq⟩ := eq_open_union_countable
      (fun x₀ : pairDiagonalSet R j k ↦ ball x₀.1 (r x₀)) (fun _ ↦ isOpen_ball)
    rw [show Ω = ⋃ x₀ ∈ t, ball x₀.1 (r x₀) from ht_eq.symm]
    change ∀ᵐ x ∂volume.restrict (⋃ x₀ ∈ t, ball x₀.1 (r x₀)), ψ x = ξ x + ‖x j - x k‖ * η x
    rw [ae_restrict_biUnion_iff _ ht_cnt _]
    intro x₀ _
    filter_upwards [hrep x₀, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [hx, hξ_agree x₀ hxb, hη_agree x₀ hxb]
  exact ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_pair, hΩ_swap, ξ, η, hξ_Ω, hη_Ω, h_ae_Ω⟩

/-- **Pair-coalescence real-analytic representation (`prop:repr`, $L^2$ version)**: for any weak
Coulomb eigenfunction $\psi \in L^2(\mathrm{Config}\,N)$ and any distinct particle pair $j \neq k$,
there exist an open, connected, $(j \leftrightarrow k)$-invariant neighborhood $\Omega$ with
`pairDiagonalSet R j k ⊆ Ω ⊆ pairRegularSet R j k` and real-analytic functions
$\xi, \eta : \mathrm{Config}\,N \to \mathbb{C}$ on $\Omega$ such that
$$\psi(x) = \xi(x) + \|x_j - x_k\| \eta(x) \quad \text{for a.e. } x \in \Omega.$$ -/
theorem IsWeakCoulombEigenfunction.exists_pairRepresentation {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) {j k : Fin N} (hjk : j ≠ k) :
    ∃ Ω : Set (Config N), IsOpen Ω ∧ IsPreconnected Ω ∧
      pairDiagonalSet R j k ⊆ Ω ∧ Ω ⊆ pairRegularSet R j k ∧
      (∀ x, CoulombEigenfunction.permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω) ∧
      ∃ ξ η : Config N → ℂ, AnalyticOnNhd ℝ ξ Ω ∧ AnalyticOnNhd ℝ η Ω ∧
        (ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x) ∧
        (∀ {ξ' η' : Config N → ℂ}, AnalyticOnNhd ℝ ξ' Ω → AnalyticOnNhd ℝ η' Ω →
          (ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ' x + (‖x j - x k‖ : ℂ) * η' x) →
          EqOn ξ' ξ Ω ∧ EqOn η' η Ω) := by
  obtain ⟨Ω₁, hΩ₁_open, _, hΩ₁_diag, hΩ₁_pair, _, ξ₁, η₁, hξ₁, hη₁, hrep₁⟩ :=
    exists_pairRepresentation_real (isWeakCoulombEigenfunction_re hψ) hjk
  obtain ⟨Ω₂, hΩ₂_open, _, hΩ₂_diag, _, _, ξ₂, η₂, hξ₂, hη₂, hrep₂⟩ :=
    exists_pairRepresentation_real (isWeakCoulombEigenfunction_im hψ) hjk
  have hloc_ball : ∀ x₀ : pairDiagonalSet R j k, ∃ r₀ > 0, ball x₀.1 r₀ ⊆ Ω₁ ∩ Ω₂ := fun x₀ ↦
    Metric.isOpen_iff.mp (hΩ₁_open.inter hΩ₂_open) x₀.1 ⟨hΩ₁_diag x₀.2, hΩ₂_diag x₀.2⟩
  choose r₀ hr₀ hball_sub using hloc_ball
  let Ω : Set (Config N) := ⋃ x₀ : pairDiagonalSet R j k, ball x₀.1 (r₀ x₀)
  have hΩ_sub12 : Ω ⊆ Ω₁ ∩ Ω₂ := iUnion_subset fun x₀ ↦ hball_sub x₀
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun _ ↦ isOpen_ball
  have hΩ_diag : pairDiagonalSet R j k ⊆ Ω := fun x₀ hx₀ ↦
    mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, mem_ball_self (hr₀ ⟨x₀, hx₀⟩)⟩
  have hΩ_pair : Ω ⊆ pairRegularSet R j k :=
    hΩ_sub12.trans (inter_subset_left.trans hΩ₁_pair)
  have hΩ_conn : IsPreconnected Ω := by
    have hdiag_pc := isPreconnected_pairDiagonalSet R hjk
    have hall : ∀ x₀ : pairDiagonalSet R j k,
        IsPreconnected (pairDiagonalSet R j k ∪ ball x₀.1 (r₀ x₀)) := fun x₀ ↦
      hdiag_pc.union' ⟨x₀.1, x₀.2, mem_ball_self (hr₀ x₀)⟩ (convex_ball x₀.1 (r₀ x₀)).isPreconnected
    rw [show Ω = ⋃ x₀ : pairDiagonalSet R j k, (pairDiagonalSet R j k ∪ ball x₀.1 (r₀ x₀)) by
      ext y; simp only [Ω, mem_iUnion, mem_union]; constructor
      · rintro ⟨x₀, hx₀⟩; exact ⟨x₀, Or.inr hx₀⟩
      · rintro ⟨x₀, hx₀ | hx₀⟩
        · exact ⟨⟨y, hx₀⟩, mem_ball_self (hr₀ ⟨y, hx₀⟩)⟩
        · exact ⟨x₀, hx₀⟩]
    obtain ⟨x_base, hx_base⟩ := (isPathConnected_pairDiagonalSet R hjk).nonempty
    exact isPreconnected_iUnion ⟨x_base, mem_iInter.mpr fun _ ↦ Or.inl hx_base⟩ hall
  have hΩ_swap : ∀ x, CoulombEigenfunction.permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω := fun x ↦ by
    have hfix : ∀ x₀ : pairDiagonalSet R j k,
        CoulombEigenfunction.permConfig (Equiv.swap j k) x₀.1 = x₀.1 := fun x₀ ↦ by
      have hjk_eq := (mem_pairDiagonalSet R j k x₀.1).mp x₀.2 |>.2
      ext i c
      simp only [permConfig_apply]
      by_cases hij : i = j
      · subst hij; simp [Equiv.swap_apply_left, hjk_eq]
      · by_cases hik : i = k
        · subst hik; simp [Equiv.swap_apply_right, hjk_eq]
        · simp [Equiv.swap_apply_of_ne_of_ne hij hik]
    have hball_swap : ∀ x₀ : pairDiagonalSet R j k,
        CoulombEigenfunction.permConfig (Equiv.swap j k) x ∈ ball x₀.1 (r₀ x₀) ↔
          x ∈ ball x₀.1 (r₀ x₀) := fun x₀ ↦ by
      simp only [mem_ball, dist_eq_norm]
      conv_lhs =>
        rw [← hfix x₀, ← map_sub, (CoulombEigenfunction.permConfig (Equiv.swap j k)).norm_map]
    simp only [Ω, mem_iUnion, hball_swap]
  let ξ : Config N → ℂ := fun x ↦ (ξ₁ x : ℂ) + Complex.I * (ξ₂ x : ℂ)
  let η : Config N → ℂ := fun x ↦ (η₁ x : ℂ) + Complex.I * (η₂ x : ℂ)
  have hξ_Ω : AnalyticOnNhd ℝ ξ Ω := fun x hx ↦
    ((Complex.ofRealCLM.analyticAt _).comp (hξ₁ x (hΩ_sub12 hx).1)).add
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hξ₂ x (hΩ_sub12 hx).2)))
  have hη_Ω : AnalyticOnNhd ℝ η Ω := fun x hx ↦
    ((Complex.ofRealCLM.analyticAt _).comp (hη₁ x (hΩ_sub12 hx).1)).add
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hη₂ x (hΩ_sub12 hx).2)))
  have hae1 : (fun x ↦ (ψ x).re) =ᵐ[volume.restrict Ω] fun x ↦ ξ₁ x + ‖x j - x k‖ * η₁ x :=
    ae_restrict_of_ae_restrict_of_subset (hΩ_sub12.trans inter_subset_left) hrep₁
  have hae2 : (fun x ↦ (ψ x).im) =ᵐ[volume.restrict Ω] fun x ↦ ξ₂ x + ‖x j - x k‖ * η₂ x :=
    ae_restrict_of_ae_restrict_of_subset (hΩ_sub12.trans inter_subset_right) hrep₂
  have hrep_Ω : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x := by
    filter_upwards [hae1, hae2] with x hx1 hx2
    dsimp only [ξ, η]
    apply Complex.ext
    · simp [hx1]
    · simp [hx2]
  refine ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_pair, hΩ_swap, ξ, η, hξ_Ω, hη_Ω, hrep_Ω, ?_⟩
  intro ξ' η' hξ' hη' hrep'
  obtain ⟨x_base, hx_base⟩ := (isPathConnected_pairDiagonalSet R hjk).nonempty
  have hΩ_meet : (Ω ∩ pairCoincidenceSet j k).Nonempty :=
    ⟨x_base, hΩ_diag hx_base,
      (mem_pairCoincidenceSet j k x_base).mpr ((mem_pairDiagonalSet R j k x_base).mp hx_base).2⟩
  exact pairRepresentation_unique hjk hΩ_open hΩ_conn hΩ_meet hξ' hη' hξ_Ω hη_Ω
    (hrep'.symm.trans hrep_Ω)

/-- **Pair-coalescence real-analytic representation (`prop:repr`, continuous version)**: if $\psi$
is continuous on `pairRegularSet R j k`, the representation
$\psi(x) = \xi(x) + \|x_j - x_k\|\eta(x)$ holds pointwise everywhere on $\Omega$ and is unique. -/
theorem IsWeakCoulombEigenfunction.exists_pairRepresentation_continuous {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) {j k : Fin N} (hjk : j ≠ k)
    (hcont : ContinuousOn ψ (pairRegularSet R j k)) :
    ∃ Ω : Set (Config N), IsOpen Ω ∧ IsPreconnected Ω ∧
      pairDiagonalSet R j k ⊆ Ω ∧ Ω ⊆ pairRegularSet R j k ∧
      (∀ x, CoulombEigenfunction.permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω) ∧
      ∃ ξ η : Config N → ℂ, AnalyticOnNhd ℝ ξ Ω ∧ AnalyticOnNhd ℝ η Ω ∧
        (∀ x ∈ Ω, ψ x = ξ x + (‖x j - x k‖ : ℂ) * η x) ∧
        (∀ {ξ' η' : Config N → ℂ}, AnalyticOnNhd ℝ ξ' Ω → AnalyticOnNhd ℝ η' Ω →
          (∀ x ∈ Ω, ψ x = ξ' x + (‖x j - x k‖ : ℂ) * η' x) →
          EqOn ξ' ξ Ω ∧ EqOn η' η Ω) := by
  obtain ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_pair, hΩ_swap, ξ, η, hξ, hη, hrep, huniq⟩ :=
    hψ.exists_pairRepresentation hjk
  have hcont_rep : ContinuousOn (fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x) Ω := by
    have hnorm : Continuous (fun x : Config N ↦ (‖x j - x k‖ : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ j).sub (PiLp.continuous_apply 2 _ k)).norm
    exact hξ.continuousOn.add (hnorm.continuousOn.mul hη.continuousOn)
  exact ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_pair, hΩ_swap, ξ, η, hξ, hη,
    Measure.eqOn_open_of_ae_eq hrep hΩ_open (hcont.mono hΩ_pair) hcont_rep,
    fun hξ' hη' hrep' ↦ huniq hξ' hη' (ae_restrict_of_forall_mem hΩ_open.measurableSet hrep')⟩

end GlobalRepresentation

/-! ### Section 4: Particle-Swap Symmetry (`rem:sym`) and Kato Cusp Condition -/

section SymmetryAndKatoCusp

/-- **Particle-swap covariance (`rem:sym`)**: if $\psi$ satisfies
$\psi(\sigma_{jk}(x)) = \alpha\,\psi(x)$ a.e. on an open, connected, $(j \leftrightarrow k)$-
invariant neighborhood $\Omega$ meeting `pairCoincidenceSet j k`, then both real-analytic functions
$\xi, \eta$ inherit the exact same swap covariance $\xi(\sigma_{jk}(x)) = \alpha\,\xi(x)$ and
$\eta(\sigma_{jk}(x)) = \alpha\,\eta(x)$ everywhere on $\Omega$. -/
theorem pairRepresentation_swap_smul {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_diag : (Ω ∩ pairCoincidenceSet j k).Nonempty)
    (hΩ_swap : ∀ x, permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω)
    {ψ ξ η : Config N → ℂ} (hξ : AnalyticOnNhd ℝ ξ Ω) (hη : AnalyticOnNhd ℝ η Ω)
    (hrep : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x)
    {α : ℂ} (hsym : (fun x ↦ ψ (permConfig (Equiv.swap j k) x)) =ᵐ[volume.restrict Ω]
      fun x ↦ α * ψ x) :
    (∀ x ∈ Ω, ξ (permConfig (Equiv.swap j k) x) = α * ξ x) ∧
      (∀ x ∈ Ω, η (permConfig (Equiv.swap j k) x) = α * η x) := by
  let s : Config N ≃ₗᵢ[ℝ] Config N := permConfig (Equiv.swap j k)
  have hs_pre : s ⁻¹' Ω = Ω := Set.ext hΩ_swap
  have hs_mp : MeasurePreserving s (volume.restrict Ω) (volume.restrict Ω) := by
    have h1 := (measurePreserving_permConfig (Equiv.swap j k)).restrict_preimage hΩ.measurableSet
    rwa [hs_pre] at h1
  have hrep_s : (fun x ↦ ψ (s x)) =ᵐ[volume.restrict Ω]
      fun x ↦ ξ (s x) + (‖x j - x k‖ : ℂ) * η (s x) := by
    have hq := hs_mp.quasiMeasurePreserving.ae hrep
    filter_upwards [hq] with x hx
    have hnorm : ‖s x j - s x k‖ = ‖x j - x k‖ := by
      simp [s, permConfig_apply, norm_sub_rev]
    simpa [hnorm] using hx
  have hrep_α : (fun x ↦ α * ψ x) =ᵐ[volume.restrict Ω]
      fun x ↦ (α * ξ x) + (‖x j - x k‖ : ℂ) * (α * η x) := by
    filter_upwards [hrep] with x hx
    rw [hx]; ring
  have h_ae : (fun x ↦ ξ (s x) + (‖x j - x k‖ : ℂ) * η (s x)) =ᵐ[volume.restrict Ω]
      fun x ↦ (α * ξ x) + (‖x j - x k‖ : ℂ) * (α * η x) :=
    hrep_s.symm.trans (hsym.trans hrep_α)
  have hξ_s : AnalyticOnNhd ℝ (fun x ↦ ξ (s x)) Ω := fun x hx ↦
    (hξ (s x) ((hΩ_swap x).mpr hx)).comp (s.toContinuousLinearMap.analyticAt x)
  have hη_s : AnalyticOnNhd ℝ (fun x ↦ η (s x)) Ω := fun x hx ↦
    (hη (s x) ((hΩ_swap x).mpr hx)).comp (s.toContinuousLinearMap.analyticAt x)
  exact pairRepresentation_unique hjk hΩ hΩ_conn hΩ_diag hξ_s hη_s
    (fun x hx ↦ analyticAt_const.mul (hξ x hx)) (fun x hx ↦ analyticAt_const.mul (hη x hx)) h_ae

/-- Symmetric eigenfunctions ($\psi \circ \sigma_{jk} = \psi$) have symmetric $\xi$ and $\eta$. -/
theorem pairRepresentation_permConfig_swap {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_diag : (Ω ∩ pairCoincidenceSet j k).Nonempty)
    (hΩ_swap : ∀ x, permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω)
    {ψ ξ η : Config N → ℂ} (hξ : AnalyticOnNhd ℝ ξ Ω) (hη : AnalyticOnNhd ℝ η Ω)
    (hrep : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x)
    (hsym : (fun x ↦ ψ (permConfig (Equiv.swap j k) x)) =ᵐ[volume.restrict Ω] ψ) :
    (∀ x ∈ Ω, ξ (permConfig (Equiv.swap j k) x) = ξ x) ∧
      (∀ x ∈ Ω, η (permConfig (Equiv.swap j k) x) = η x) := by
  have h := pairRepresentation_swap_smul hjk hΩ hΩ_conn hΩ_diag hΩ_swap hξ hη hrep (α := 1)
    (by simpa only [one_mul] using hsym)
  exact ⟨fun x hx ↦ by simpa using h.1 x hx, fun x hx ↦ by simpa using h.2 x hx⟩

/-- Antisymmetric eigenfunctions ($\psi \circ \sigma_{jk} = -\psi$, e.g., same-spin fermion
pairs) have antisymmetric $\xi$ and $\eta$, and both $\xi$ and $\eta$ vanish identically on
$\Omega \cap \{x_j = x_k\}$ (`rem:sym`). -/
theorem pairRepresentation_eq_zero_of_antisymm {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_diag : (Ω ∩ pairCoincidenceSet j k).Nonempty)
    (hΩ_swap : ∀ x, permConfig (Equiv.swap j k) x ∈ Ω ↔ x ∈ Ω)
    {ψ ξ η : Config N → ℂ} (hξ : AnalyticOnNhd ℝ ξ Ω) (hη : AnalyticOnNhd ℝ η Ω)
    (hrep : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x)
    (hanti : (fun x ↦ ψ (permConfig (Equiv.swap j k) x)) =ᵐ[volume.restrict Ω] fun x ↦ -ψ x) :
    (∀ x ∈ Ω, ξ (permConfig (Equiv.swap j k) x) = -ξ x) ∧
      (∀ x ∈ Ω, η (permConfig (Equiv.swap j k) x) = -η x) ∧
      ∀ x ∈ Ω ∩ pairCoincidenceSet j k, ξ x = 0 ∧ η x = 0 := by
  have h := pairRepresentation_swap_smul hjk hΩ hΩ_conn hΩ_diag hΩ_swap hξ hη hrep (α := -1)
    (by simpa only [neg_one_mul] using hanti)
  refine ⟨fun x hx ↦ by simpa using h.1 x hx, fun x hx ↦ by simpa using h.2 x hx, ?_⟩
  rintro x ⟨hxΩ, hx_diag⟩
  rw [mem_pairCoincidenceSet] at hx_diag
  have hsx : permConfig (Equiv.swap j k) x = x := by
    ext i c
    simp only [permConfig_apply]
    by_cases hij : i = j
    · subst hij; simp [Equiv.swap_apply_left, hx_diag]
    · by_cases hik : i = k
      · subst hik; simp [Equiv.swap_apply_right, hx_diag]
      · simp [Equiv.swap_apply_of_ne_of_ne hij hik]
  have h1 := h.1 x hxΩ
  have h2 := h.2 x hxΩ
  rw [hsx, neg_one_mul] at h1 h2
  exact ⟨by linear_combination h1 / 2, by linear_combination h2 / 2⟩

private lemma laplacian_norm_sub_particle {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {x : Config N} (hx : x j ≠ x k) :
    Δ (fun y : Config N ↦ ‖y j - y k‖) x = 4 / ‖x j - x k‖ := by
  let L : Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j -
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) k
  let f : Config N → ℝ := fun y ↦ ‖y j - y k‖
  have h_sub_ne : x j - x k ≠ 0 := sub_ne_zero.mpr hx
  have hcd_norm : ContDiffAt ℝ 2 (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (L x) :=
    contDiffAt_norm ℝ h_sub_ne
  have hcd_loc : ContDiffAt ℝ 2 f x := hcd_norm.comp x L.contDiff.contDiffAt
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hcd_loc.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hnorm1 : DifferentiableAt ℝ (fderiv ℝ (norm : EuclideanSpace ℝ (Fin 3) → ℝ)) (L x) :=
    (hcd_norm.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hf_eq_nhds : ∀ᶠ y in 𝓝 x,
      fderiv ℝ f y = (fderiv ℝ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (L y)).comp L := by
    have hU : IsOpen {y : Config N | y j - y k ≠ 0} :=
      (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))).isOpen_compl.preimage L.continuous
    filter_upwards [hU.mem_nhds h_sub_ne] with y hy
    exact ((hasFDerivAt_norm_of_ne hy).differentiableAt.hasFDerivAt.comp y
      L.hasFDerivAt).fderiv
  let b : OrthonormalBasis (Fin N × Fin 3) ℝ (Config N) :=
    ((EuclideanSpace.basisFun (Fin (3 * N)) ℝ).map (configEquivEuclidean N).symm).reindex
      (configIndexEquiv N).symm
  have hb_apply : ∀ (i : Fin N) (a : Fin 3) (m : Fin N) (c : Fin 3),
      b (i, a) m c = if m = i ∧ c = a then 1 else 0 := fun i a m c ↦ by
    simp [b, OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply,
      EuclideanSpace.basisFun_apply, configEquivEuclidean_symm_apply, PiLp.single_apply,
      Prod.ext_iff]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf1, Fintype.sum_prod_type]
  have hterm : ∀ v : Config N,
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v =
        fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ norm r (L v)) (L x) (L v) := by
    intro v
    have hev : (fun y ↦ fderiv ℝ f y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (L y) (L v) :=
      hf_eq_nhds.mono fun y hy ↦ by simp only [hy, ContinuousLinearMap.comp_apply]
    have hdiff_r : DifferentiableAt ℝ
        (fun r : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ norm r (L v)) (L x) :=
      hnorm1.clm_apply (differentiableAt_const _)
    rw [hev.fderiv_eq]
    change fderiv ℝ ((fun r : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ norm r (L v)) ∘ L) x v = _
    rw [(hdiff_r.hasFDerivAt.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  simp_rw [hterm]
  have hL_basis : ∀ (i : Fin N) (a : Fin 3),
      L (b (i, a)) =
        if i = j then EuclideanSpace.basisFun (Fin 3) ℝ a
        else if i = k then -EuclideanSpace.basisFun (Fin 3) ℝ a
        else 0 := fun i a ↦ by
    ext c
    simp only [L, sub_apply, PiLp.proj_apply, PiLp.sub_apply, hb_apply,
      EuclideanSpace.basisFun_apply]
    by_cases hij : i = j
    · by_cases hca : c = a <;> simp [hij, hjk.symm, hca]
    · by_cases hik : i = k
      · subst hik; by_cases hca : c = a <;> simp [hij, Ne.symm hij, hca]
      · simp [hij, hik, Ne.symm hij, Ne.symm hik]
  have hrow : ∀ i : Fin N,
      (∑ a : Fin 3, fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦
          fderiv ℝ norm r (L (b (i, a)))) (L x) (L (b (i, a)))) =
        if i = j ∨ i = k then Δ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (L x) else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [true_or, ↓reduceIte]
      have hsum : ∀ a : Fin 3, L (b (i, a)) =
          EuclideanSpace.basisFun (Fin 3) ℝ a := fun a ↦ by
        simp [hL_basis]
      rw [Finset.sum_congr rfl fun a _ ↦ by rw [hsum a]]
      exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
        (EuclideanSpace.basisFun (Fin 3) ℝ) hnorm1).symm
    · by_cases hik : i = k
      · subst hik
        simp only [or_true, ↓reduceIte]
        have hsum : ∀ a : Fin 3, L (b (i, a)) =
            -EuclideanSpace.basisFun (Fin 3) ℝ a := fun a ↦ by
          simp [hL_basis, hij]
        have hterm_eq : ∀ a : Fin 3,
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ norm r (L (b (i, a))))
              (L x) (L (b (i, a))) =
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦
              fderiv ℝ norm r (EuclideanSpace.basisFun (Fin 3) ℝ a))
              (L x) (EuclideanSpace.basisFun (Fin 3) ℝ a) := fun a ↦ by
          rw [hsum a, map_neg]
          have hfn : (fun r : EuclideanSpace ℝ (Fin 3) ↦
              fderiv ℝ norm r (-EuclideanSpace.basisFun (Fin 3) ℝ a)) =
              -(fun r ↦ fderiv ℝ norm r (EuclideanSpace.basisFun (Fin 3) ℝ a)) := by
            ext r; exact map_neg (fderiv ℝ norm r) _
          rw [hfn, fderiv_neg, neg_apply, neg_neg]
        rw [Finset.sum_congr rfl fun a _ ↦ hterm_eq a]
        exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
          (EuclideanSpace.basisFun (Fin 3) ℝ) hnorm1).symm
      · have h0 : i ≠ j ∧ i ≠ k := ⟨hij, hik⟩
        simp only [h0, or_self, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [hL_basis, hij, hik]
  simp_rw [hrow]
  have hsum2 : (∑ i : Fin N, if i = j ∨ i = k then
      Δ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (L x) else 0) =
      2 * Δ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (L x) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin N))),
      Finset.sum_pair hjk]
    have hoth : ∑ i ∈ Finset.univ \ ({j, k} : Finset (Fin N)),
        (if i = j ∨ i = k then Δ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (L x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := (Finset.mem_sdiff.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
      simp [hi'.1, hi'.2]
    simp [hoth]; ring
  have h3 := TauCeti.laplacian_norm_rpow_of_ne 1 h_sub_ne
  norm_num only [Real.rpow_one, Real.rpow_neg_one, finrank_euclideanSpace_fin] at h3
  rw [hsum2]
  change 2 * Δ (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r‖) (x j - x k) = 4 / ‖x j - x k‖
  rw [h3, div_eq_mul_inv]; ring

/-- **Kato electron-electron cusp condition**: for any weak Coulomb eigenfunction $\psi$ with
real-analytic pair representation $\psi = \xi + \|x_j - x_k\|\eta$ on an open set
$\Omega \subseteq \mathrm{pairRegularSet}\,R\,j\,k$, we have $4\eta(x) = \xi(x)$ for every
pair-coalescence point $x \in \Omega \cap \{x_j = x_k\}$. -/
theorem pairRepresentation_kato_cusp {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) {j k : Fin N} (hjk : j ≠ k)
    {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_pair : Ω ⊆ pairRegularSet R j k)
    {ξ η : Config N → ℂ} (hξ : AnalyticOnNhd ℝ ξ Ω) (hη : AnalyticOnNhd ℝ η Ω)
    (hrep : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x) :
    ∀ x ∈ Ω ∩ pairCoincidenceSet j k, 4 * η x = ξ x := by
  classical
  let ψ' : Config N → ℂ := fun x ↦ if x ∈ Ω then ξ x + (‖x j - x k‖ : ℂ) * η x else ψ x
  have hψ'_ae : ψ' =ᵐ[volume] ψ := by
    have h_in : ψ' =ᵐ[volume.restrict Ω] ψ := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet, hrep] with x hx hrx
      simp [ψ', hx, hrx]
    have h_out : ψ' =ᵐ[volume.restrict Ωᶜ] ψ := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet.compl] with x hx
      have hx' : x ∉ Ω := hx
      simp [ψ', hx']
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x | ψ' x ≠ ψ x} ⊆ ({x ∈ Ω | ψ' x ≠ ψ x} ∪ {x ∈ Ωᶜ | ψ' x ≠ ψ x}) := fun x hx ↦ by
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl ⟨hxΩ, hx⟩
      · exact Or.inr ⟨hxΩ, hx⟩
    have h1 : volume {x ∈ Ω | ψ' x ≠ ψ x} = 0 := by
      have h := ae_iff.mp h_in
      rwa [Measure.restrict_apply' hΩ.measurableSet, Set.inter_comm] at h
    have h2 : volume {x ∈ Ωᶜ | ψ' x ≠ ψ x} = 0 := by
      have h := ae_iff.mp h_out
      rwa [Measure.restrict_apply' hΩ.measurableSet.compl, Set.inter_comm] at h
    exact measure_mono_null hsub (measure_union_null h1 h2)
  have hψ' : IsWeakCoulombEigenfunction R Z E ψ' := hψ.congr_ae hψ'_ae.symm
  let U : Set (Config N) := Ω \ pairCoincidenceSet j k
  have hU_open : IsOpen U := hΩ.sdiff (isClosed_pairCoincidenceSet j k)
  have hU_reg : U ⊆ regularSet N R := fun x ⟨hxΩ, hx_ne⟩ ↦ by
    have hpr := (mem_pairRegularSet R j k x).mp (hΩ_pair hxΩ)
    rw [mem_regularSet]
    refine ⟨hpr.1, fun a b hab h ↦ ?_⟩
    by_cases hset : ({a, b} : Set (Fin N)) = {j, k}
    · have : (a = j ∧ b = k) ∨ (a = k ∧ b = j) := by
        have ha : a ∈ ({j, k} : Set (Fin N)) := hset ▸ mem_insert a {b}
        have hb : b ∈ ({j, k} : Set (Fin N)) := hset ▸ mem_insert_of_mem a (mem_singleton b)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx_ne (by simpa [mem_pairCoincidenceSet] using h)
      · exact hx_ne (by simpa [mem_pairCoincidenceSet] using h.symm)
    · exact hpr.2 a b hab hset h
  have hψ'_cd : ContDiffOn ℝ 2 ψ' U := by
    have hnorm_cd : ContDiffOn ℝ 2 (fun x : Config N ↦ (‖x j - x k‖ : ℂ)) U := fun x hx ↦ by
      let L : Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j -
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) k
      have hne : x j - x k ≠ 0 := sub_ne_zero.mpr (by simpa [U, mem_pairCoincidenceSet] using hx.2)
      have h1 : ContDiffAt ℝ 2 (fun y : Config N ↦ ‖y j - y k‖) x :=
        (contDiffAt_norm ℝ hne).comp x L.contDiff.contDiffAt
      exact ((Complex.ofRealCLM.contDiff.contDiffAt).comp x h1).contDiffWithinAt
    have hrep_cd : ContDiffOn ℝ 2 (fun x ↦ ξ x + (‖x j - x k‖ : ℂ) * η x) U :=
      ((hξ.mono Set.sdiff_subset).contDiffOn hU_open.uniqueDiffOn).add
        (hnorm_cd.mul ((hη.mono Set.sdiff_subset).contDiffOn hU_open.uniqueDiffOn))
    exact hrep_cd.congr fun x hx ↦ by simp [ψ', hx.1]
  have hcl := hψ'.eqOn_classical hU_open hU_reg hψ'_cd
  rintro x₀ ⟨hx₀_Ω, hx₀_diag⟩
  rw [mem_pairCoincidenceSet] at hx₀_diag
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀_Ω
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  let v : Config N := updateParticle (updateParticle 0 j e₀) k (-e₀)
  have hv_j : v j = e₀ := by simp [v, updateParticle_of_ne _ hjk]
  have hv_k : v k = -e₀ := by simp [v]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : v j = 0 := by simp [h0]
    rw [hv_j] at this
    have h0n := congrArg norm this
    rw [he₀_norm, norm_zero] at h0n
    exact one_ne_zero h0n
  let δ : ℝ := r₀ / (2 * ‖v‖)
  have hδ : 0 < δ := by positivity
  let x_t : ℝ → Config N := fun t ↦ x₀ + t • v
  have hxt_in : ∀ t ∈ Ioo 0 δ, x_t t ∈ U := fun t ht ↦ by
    have hmem_ball : x_t t ∈ ball x₀ r₀ := by
      dsimp only [x_t]
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      have : t * ‖v‖ < δ * ‖v‖ := mul_lt_mul_of_pos_right ht.2 hv_norm_pos
      have hd : δ * ‖v‖ = r₀ / 2 := by dsimp [δ]; field_simp [hv_norm_pos.ne']
      linarith
    refine ⟨hball hmem_ball, ?_⟩
    rw [mem_pairCoincidenceSet]
    have hdiff : x_t t j - x_t t k = (2 * t) • e₀ := by
      simp only [x_t, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        hv_j, hv_k]
      ext c; simp [hx₀_diag]; ring
    intro h0
    rw [h0, sub_self, eq_comm, smul_eq_zero] at hdiff
    rcases hdiff with h2t | he0
    · linarith [ht.1]
    · have : ‖e₀‖ = 0 := by simp [he0]
      linarith [he₀_norm]
  have hnorm_xt : ∀ t > 0, ‖x_t t j - x_t t k‖ = 2 * t := fun t ht ↦ by
    have hdiff : x_t t j - x_t t k = (2 * t) • e₀ := by
      simp only [x_t, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        hv_j, hv_k]
      ext c; simp [hx₀_diag]; ring
    rw [hdiff, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hL_cont : Continuous (fun t : ℝ ↦ x_t t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hΔ_xt : ∀ t ∈ Ioo 0 δ,
      ((t : ℝ) : ℂ) * Δ ψ' (x_t t) =
        ((t : ℝ) : ℂ) * Δ ξ (x_t t) +
        (2 : ℂ) * η (x_t t) +
        ((t : ℝ) : ℂ) * ((2 : ℂ) * ⟪∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t),
          ∇ (fun y ↦ (η y).re) (x_t t)⟫_ℝ +
          Complex.I * ((2 : ℂ) * ⟪∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t),
            ∇ (fun y ↦ (η y).im) (x_t t)⟫_ℝ) +
          ((2 * t : ℝ) : ℂ) * Δ η (x_t t)) := fun t ht ↦ by
    -- Compute Δ ψ' = Δ ξ + Δ (‖x j - x k‖ * η) on nhds of x_t t inside U
    let x := x_t t
    have hxU : x ∈ U := hxt_in t ht
    have hev : ψ' =ᶠ[𝓝 x] fun y ↦ ξ y + (‖y j - y k‖ : ℂ) * η y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hxU, fun y hy ↦ by
        simp [ψ', hy.1]⟩
    have hξ_cd : ContDiffAt ℝ 2 ξ x := (hξ x hxU.1).contDiffAt
    have hη_cd : ContDiffAt ℝ 2 η x := (hη x hxU.1).contDiffAt
    have hne_x : x j ≠ x k := by simpa [U, mem_pairCoincidenceSet] using hxU.2
    have hnorm_cd : ContDiffAt ℝ 2 (fun y : Config N ↦ ‖y j - y k‖) x := by
      let L : Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j -
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) k
      exact (contDiffAt_norm ℝ (sub_ne_zero.mpr hne_x)).comp x L.contDiff.contDiffAt
    have hprod_cd : ContDiffAt ℝ 2 (fun y : Config N ↦ (‖y j - y k‖ : ℂ) * η y) x :=
      ((Complex.ofRealCLM.contDiff.contDiffAt).comp x hnorm_cd).mul hη_cd
    rw [(laplacian_congr_nhds hev).eq_of_nhds]
    change ((t : ℝ) : ℂ) * Δ (ξ + fun y : Config N ↦ (‖y j - y k‖ : ℂ) * η y) x = _
    rw [hξ_cd.laplacian_add hprod_cd]
    have hre_cd : ContDiffAt ℝ 2 (fun y ↦ (η y).re) x :=
      (Complex.reCLM.contDiff.contDiffAt).comp x hη_cd
    have him_cd : ContDiffAt ℝ 2 (fun y ↦ (η y).im) x :=
      (Complex.imCLM.contDiff.contDiffAt).comp x hη_cd
    have hΔ_prod : Δ (fun y : Config N ↦ (‖y j - y k‖ : ℂ) * η y) x =
        ((Δ (fun y : Config N ↦ ‖y j - y k‖) x : ℝ) : ℂ) * η x +
          ((2 : ℂ) * ⟪∇ (fun y : Config N ↦ ‖y j - y k‖) x, ∇ (fun y ↦ (η y).re) x⟫_ℝ +
          Complex.I * ((2 : ℂ) * ⟪∇ (fun y : Config N ↦ ‖y j - y k‖) x,
            ∇ (fun y ↦ (η y).im) x⟫_ℝ)) +
          ((‖x j - x k‖ : ℂ)) * Δ η x := by
      have hre_part := hnorm_cd.laplacian_fun_mul hre_cd
      have him_part := hnorm_cd.laplacian_fun_mul him_cd
      have hsplit : (fun y : Config N ↦ (‖y j - y k‖ : ℂ) * η y) =
          fun y ↦ ((‖y j - y k‖ * (η y).re : ℝ) : ℂ) +
            Complex.I * ((‖y j - y k‖ * (η y).im : ℝ) : ℂ) := funext fun y ↦ by
        apply Complex.ext <;> simp
      have hsplit_η : η = fun y ↦ ((η y).re : ℂ) + Complex.I * ((η y).im : ℂ) :=
        funext fun y ↦ Complex.ext (by simp) (by simp)
      rw [hsplit]
      have h1_cd : ContDiffAt ℝ 2 (fun y : Config N ↦ ((‖y j - y k‖ * (η y).re : ℝ) : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.contDiffAt).comp x (hnorm_cd.mul hre_cd)
      have h2_cd : ContDiffAt ℝ 2 (fun y : Config N ↦ Complex.I *
          ((‖y j - y k‖ * (η y).im : ℝ) : ℂ)) x :=
        contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt).comp x (hnorm_cd.mul him_cd))
      change Δ ((fun y : Config N ↦ ((‖y j - y k‖ * (η y).re : ℝ) : ℂ)) +
          fun y : Config N ↦ Complex.I * ((‖y j - y k‖ * (η y).im : ℝ) : ℂ)) x = _
      rw [h1_cd.laplacian_add h2_cd,
        show (fun y : Config N ↦ ((‖y j - y k‖ * (η y).re : ℝ) : ℂ)) =
          Complex.ofRealCLM ∘ (fun y ↦ ‖y j - y k‖ * (η y).re) from rfl,
        (hnorm_cd.mul hre_cd).laplacian_CLM_comp_left (l := Complex.ofRealCLM),
        show (fun y : Config N ↦ Complex.I * ((‖y j - y k‖ * (η y).im : ℝ) : ℂ)) =
          (Complex.I • Complex.ofRealCLM) ∘ (fun y ↦ ‖y j - y k‖ * (η y).im) from by
          ext y; simp [smul_eq_mul],
        (hnorm_cd.mul him_cd).laplacian_CLM_comp_left (l := Complex.I • Complex.ofRealCLM),
        Function.comp_apply, Function.comp_apply, hre_part, him_part]
      have hΔη_split : Δ η x = ((Δ (fun y ↦ (η y).re) x : ℝ) : ℂ) +
          Complex.I * ((Δ (fun y ↦ (η y).im) x : ℝ) : ℂ) := by
        conv_lhs => rw [hsplit_η]
        have hc1 : ContDiffAt ℝ 2 (fun y ↦ ((η y).re : ℂ)) x :=
          (Complex.ofRealCLM.contDiff.contDiffAt).comp x hre_cd
        have hc2 : ContDiffAt ℝ 2 (fun y ↦ Complex.I * ((η y).im : ℂ)) x :=
          contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt).comp x him_cd)
        change Δ ((fun y : Config N ↦ ((η y).re : ℂ)) +
            fun y : Config N ↦ Complex.I * ((η y).im : ℂ)) x = _
        rw [hc1.laplacian_add hc2,
          show (fun y ↦ ((η y).re : ℂ)) = Complex.ofRealCLM ∘ (fun y ↦ (η y).re) from rfl,
          hre_cd.laplacian_CLM_comp_left (l := Complex.ofRealCLM),
          show (fun y ↦ Complex.I * ((η y).im : ℂ)) =
            (Complex.I • Complex.ofRealCLM) ∘ (fun y ↦ (η y).im) from by ext y; simp,
          him_cd.laplacian_CLM_comp_left (l := Complex.I • Complex.ofRealCLM)]
        simp [Function.comp_apply, smul_eq_mul]
      rw [hΔη_split]
      conv_rhs => rw [← Complex.re_add_im (η x)]
      simp only [Complex.ofRealCLM_apply, smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hΔ_prod, laplacian_norm_sub_particle hjk hne_x, hnorm_xt t ht.1]
    have h4t : ((t : ℝ) : ℂ) * (((4 / (2 * t) : ℝ) : ℂ) * η x) = (2 : ℂ) * η x := by
      have ht0 : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast; field_simp [ht0]; ring
    rw [mul_add, mul_add, mul_add, h4t]
    ring
  have hgrad_norm_bnd : ∀ t ∈ Ioo 0 δ,
      ‖∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t)‖ ≤ Real.sqrt 2 := fun t ht ↦ by
    have hne : x_t t j - x_t t k ≠ 0 := by
      have h := hxt_in t ht
      exact sub_ne_zero.mpr (by simpa [U, mem_pairCoincidenceSet] using h.2)
    let L : Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j -
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) k
    have hL_norm : ‖L‖ ≤ Real.sqrt 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
      have hsq : ‖y j - y k‖ ^ 2 ≤ 2 * (‖y j‖ ^ 2 + ‖y k‖ ^ 2) := by
        have htri : ‖y j - y k‖ ≤ ‖y j‖ + ‖y k‖ := norm_sub_le _ _
        nlinarith [norm_nonneg (y j), norm_nonneg (y k), sq_nonneg (‖y j‖ - ‖y k‖),
          norm_nonneg (y j - y k)]
      have hsum : ‖y j‖ ^ 2 + ‖y k‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) y,
          ← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin N))),
          Finset.sum_pair hjk]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 : ‖L y‖ ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have : L y = y j - y k := rfl
        rw [this]
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (L y)),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg y))]
      exact Real.sqrt_le_sqrt h2
    have hfd := (hasFDerivAt_norm_of_ne hne).comp (x_t t) L.hasFDerivAt
    have heq : (fun y : Config N ↦ ‖y j - y k‖) = (fun y ↦ ‖y‖) ∘ L := rfl
    rw [norm_gradient_eq_norm_fderiv, heq, hfd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖(‖x_t t j - x_t t k‖⁻¹ • innerSL ℝ (x_t t j - x_t t k))‖ = 1 := by
      rw [norm_smul, innerSL_apply_norm, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hne).ne']
    rw [h1, one_mul]
    exact hL_norm
  have hlim_rhs : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) * (((coulombPotential R Z (x_t t) : ℂ) -
      (E : ℂ)) * ψ' (x_t t))) (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * ξ x₀)) := by
    have hxt0 : Tendsto x_t (𝓝[>] 0) (𝓝 x₀) := by
      have hc : Continuous x_t := hL_cont
      simpa [x_t] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hsm_cont : ContinuousAt (coulombPotentialSmoothPair R Z j k) x₀ :=
      ((analyticOnNhd_coulombPotentialSmoothPair R Z j k x₀
        (hΩ_pair hx₀_Ω)).continuousAt).comp continuousAt_id
    have hξ_cont : ContinuousAt ξ x₀ := (hξ x₀ hx₀_Ω).continuousAt
    have hη_cont : ContinuousAt η x₀ := (hη x₀ hx₀_Ω).continuousAt
    have hpot_lim : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) * ((coulombPotential R Z (x_t t) : ℂ) -
        (E : ℂ))) (𝓝[>] 0) (𝓝 (1 / 2 : ℂ)) := by
      have hev : (fun t : ℝ ↦ ((t : ℝ) : ℂ) * ((coulombPotential R Z (x_t t) : ℂ) - (E : ℂ))) =ᶠ[
          𝓝[>] 0] fun t ↦ (1 / 2 : ℂ) +
            ((t : ℝ) : ℂ) * ((coulombPotentialSmoothPair R Z j k (x_t t) - E : ℝ) : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [coulombPotential_eq_smoothPair_add R Z hjk (x_t t), hnorm_xt t ht]
        have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast; field_simp [htC]; ring
      refine Tendsto.congr' hev.symm ?_
      have ht0 : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hW0 : Tendsto (fun t : ℝ ↦
          ((coulombPotentialSmoothPair R Z j k (x_t t) - E : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 ((coulombPotentialSmoothPair R Z j k x₀ - E : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto).comp
          ((hsm_cont.tendsto.comp hxt0).sub tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (ht0.mul hW0)
    have hψ_lim : Tendsto (fun t : ℝ ↦ ψ' (x_t t)) (𝓝[>] 0) (𝓝 (ξ x₀)) := by
      have hev : (fun t : ℝ ↦ ψ' (x_t t)) =ᶠ[𝓝[>] 0]
          fun t ↦ ξ (x_t t) + ((2 * t : ℝ) : ℂ) * η (x_t t) := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        simp [ψ', (hxt_in t ht).1, hnorm_xt t ht.1]
      refine Tendsto.congr' hev.symm ?_
      have h2t : Tendsto (fun t : ℝ ↦ ((2 * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
        have hc : Continuous (fun t : ℝ ↦ ((2 * t : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hξ_cont.tendsto.comp hxt0).add (h2t.mul (hη_cont.tendsto.comp hxt0))
    simpa [mul_assoc] using hpot_lim.mul hψ_lim
  have hlim_lhs : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) * Δ ψ' (x_t t)) (𝓝[>] 0)
      (𝓝 ((2 : ℂ) * η x₀)) := by
    have hxt0 : Tendsto x_t (𝓝[>] 0) (𝓝 x₀) := by
      simpa [x_t] using (hL_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hξ_cd_Ω : ContDiffOn ℝ ∞ ξ Ω := hξ.contDiffOn hΩ.uniqueDiffOn
    have hη_cd_Ω : ContDiffOn ℝ ∞ η Ω := hη.contDiffOn hΩ.uniqueDiffOn
    have hΔ_cont : ∀ {f : Config N → ℂ}, ContDiffOn ℝ ∞ f Ω →
        ContinuousAt (Δ f) x₀ := fun {f} hf ↦
      ((hf.of_le (by simp)).continuousOn_laplacian hΩ x₀ hx₀_Ω).continuousAt (hΩ.mem_nhds hx₀_Ω)
    have hΔξ_lim : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) * Δ ξ (x_t t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht0.mul (((hΔ_cont hξ_cd_Ω).tendsto).comp hxt0)
    have hΔη_lim : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) * (((2 * t : ℝ) : ℂ) * Δ η (x_t t)))
        (𝓝[>] 0) (𝓝 0) := by
      have h2t : Tendsto (fun t : ℝ ↦ ((2 * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
        have hc : Continuous (fun t : ℝ ↦ ((2 * t : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht0.mul (h2t.mul (((hΔ_cont hη_cd_Ω).tendsto).comp hxt0))
    have hη_cont : ContinuousAt η x₀ := (hη x₀ hx₀_Ω).continuousAt
    have hη_lim : Tendsto (fun t : ℝ ↦ (2 : ℂ) * η (x_t t)) (𝓝[>] 0) (𝓝 ((2 : ℂ) * η x₀)) :=
      tendsto_const_nhds.mul (hη_cont.tendsto.comp hxt0)
    have hgrad_cont : ∀ {g : Config N → ℝ}, ContDiffOn ℝ ∞ g Ω →
        ContinuousAt (∇ g) x₀ := fun {g} hg ↦ by
      have hc : ContinuousOn (∇ g) Ω :=
        ((InnerProductSpace.toDual ℝ (Config N)).symm.continuous.comp_continuousOn
          ((hg.fderiv_of_isOpen hΩ (m := 1) (by simp)).continuousOn)).congr fun z _ ↦ rfl
      exact (hc x₀ hx₀_Ω).continuousAt (hΩ.mem_nhds hx₀_Ω)
    have hre_cd_Ω : ContDiffOn ℝ ∞ (fun y ↦ (η y).re) Ω :=
      Complex.reCLM.contDiff.comp_contDiffOn hη_cd_Ω
    have him_cd_Ω : ContDiffOn ℝ ∞ (fun y ↦ (η y).im) Ω :=
      Complex.imCLM.contDiff.comp_contDiffOn hη_cd_Ω
    have hcross_lim : ∀ {g : Config N → ℝ}, ContDiffOn ℝ ∞ g Ω →
        Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) *
          ((2 : ℂ) * (⟪∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t), ∇ g (x_t t)⟫_ℝ : ℂ)))
          (𝓝[>] 0) (𝓝 0) := fun {g} hg ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbnd_g : Tendsto (fun t : ℝ ↦ |t| * (2 * Real.sqrt 2 * ‖∇ g (x_t t)‖))
          (𝓝[>] 0) (𝓝 0) := by
        have ht_abs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[>] 0) (𝓝 0) :=
          (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
        have hgn : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt 2 * ‖∇ g (x_t t)‖) (𝓝[>] 0)
            (𝓝 (2 * Real.sqrt 2 * ‖∇ g x₀‖)) :=
          tendsto_const_nhds.mul ((hgrad_cont hg).norm.tendsto.comp hxt0)
        simpa using ht_abs.mul hgn
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbnd_g
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t))
        (∇ g (x_t t))
      have hgn := hgrad_norm_bnd t ht
      calc |t| * (2 * |⟪∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t), ∇ g (x_t t)⟫_ℝ|)
          ≤ |t| * (2 * (‖∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t)‖ * ‖∇ g (x_t t)‖)) := by
            gcongr
        _ ≤ |t| * (2 * (Real.sqrt 2 * ‖∇ g (x_t t)‖)) := by gcongr
        _ = |t| * (2 * Real.sqrt 2 * ‖∇ g (x_t t)‖) := by ring
    have hcomb : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) * Δ ξ (x_t t) + (2 : ℂ) * η (x_t t) +
        ((t : ℝ) : ℂ) * ((2 : ℂ) * ⟪∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t),
          ∇ (fun y ↦ (η y).re) (x_t t)⟫_ℝ +
          Complex.I * ((2 : ℂ) * ⟪∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t),
            ∇ (fun y ↦ (η y).im) (x_t t)⟫_ℝ) +
          ((2 * t : ℝ) : ℂ) * Δ η (x_t t))) (𝓝[>] 0) (𝓝 ((2 : ℂ) * η x₀)) := by
      have hre := hcross_lim hre_cd_Ω
      have him : Tendsto (fun t : ℝ ↦ Complex.I * (((t : ℝ) : ℂ) * ((2 : ℂ) *
          (⟪∇ (fun y : Config N ↦ ‖y j - y k‖) (x_t t),
            ∇ (fun y ↦ (η y).im) (x_t t)⟫_ℝ : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := Complex.I)).mul (hcross_lim him_cd_Ω)
      have htot := (hΔξ_lim.add hη_lim).add ((hre.add him).add hΔη_lim)
      simp only [zero_add, add_zero] at htot
      refine htot.congr fun t ↦ ?_
      ring
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact (hΔ_xt t ht).symm
  have hlim_eq : Tendsto (fun t : ℝ ↦ ((t : ℝ) : ℂ) * Δ ψ' (x_t t)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℂ) * ξ x₀)) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have heq := hcl (x_t t) (hxt_in t ht)
    have h1 : Δ ψ' (x_t t) = ((coulombPotential R Z (x_t t) : ℂ) - (E : ℂ)) * ψ' (x_t t) := by
      linear_combination -heq
    rw [h1]
  have hfin := tendsto_nhds_unique hlim_lhs hlim_eq
  linear_combination 2 * hfin

end SymmetryAndKatoCusp

/-! ### Section 4: Global Glued Electron–Nucleus Real-Analytic Representation (`prop:repr`) -/

section NuclearGlobalRepresentation

private lemma exists_local_nuclearRepresentation_real {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℝ}
    (hψ : IsWeakCoulombEigenfunction R Z E (fun x ↦ (ψ x : ℂ)))
    (j : Fin N) (l : Fin M) {x₀ : Config N} (hx₀ : x₀ ∈ nuclearDiagonalSet R j l) :
    ∃ r > 0, ball x₀ r ⊆ nuclearRegularSet R j l ∧
      ∃ ξ η : Config N → ℝ,
        AnalyticOnNhd ℝ ξ (ball x₀ r) ∧ AnalyticOnNhd ℝ η (ball x₀ r) ∧
        (ψ =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ ξ x + ‖x j - R l‖ * η x) := by
  obtain ⟨u, hu_ae⟩ := hψ.exists_wkp_two_real
  let u1 : W1p (volume : Measure (Config N)) ⊤ 2 := Wkp.lowerOrder 1 u
  have hu1_ae : (W1p.value u1 : Config N → ℝ) =ᵐ[volume] ψ := by
    rw [Wkp.value_lowerOrder_one]; exact hu_ae
  have hu1_eig : IsWeakCoulombEigenfunction R Z E (fun x ↦ (W1p.value u1 x : ℂ)) :=
    hψ.congr_ae (hu1_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hvar := (isWeakCoulombEigenfunction_w1p_iff R Z E u1).mp hu1_eig
  let e : Config N ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) := nuclearIsoEquiv R j l
  let Unuc : Opens (Config N) := ⟨nuclearRegularSet R j l, isOpen_nuclearRegularSet R j l⟩
  let Ωiso : Opens (EuclideanSpace ℝ (Fin (3 + 3 * (N - 1)))) :=
    ⟨e '' nuclearRegularSet R j l, e.toHomeomorph.isOpenMap _ (isOpen_nuclearRegularSet R j l)⟩
  have h_pre : (Ωiso : Set (EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))))) =
      e.symm ⁻¹' (Unuc : Set _) := by
    ext y
    simp only [Ωiso, Unuc, Opens.coe_mk, mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  let uPair : W1p (volume : Measure (Config N)) Unuc 2 := W1p.restrictL (le_top : Unuc ≤ ⊤) u1
  let w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))))) Ωiso 2 :=
    W1p.compAffineIsometryEquivL e.symm h_pre uPair
  let c_iso : ℝ := -nuclearChargeAt R Z l
  let W_iso : EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) → ℝ :=
    fun y ↦ coulombPotentialSmoothNuclear R Z j l (e.symm y) - E
  have hx₀_nuc : x₀ ∈ nuclearRegularSet R j l := (mem_nuclearDiagonalSet R j l x₀).mp hx₀ |>.1
  have hy₀_mem : e x₀ ∈ (Ωiso : Set _) := mem_image_of_mem e hx₀_nuc
  let y₀ : EuclideanSpace ℝ (Fin (3 * (N - 1))) := projY (e x₀)
  have hy₀_eq : pair3d 0 y₀ = e x₀ := by
    rw [← pair3d_proj (e x₀)]
    have hp0 : proj3 (e x₀) = 0 := ((nuclearIsoEquiv_mem_nuclearDiagonalSet_iff R j l x₀).mp hx₀).1
    rw [hp0]
  have hy₀_in : pair3d 0 y₀ ∈ (Ωiso : Set _) := hy₀_eq ▸ hy₀_mem
  have hW_an : AnalyticAt ℝ W_iso (pair3d 0 y₀) := by
    rw [hy₀_eq]
    have hsm := analyticOnNhd_coulombPotentialSmoothNuclear R Z j l x₀ hx₀_nuc
    exact ((hsm.comp_of_eq (analyticAt_nuclearIsoEquiv_symm R j l (e x₀))
      (e.symm_apply_apply x₀)).sub analyticAt_const)
  have hw_pde : ∀ φ : 𝓓(Ωiso, ℝ),
      (∫ y in Ωiso, ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ) +
        (∫ y in Ωiso, (c_iso / ‖proj3 y‖ + W_iso y) * W1p.value w y * φ y) = 0 := by
    intro φ
    have he_fun : (e : Config N → EuclideanSpace ℝ (Fin (3 + 3 * (N - 1)))) =
        fun z ↦ e.linearIsometryEquiv.toContinuousLinearMap z + e 0 := funext fun z ↦ by
      have h := e.map_vadd (0 : Config N) z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    have he_cd : ContDiff ℝ ∞ (e : Config N → EuclideanSpace ℝ (Fin (3 + 3 * (N - 1)))) := by
      rw [he_fun]
      exact e.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const
    let ψt : 𝓓(Unuc, ℝ) :=
      ⟨φ ∘ e, φ.contDiff.comp he_cd,
        φ.hasCompactSupport.comp_homeomorph e.toHomeomorph, fun x hx ↦ by
          have hy' : e x ∈ tsupport (φ : _ → ℝ) := by
            have hx' : x ∈ tsupport ((φ : _ → ℝ) ∘ e.toHomeomorph) := hx
            rwa [tsupport_comp_eq_preimage] at hx'
          have hmem : e x ∈ (Ωiso : Set _) := φ.tsupport_subset hy'
          simpa [h_pre, e.symm_apply_apply] using hmem⟩
    have hgrad_transport : (∫ y in Ωiso, ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ) =
        ∫ x in Unuc, ⟪W1p.gradient uPair x, ∇ (ψt : Config N → ℝ) x⟫_ℝ := by
      have hgw := W1p.gradient_compAffineIsometryEquivL_ae e.symm h_pre uPair
      have he_fderiv : ∀ x, fderiv ℝ (e : Config N → _) x =
          e.linearIsometryEquiv.toContinuousLinearMap := fun x ↦ by
        have h : HasFDerivAt (fun z ↦ e.linearIsometryEquiv.toContinuousLinearMap z + e 0)
            (e.linearIsometryEquiv.toContinuousLinearMap + 0) x :=
          (e.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt (x := x)).add
            (hasFDerivAt_const (e 0) x)
        rw [add_zero] at h
        rw [he_fun]; exact h.fderiv
      have hgrad_ψt : ∀ x, ∇ (ψt : Config N → ℝ) x =
          e.linearIsometryEquiv.symm (∇ (φ : _ → ℝ) (e x)) := fun x ↦ by
        apply (InnerProductSpace.toDual ℝ (Config N)).injective
        ext v
        have hfd : fderiv ℝ (ψt : Config N → ℝ) x =
            (fderiv ℝ (φ : _ → ℝ) (e x)).comp e.linearIsometryEquiv.toContinuousLinearMap := by
          change fderiv ℝ (φ ∘ e) x = _
          rw [fderiv_comp x (φ.contDiff.differentiable (by simp) (e x))
            (he_cd.differentiable (by simp) x), he_fderiv]
        rw [gradient, (InnerProductSpace.toDual ℝ (Config N)).apply_symm_apply, hfd,
          ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
          ← e.linearIsometryEquiv.inner_map_map
            (e.linearIsometryEquiv.symm (∇ (φ : _ → ℝ) (e x))) v,
          e.linearIsometryEquiv.apply_symm_apply, gradient,
          InnerProductSpace.toDual_symm_apply]
        rfl
      have heq1 : (∫ y in Ωiso, ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ) =
          ∫ y in Ωiso, ⟪W1p.gradient uPair (e.symm y), ∇ (ψt : Config N → ℝ) (e.symm y)⟫_ℝ := by
        refine setIntegral_congr_ae Ωiso.isOpen.measurableSet ?_
        filter_upwards [(ae_restrict_iff' Ωiso.isOpen.measurableSet).mp hgw] with y hy hyΩ
        rw [hy hyΩ, hgrad_ψt (e.symm y), e.apply_symm_apply]
        have hlin : (e.symm).linearIsometryEquiv.symm = e.linearIsometryEquiv := rfl
        rw [hlin, e.linearIsometryEquiv.inner_map_eq_flip]
      rw [heq1, h_pre, ← (measurePreserving_nuclearIsoEquiv_symm R j l).setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding
        (fun x ↦ ⟪W1p.gradient uPair x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) (Unuc : Set _)]
    have hmass_transport : (∫ y in Ωiso, (c_iso / ‖proj3 y‖ + W_iso y) * W1p.value w y * φ y) =
        ∫ x in Unuc, (coulombPotential R Z x - E) * W1p.value uPair x * ψt x := by
      have hval_w := W1p.value_compAffineIsometryEquivL_ae e.symm h_pre uPair
      have heq1 : (∫ y in Ωiso, (c_iso / ‖proj3 y‖ + W_iso y) * W1p.value w y * φ y) =
          ∫ y in Ωiso, (coulombPotential R Z (e.symm y) - E) *
            W1p.value uPair (e.symm y) * ψt (e.symm y) := by
        refine setIntegral_congr_ae Ωiso.isOpen.measurableSet ?_
        filter_upwards [(ae_restrict_iff' Ωiso.isOpen.measurableSet).mp hval_w] with y hy hyΩ
        have hψt_y : ψt (e.symm y) = φ y := by
          change φ (e (e.symm y)) = φ y; rw [e.apply_symm_apply]
        have hpot : c_iso / ‖proj3 y‖ + W_iso y = coulombPotential R Z (e.symm y) - E := by
          have h1 : proj3 y = (e.symm y) j - R l := by
            simpa [e] using proj3_nuclearIsoEquiv R j l (e.symm y)
          rw [h1, coulombPotential_eq_smoothNuclear_add R Z j l (e.symm y)]
          dsimp only [c_iso, W_iso]; ring
        rw [hy hyΩ, hψt_y, hpot]
      rw [heq1, h_pre, ← (measurePreserving_nuclearIsoEquiv_symm R j l).setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding
        (fun x ↦ (coulombPotential R Z x - E) * W1p.value uPair x * ψt x) (Unuc : Set _)]
    rw [hgrad_transport, hmass_transport]
    let ψ_top : 𝓓((⊤ : Opens (Config N)), ℝ) :=
      ⟨ψt, ψt.contDiff, ψt.hasCompactSupport, subset_univ _⟩
    let v_top := W1p.ofTestFunctionₗ volume (⊤ : Opens (Config N)) 2 ψ_top
    have hvar_ψ := hvar v_top
    have hv_top_val : (W1p.value v_top : Config N → ℝ) =ᵐ[volume] ψt := by
      change (W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens (Config N)) 2 ψ_top) :
        Config N → ℝ) =ᵐ[volume] (ψ_top : Config N → ℝ)
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.value_ofTestFunctionₗ_top_ae (p := 2) ψ_top
    have hv_top_grad :
        (W1p.gradient v_top : Config N → Config N) =ᵐ[volume] ∇ (ψt : Config N → ℝ) := by
      change (W1p.gradient (W1p.ofTestFunctionₗ volume (⊤ : Opens (Config N)) 2 ψ_top) :
        Config N → Config N) =ᵐ[volume] ∇ (ψ_top : Config N → ℝ)
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ_top
    have huPair_val : (W1p.value uPair : Config N → ℝ) =ᵐ[volume.restrict Unuc] W1p.value u1 :=
      W1p.value_restrictL_ae (le_top : Unuc ≤ ⊤) u1
    have huPair_grad : (W1p.gradient uPair : Config N → Config N) =ᵐ[volume.restrict Unuc]
        W1p.gradient u1 :=
      W1p.gradient_restrictL_ae (le_top : Unuc ≤ ⊤) u1
    have h_univ_grad : (∫ x in Unuc, ⟪W1p.gradient uPair x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
        ∫ x : Config N, ⟪W1p.gradient u1 x, W1p.gradient v_top x⟫_ℝ := by
      have h1 : (∫ x in Unuc, ⟪W1p.gradient uPair x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
          ∫ x in Unuc, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ :=
        setIntegral_congr_ae Unuc.isOpen.measurableSet
          ((ae_restrict_iff' Unuc.isOpen.measurableSet).mp huPair_grad |>.mono
            fun x hx hxU ↦ by rw [hx hxU])
      have h2 : (∫ x in Unuc, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
          ∫ x : Config N, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hx_supp : x ∉ tsupport (ψt : Config N → ℝ) := fun hs ↦ hx (ψt.tsupport_subset hs)
        have hgr0 : ∇ (ψt : Config N → ℝ) x = 0 := by
          have hev : (ψt : Config N → ℝ) =ᶠ[𝓝 x] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp hx_supp
          rw [gradient, hev.fderiv_eq]; simp
        simp [hgr0]
      rw [h1, h2]
      exact integral_congr_ae (hv_top_grad.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    have h_univ_mass : (∫ x in Unuc, (coulombPotential R Z x - E) * W1p.value uPair x * ψt x) =
        (∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * W1p.value v_top x) -
          E * ∫ x : Config N, W1p.value u1 x * W1p.value v_top x := by
      have h1 : (∫ x in Unuc, (coulombPotential R Z x - E) * W1p.value uPair x * ψt x) =
          ∫ x in Unuc, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x :=
        setIntegral_congr_ae Unuc.isOpen.measurableSet
          ((ae_restrict_iff' Unuc.isOpen.measurableSet).mp huPair_val |>.mono
            fun x hx hxU ↦ by rw [hx hxU])
      have h2 : (∫ x in Unuc, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x) =
          ∫ x : Config N, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hx_supp : x ∉ tsupport (ψt : Config N → ℝ) := fun hs ↦ hx (ψt.tsupport_subset hs)
        rw [image_eq_zero_of_notMem_tsupport hx_supp, mul_zero]
      rw [h1, h2]
      have hI_VC := integrable_coulombPotential_mul_of_memLp R Z
        (Complex.ofRealCLM.comp_memLp' (W1p.memLp_value u1))
        (Complex.continuous_ofReal.comp ψt.contDiff.continuous)
        (ψt.hasCompactSupport.comp_left Complex.ofReal_zero)
      have hI_V : Integrable (fun x : Config N ↦ coulombPotential R Z x * W1p.value u1 x * ψt x)
          volume := by
        simpa [Complex.ofReal_mul] using Complex.reCLM.integrable_comp hI_VC
      have hI_E : Integrable (fun x : Config N ↦ W1p.value u1 x * ψt x) volume :=
        (W1p.memLp_value u1).integrable_mul
          (ψt.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) ψt.hasCompactSupport)
      have hsub : (∫ x : Config N, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x) =
          (∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * ψt x) -
            E * ∫ x : Config N, W1p.value u1 x * ψt x := by
        rw [← integral_const_mul, ← integral_sub hI_V (hI_E.const_mul E)]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hsub]
      congr 1
      · exact integral_congr_ae (hv_top_val.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      · congr 1; exact integral_congr_ae (hv_top_val.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h_univ_grad, h_univ_mass]
    linarith
  obtain ⟨r, hr, hsub_Om, ξ_iso, η_iso, hξ_an, hη_an, hw_ae⟩ :=
    exists_local_pairRepresentation_euc3d_real hy₀_in hW_an hw_pde
  rw [hy₀_eq] at hsub_Om hξ_an hη_an hw_ae
  let ξ : Config N → ℝ := fun x ↦ ξ_iso (e x)
  let η : Config N → ℝ := fun x ↦ η_iso (e x)
  refine ⟨r, hr, fun x hx ↦ ?_, ξ, η, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hex : e x ∈ ball (e x₀) r := by simpa [e.isometry.dist_eq] using hx
    have he_mem : e x ∈ (Ωiso : Set _) := hsub_Om hex
    simpa [h_pre, Unuc] using he_mem
  · exact (hξ_an (e x) (by simpa [e.isometry.dist_eq] using hx)).comp
      (analyticAt_nuclearIsoEquiv R j l x)
  · exact (hη_an (e x) (by simpa [e.isometry.dist_eq] using hx)).comp
      (analyticAt_nuclearIsoEquiv R j l x)
  · have hw_uPair : (W1p.value w : EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) → ℝ) =ᵐ[
          volume.restrict Ωiso] fun y ↦ W1p.value uPair (e.symm y) :=
      W1p.value_compAffineIsometryEquivL_ae e.symm h_pre uPair
    have h1 : (fun y ↦ W1p.value uPair (e.symm y)) =ᵐ[volume.restrict (ball (e x₀) r)]
        fun y ↦ ξ_iso y + ‖proj3 y‖ * η_iso y :=
      EventuallyEq.trans
        (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub_Om hw_uPair)) hw_ae
    have h2 : (fun x ↦ W1p.value uPair x) =ᵐ[volume.restrict (ball x₀ r)]
        fun x ↦ ξ x + ‖x j - R l‖ * η x := by
      have hq0 := (measurePreserving_nuclearIsoEquiv R j l).quasiMeasurePreserving.ae
        ((ae_restrict_iff' isOpen_ball.measurableSet).mp h1)
      refine (ae_restrict_iff' isOpen_ball.measurableSet).mpr ?_
      filter_upwards [hq0] with x hx hx_ball
      have hex_ball : e x ∈ ball (e x₀) r := by simpa [e.isometry.dist_eq] using hx_ball
      have hxv := hx hex_ball
      rw [e.symm_apply_apply] at hxv
      rw [hxv, show proj3 (e x) = x j - R l from proj3_nuclearIsoEquiv R j l x]
    have hsub_x : ball x₀ r ⊆ (Unuc : Set _) := fun x hx ↦ by
      have hex : e x ∈ ball (e x₀) r := by simpa [e.isometry.dist_eq] using hx
      simpa [h_pre, Unuc] using hsub_Om hex
    have hu_res : (W1p.value uPair : Config N → ℝ) =ᵐ[volume.restrict (ball x₀ r)] ψ :=
      EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset
          hsub_x (W1p.value_restrictL_ae (le_top : Unuc ≤ ⊤) u1))
        (ae_restrict_of_ae hu1_ae)
    exact hu_res.symm.trans h2

private lemma exists_nuclearRepresentation_real {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℝ}
    (hψ : IsWeakCoulombEigenfunction R Z E (fun x ↦ (ψ x : ℂ)))
    (j : Fin N) (l : Fin M) :
    ∃ Ω : Set (Config N), IsOpen Ω ∧ IsPreconnected Ω ∧
      nuclearDiagonalSet R j l ⊆ Ω ∧ Ω ⊆ nuclearRegularSet R j l ∧
      ∃ ξ η : Config N → ℝ, AnalyticOnNhd ℝ ξ Ω ∧ AnalyticOnNhd ℝ η Ω ∧
        (ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + ‖x j - R l‖ * η x) := by
  classical
  have hloc : ∀ x₀ : nuclearDiagonalSet R j l,
      ∃ r > 0, ball x₀.1 r ⊆ nuclearRegularSet R j l ∧
        ∃ ξ η : Config N → ℝ, AnalyticOnNhd ℝ ξ (ball x₀.1 r) ∧
          AnalyticOnNhd ℝ η (ball x₀.1 r) ∧
          (ψ =ᵐ[volume.restrict (ball x₀.1 r)] fun x ↦ ξ x + ‖x j - R l‖ * η x) :=
    fun x₀ ↦ exists_local_nuclearRepresentation_real hψ j l x₀.2
  choose r hr hsub ξ_loc η_loc hξ_an hη_an hrep using hloc
  let Ω : Set (Config N) := ⋃ x₀ : nuclearDiagonalSet R j l, ball x₀.1 (r x₀)
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun _ ↦ isOpen_ball
  have hΩ_diag : nuclearDiagonalSet R j l ⊆ Ω := fun x₀ hx₀ ↦
    mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, mem_ball_self (hr ⟨x₀, hx₀⟩)⟩
  have hΩ_nuc : Ω ⊆ nuclearRegularSet R j l := iUnion_subset fun x₀ ↦ hsub x₀
  have hΩ_conn : IsPreconnected Ω := by
    have hdiag_pc := isPreconnected_nuclearDiagonalSet R j l
    have hall : ∀ x₀ : nuclearDiagonalSet R j l,
        IsPreconnected (nuclearDiagonalSet R j l ∪ ball x₀.1 (r x₀)) := fun x₀ ↦
      hdiag_pc.union' ⟨x₀.1, x₀.2, mem_ball_self (hr x₀)⟩ (convex_ball x₀.1 (r x₀)).isPreconnected
    rw [show Ω = ⋃ x₀ : nuclearDiagonalSet R j l, (nuclearDiagonalSet R j l ∪ ball x₀.1 (r x₀)) by
      ext y; simp only [Ω, mem_iUnion, mem_union]; constructor
      · rintro ⟨x₀, hx₀⟩; exact ⟨x₀, Or.inr hx₀⟩
      · rintro ⟨x₀, hx₀ | hx₀⟩
        · exact ⟨⟨y, hx₀⟩, mem_ball_self (hr ⟨y, hx₀⟩)⟩
        · exact ⟨x₀, hx₀⟩]
    obtain ⟨x_base, hx_base⟩ := (isPathConnected_nuclearDiagonalSet R j l).nonempty
    exact isPreconnected_iUnion ⟨x_base, mem_iInter.mpr fun _ ↦ Or.inl hx_base⟩ hall
  have hoverlap : ∀ (x₀ x₁ : nuclearDiagonalSet R j l),
      EqOn (ξ_loc x₀) (ξ_loc x₁) (ball x₀.1 (r x₀) ∩ ball x₁.1 (r x₁)) ∧
      EqOn (η_loc x₀) (η_loc x₁) (ball x₀.1 (r x₀) ∩ ball x₁.1 (r x₁)) := fun x₀ x₁ ↦ by
    let V := ball x₀.1 (r x₀) ∩ ball x₁.1 (r x₁)
    by_cases hV : V.Nonempty
    · have hV_open : IsOpen V := isOpen_ball.inter isOpen_ball
      have hV_conn : IsPreconnected V :=
        ((convex_ball x₀.1 (r x₀)).inter (convex_ball x₁.1 (r x₁))).isPreconnected
      have hV_diag : (V ∩ nuclearCoincidenceSetAt j R l).Nonempty := by
        rcases hV with ⟨z, hz0, hz1⟩
        refine ⟨updateParticle z j (R l), ⟨?_, ?_⟩, by simp⟩
        · exact (dist_updateParticle_nuclear_le R j l
            ((mem_nuclearDiagonalSet R j l x₀.1).mp x₀.2).2 z).trans_lt (mem_ball.mp hz0)
        · exact (dist_updateParticle_nuclear_le R j l
            ((mem_nuclearDiagonalSet R j l x₁.1).mp x₁.2).2 z).trans_lt (mem_ball.mp hz1)
      have hae0 : (fun x ↦ ξ_loc x₀ x + ‖x j - R l‖ * η_loc x₀ x) =ᵐ[volume.restrict V] ψ :=
        EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_left (hrep x₀))
      have hae1 : (fun x ↦ ξ_loc x₁ x + ‖x j - R l‖ * η_loc x₁ x) =ᵐ[volume.restrict V] ψ :=
        EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_right (hrep x₁))
      exact nuclearRepresentation_unique_real R j l hV_open hV_conn hV_diag
        ((hξ_an x₀).mono inter_subset_left) ((hη_an x₀).mono inter_subset_left)
        ((hξ_an x₁).mono inter_subset_right) ((hη_an x₁).mono inter_subset_right)
        (hae0.trans hae1.symm)
    · rw [not_nonempty_iff_eq_empty] at hV
      exact ⟨by simp [V, hV], by simp [V, hV]⟩
  let ξ : Config N → ℝ := fun x ↦
    if hx : x ∈ Ω then ξ_loc (mem_iUnion.mp hx).choose x else 0
  let η : Config N → ℝ := fun x ↦
    if hx : x ∈ Ω then η_loc (mem_iUnion.mp hx).choose x else 0
  have hξ_agree : ∀ (x₀ : nuclearDiagonalSet R j l), EqOn ξ (ξ_loc x₀) (ball x₀.1 (r x₀)) :=
    fun x₀ x hx ↦ by
      have hxΩ : x ∈ Ω := mem_iUnion.mpr ⟨x₀, hx⟩
      dsimp only [ξ]
      simp only [hxΩ, ↓reduceDIte]
      exact (hoverlap _ x₀).1 ⟨(mem_iUnion.mp hxΩ).choose_spec, hx⟩
  have hη_agree : ∀ (x₀ : nuclearDiagonalSet R j l), EqOn η (η_loc x₀) (ball x₀.1 (r x₀)) :=
    fun x₀ x hx ↦ by
      have hxΩ : x ∈ Ω := mem_iUnion.mpr ⟨x₀, hx⟩
      dsimp only [ξ, η]
      simp only [hxΩ, ↓reduceDIte]
      exact (hoverlap _ x₀).2 ⟨(mem_iUnion.mp hxΩ).choose_spec, hx⟩
  have hξ_Ω : AnalyticOnNhd ℝ ξ Ω := fun x hx ↦ by
    obtain ⟨x₀, hx₀⟩ := mem_iUnion.mp hx
    have hev : ξ =ᶠ[𝓝 x] ξ_loc x₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀.1 (r x₀), isOpen_ball.mem_nhds hx₀,
        hξ_agree x₀⟩
    exact ((hξ_an x₀) x hx₀).congr hev.symm
  have hη_Ω : AnalyticOnNhd ℝ η Ω := fun x hx ↦ by
    obtain ⟨x₀, hx₀⟩ := mem_iUnion.mp hx
    have hev : η =ᶠ[𝓝 x] η_loc x₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀.1 (r x₀), isOpen_ball.mem_nhds hx₀,
        hη_agree x₀⟩
    exact ((hη_an x₀) x hx₀).congr hev.symm
  have h_ae_Ω : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + ‖x j - R l‖ * η x := by
    obtain ⟨t, ht_cnt, ht_eq⟩ := eq_open_union_countable
      (fun x₀ : nuclearDiagonalSet R j l ↦ ball x₀.1 (r x₀)) (fun _ ↦ isOpen_ball)
    rw [show Ω = ⋃ x₀ ∈ t, ball x₀.1 (r x₀) from ht_eq.symm]
    change ∀ᵐ x ∂volume.restrict (⋃ x₀ ∈ t, ball x₀.1 (r x₀)), ψ x = ξ x + ‖x j - R l‖ * η x
    rw [ae_restrict_biUnion_iff _ ht_cnt _]
    intro x₀ _
    filter_upwards [hrep x₀, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [hx, hξ_agree x₀ hxb, hη_agree x₀ hxb]
  exact ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_nuc, ξ, η, hξ_Ω, hη_Ω, h_ae_Ω⟩

/-- **Electron–nucleus coalescence real-analytic representation (`prop:repr`, $j = 0 / k = 0$,
$L^2$ version)**: for any weak Coulomb eigenfunction $\psi \in L^2(\mathrm{Config}\,N)$, any
electron index `j : Fin N`, and any nucleus index `l : Fin M`, there exist an open connected
neighborhood $\Omega$ with `nuclearDiagonalSet R j l ⊆ Ω ⊆ nuclearRegularSet R j l` and unique
real-analytic functions $\xi, \eta : \mathrm{Config}\,N \to \mathbb{C}$ on $\Omega$ such that
$$\psi(x) = \xi(x) + \|x_j - R_l\|\,\eta(x) \quad \text{for a.e. } x \in \Omega.$$ -/
theorem IsWeakCoulombEigenfunction.exists_nuclearRepresentation {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) (j : Fin N) (l : Fin M) :
    ∃ Ω : Set (Config N), IsOpen Ω ∧ IsPreconnected Ω ∧
      nuclearDiagonalSet R j l ⊆ Ω ∧ Ω ⊆ nuclearRegularSet R j l ∧
      ∃ ξ η : Config N → ℂ, AnalyticOnNhd ℝ ξ Ω ∧ AnalyticOnNhd ℝ η Ω ∧
        (ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - R l‖ : ℂ) * η x) ∧
        (∀ {ξ' η' : Config N → ℂ}, AnalyticOnNhd ℝ ξ' Ω → AnalyticOnNhd ℝ η' Ω →
          (ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ' x + (‖x j - R l‖ : ℂ) * η' x) →
          EqOn ξ' ξ Ω ∧ EqOn η' η Ω) := by
  obtain ⟨Ω₁, hΩ₁_open, _, hΩ₁_diag, hΩ₁_nuc, ξ₁, η₁, hξ₁, hη₁, hrep₁⟩ :=
    exists_nuclearRepresentation_real (isWeakCoulombEigenfunction_re hψ) j l
  obtain ⟨Ω₂, hΩ₂_open, _, hΩ₂_diag, _, ξ₂, η₂, hξ₂, hη₂, hrep₂⟩ :=
    exists_nuclearRepresentation_real (isWeakCoulombEigenfunction_im hψ) j l
  have hloc_ball : ∀ x₀ : nuclearDiagonalSet R j l, ∃ r₀ > 0, ball x₀.1 r₀ ⊆ Ω₁ ∩ Ω₂ := fun x₀ ↦
    Metric.isOpen_iff.mp (hΩ₁_open.inter hΩ₂_open) x₀.1 ⟨hΩ₁_diag x₀.2, hΩ₂_diag x₀.2⟩
  choose r₀ hr₀ hball_sub using hloc_ball
  let Ω : Set (Config N) := ⋃ x₀ : nuclearDiagonalSet R j l, ball x₀.1 (r₀ x₀)
  have hΩ_sub12 : Ω ⊆ Ω₁ ∩ Ω₂ := iUnion_subset fun x₀ ↦ hball_sub x₀
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun _ ↦ isOpen_ball
  have hΩ_diag : nuclearDiagonalSet R j l ⊆ Ω := fun x₀ hx₀ ↦
    mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, mem_ball_self (hr₀ ⟨x₀, hx₀⟩)⟩
  have hΩ_nuc : Ω ⊆ nuclearRegularSet R j l :=
    hΩ_sub12.trans (inter_subset_left.trans hΩ₁_nuc)
  have hΩ_conn : IsPreconnected Ω := by
    have hdiag_pc := isPreconnected_nuclearDiagonalSet R j l
    have hall : ∀ x₀ : nuclearDiagonalSet R j l,
        IsPreconnected (nuclearDiagonalSet R j l ∪ ball x₀.1 (r₀ x₀)) := fun x₀ ↦
      hdiag_pc.union' ⟨x₀.1, x₀.2, mem_ball_self (hr₀ x₀)⟩ (convex_ball x₀.1 (r₀ x₀)).isPreconnected
    rw [show Ω = ⋃ x₀ : nuclearDiagonalSet R j l, (nuclearDiagonalSet R j l ∪ ball x₀.1 (r₀ x₀)) by
      ext y; simp only [Ω, mem_iUnion, mem_union]; constructor
      · rintro ⟨x₀, hx₀⟩; exact ⟨x₀, Or.inr hx₀⟩
      · rintro ⟨x₀, hx₀ | hx₀⟩
        · exact ⟨⟨y, hx₀⟩, mem_ball_self (hr₀ ⟨y, hx₀⟩)⟩
        · exact ⟨x₀, hx₀⟩]
    obtain ⟨x_base, hx_base⟩ := (isPathConnected_nuclearDiagonalSet R j l).nonempty
    exact isPreconnected_iUnion ⟨x_base, mem_iInter.mpr fun _ ↦ Or.inl hx_base⟩ hall
  let ξ : Config N → ℂ := fun x ↦ (ξ₁ x : ℂ) + Complex.I * (ξ₂ x : ℂ)
  let η : Config N → ℂ := fun x ↦ (η₁ x : ℂ) + Complex.I * (η₂ x : ℂ)
  have hξ_Ω : AnalyticOnNhd ℝ ξ Ω := fun x hx ↦
    ((Complex.ofRealCLM.analyticAt _).comp (hξ₁ x (hΩ_sub12 hx).1)).add
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hξ₂ x (hΩ_sub12 hx).2)))
  have hη_Ω : AnalyticOnNhd ℝ η Ω := fun x hx ↦
    ((Complex.ofRealCLM.analyticAt _).comp (hη₁ x (hΩ_sub12 hx).1)).add
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hη₂ x (hΩ_sub12 hx).2)))
  have hae1 : (fun x ↦ (ψ x).re) =ᵐ[volume.restrict Ω] fun x ↦ ξ₁ x + ‖x j - R l‖ * η₁ x :=
    ae_restrict_of_ae_restrict_of_subset (hΩ_sub12.trans inter_subset_left) hrep₁
  have hae2 : (fun x ↦ (ψ x).im) =ᵐ[volume.restrict Ω] fun x ↦ ξ₂ x + ‖x j - R l‖ * η₂ x :=
    ae_restrict_of_ae_restrict_of_subset (hΩ_sub12.trans inter_subset_right) hrep₂
  have hrep_Ω : ψ =ᵐ[volume.restrict Ω] fun x ↦ ξ x + (‖x j - R l‖ : ℂ) * η x := by
    filter_upwards [hae1, hae2] with x hx1 hx2
    dsimp only [ξ, η]
    apply Complex.ext
    · simp [hx1]
    · simp [hx2]
  refine ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_nuc, ξ, η, hξ_Ω, hη_Ω, hrep_Ω, ?_⟩
  intro ξ' η' hξ' hη' hrep'
  obtain ⟨x_base, hx_base⟩ := (isPathConnected_nuclearDiagonalSet R j l).nonempty
  have hΩ_meet : (Ω ∩ nuclearCoincidenceSetAt j R l).Nonempty :=
    ⟨x_base, hΩ_diag hx_base, ((mem_nuclearDiagonalSet R j l x_base).mp hx_base).2⟩
  exact nuclearRepresentation_unique R j l hΩ_open hΩ_conn hΩ_meet hξ' hη' hξ_Ω hη_Ω
    (hrep'.symm.trans hrep_Ω)

/-- **Electron–nucleus coalescence real-analytic representation (`prop:repr`, continuous version)**:
if $\psi$ is continuous on `nuclearRegularSet R j l`, then $\psi(x) = \xi(x) + \|x_j - R_l\|\eta(x)$
holds pointwise everywhere on $\Omega$ and is unique. -/
theorem IsWeakCoulombEigenfunction.exists_nuclearRepresentation_continuous {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) (j : Fin N) (l : Fin M)
    (hcont : ContinuousOn ψ (nuclearRegularSet R j l)) :
    ∃ Ω : Set (Config N), IsOpen Ω ∧ IsPreconnected Ω ∧
      nuclearDiagonalSet R j l ⊆ Ω ∧ Ω ⊆ nuclearRegularSet R j l ∧
      ∃ ξ η : Config N → ℂ, AnalyticOnNhd ℝ ξ Ω ∧ AnalyticOnNhd ℝ η Ω ∧
        (∀ x ∈ Ω, ψ x = ξ x + (‖x j - R l‖ : ℂ) * η x) ∧
        (∀ {ξ' η' : Config N → ℂ}, AnalyticOnNhd ℝ ξ' Ω → AnalyticOnNhd ℝ η' Ω →
          (∀ x ∈ Ω, ψ x = ξ' x + (‖x j - R l‖ : ℂ) * η' x) →
          EqOn ξ' ξ Ω ∧ EqOn η' η Ω) := by
  obtain ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_nuc, ξ, η, hξ, hη, hrep, huniq⟩ :=
    hψ.exists_nuclearRepresentation j l
  have hcont_rep : ContinuousOn (fun x ↦ ξ x + (‖x j - R l‖ : ℂ) * η x) Ω := by
    have hnorm : Continuous (fun x : Config N ↦ (‖x j - R l‖ : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).sub continuous_const).norm
    exact hξ.continuousOn.add (hnorm.continuousOn.mul hη.continuousOn)
  exact ⟨Ω, hΩ_open, hΩ_conn, hΩ_diag, hΩ_nuc, ξ, η, hξ, hη,
    Measure.eqOn_open_of_ae_eq hrep hΩ_open (hcont.mono hΩ_nuc) hcont_rep,
    fun hξ' hη' hrep' ↦ huniq hξ' hη' (ae_restrict_of_forall_mem hΩ_open.measurableSet hrep')⟩

end NuclearGlobalRepresentation

end CoulombEigenfunction
