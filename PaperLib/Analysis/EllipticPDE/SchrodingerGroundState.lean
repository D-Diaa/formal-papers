/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.SchrodingerSpectral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.Spectrum.Basic

import PaperLib.Analysis.EllipticPDE.HopfStrongMinimum
import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Topology.MetricSpace.Holder

/-!
# Strict Positivity and Simplicity of Schrödinger Dirichlet Ground States

This module establishes strict positivity and simplicity of the principal Dirichlet eigenfunction
of `-Δ + V` on nonempty bounded connected open domains `Ω ⊆ ℝⁿ` (`n ≥ 1`) with bounded locally
`α`-Hölder potential `V ∈ L^∞(Ω)` (`0 < α < 1`), combining `SchrodingerSpectral` with the Hopf
strong minimum principle in `HopfStrongMinimum`:

* `EllipticPDE.schrodinger_groundState_strictPos_and_simple`: existence of a strictly positive
  normalized `C²(Ω)` ground state, constant strict sign of every nonzero principal eigenfunction,
  and one-dimensionality of the principal eigenspace.
* `EllipticPDE.schrodinger_groundState_ball_witness`: active witness on the Euclidean unit ball
  `B₁(0) ⊆ ℝⁿ` with the harmonic potential `V(x) = ‖x‖²`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open TopologicalSpace
open scoped ContDiff ENNReal NNReal Real Topology

namespace EllipticPDE

/-! ### 1. Strict positivity and simplicity via Hopf strong minimum principle -/

section PositivityAndSimplicity

private lemma ae_abs_le_top_bound' {n : ℕ}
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

private lemma abs_le_of_memLp_top_of_locally_holder {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {α : ℝ≥0} (hα : 0 < α)
    (hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α V T) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ M₀ := by
  let M₀ : ℝ := (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1
  have hM₀ : 0 ≤ M₀ := by positivity
  let V' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (-M₀) (min M₀ (V x))
  have hV_cont : ContinuousOn V (Ω : Set _) := fun x hx ↦ by
    obtain ⟨T, hT, K, hVT⟩ := hV_loc x hx
    exact ((hVT.continuousOn hα).continuousAt hT).continuousWithinAt
  have hV'_cont : ContinuousOn V' (Ω : Set _) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hV_cont
  have hae : V =ᵐ[volume.restrict (Ω : Set _)] V' := by
    filter_upwards [ae_abs_le_top_bound' hV] with x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    dsimp only [V']
    rw [min_eq_right h2, max_eq_right h1]
  have heq := Measure.eqOn_of_ae_eq hae hV_cont hV'_cont
    (Ω.isOpen.interior_eq.symm ▸ subset_closure)
  refine ⟨M₀, hM₀, fun x hx ↦ ?_⟩
  rw [heq hx, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma nonneg_on_of_ae_nonneg_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hnn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ g x) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ g x := by
  let g' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max 0 (g x)
  have hg'_cont : ContinuousOn g' (Ω : Set _) :=
    (continuous_const.max continuous_id).comp_continuousOn hg_cont
  have hae : g =ᵐ[volume.restrict (Ω : Set _)] g' := by
    filter_upwards [hnn] with x hx
    exact (max_eq_right hx).symm
  have heq := Measure.eqOn_of_ae_eq hae hg_cont hg'_cont
    (Ω.isOpen.interior_eq.symm ▸ subset_closure)
  intro x hx
  rw [heq hx]
  exact le_max_left _ _

private lemma eigenfunction_constant_sign_of_groundState {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α V T)
    {lam M : ℝ} (hM : 0 ≤ M)
    (hM_shift : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ lam - V x + M)
    (hmin : ∀ w : W1p0 volume Ω 2,
      lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    {v : W1p0 volume Ω 2} (hv_ne : v ≠ 0)
    (hv_eq : ∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
        lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) :
    ∃ gv : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 gv (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] gv ∧
      ((∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < gv x) ∨
       (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), gv x < 0)) := by
  obtain ⟨gv, hgv_cd, hgv_ae, -⟩ :=
    exists_contDiffOn_two_schrodinger_eigenfunction hn hV hα hα1 hV_loc hv_eq
  have hv_min : energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (v : W1p volume Ω 2) =
      lam * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 := by
    rw [hv_eq v, real_inner_self_eq_norm_sq]
  obtain ⟨w, hw_ae, -, hw_norm, hw_eq⟩ := abs_isWeakEigenfunction_of_isGroundState hV hmin hv_min
  obtain ⟨gw, hgw_cd, hgw_ae, hgw_pde⟩ :=
    exists_contDiffOn_two_schrodinger_eigenfunction hn hV hα hα1 hV_loc hw_eq
  have hgw_eq_abs : EqOn gw (fun x ↦ |gv x|) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have hae : gw =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ |gv x| := by
      filter_upwards [hgw_ae, hgv_ae, hw_ae] with x h1 h2 h3
      rw [← h1, h3, h2]
    exact Measure.eqOn_of_ae_eq hae hgw_cd.continuousOn hgv_cd.continuousOn.abs
      (Ω.isOpen.interior_eq.symm ▸ subset_closure)
  have hgw_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ gw x := fun x hx ↦ by
    rw [hgw_eq_abs hx]; exact abs_nonneg _
  have hw_val_ne : W1p.value (w : W1p volume Ω 2) ≠ 0 := fun h0 ↦ by
    have hv0 : W1p.value (v : W1p volume Ω 2) = 0 := by
      rw [← norm_eq_zero, ← hw_norm, h0, norm_zero]
    have hz : W1p.value (0 : W1p volume Ω 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    exact hv_ne (Subtype.ext (W1p.ext_value (hv0.trans hz.symm)))
  have hex_w : ∃ y₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < gw y₀ := by
    by_contra hno
    push Not at hno
    apply hw_val_ne
    refine Lp.ext ?_
    filter_upwards [hgw_ae, ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx hxΩ h0
    rw [hx, h0]
    exact le_antisymm (hno x hxΩ) (hgw_nn x hxΩ)
  obtain ⟨y₀, hy₀, hy₀_pos⟩ := hex_w
  have hgw_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < gw x := by
    refine contDiffOn_two_pos_of_neg_laplacian_add_nonneg_mul_nonneg hn hΩ_conn hgw_cd hgw_nn hM
      (fun x hx ↦ ?_) hy₀ hy₀_pos
    have hpde := hgw_pde x hx
    have hstep : -Δ gw x + M * gw x = (lam - V x + M) * gw x := by linarith
    rw [hstep]
    exact mul_nonneg (hM_shift x hx) (hgw_nn x hx)
  have hne0 : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), gv x ≠ 0 := fun x hx h0 ↦ by
    have hpos := hgw_pos x hx
    have heq : gw x = |gv x| := hgw_eq_abs hx
    rw [heq, h0, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hconn_im : IsPreconnected (gv '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    IsPreconnected.image hΩ_conn gv hgv_cd.continuousOn
  have hsub_union : gv '' (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ici 0 ∪ Iic 0 := by
    rintro y ⟨x, _, rfl⟩
    exact le_total 0 (gv x)
  have hdisj : gv '' (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ (Ici 0 ∩ Iic 0) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_Ici, mem_Iic, mem_image, mem_empty_iff_false, iff_false]
    rintro ⟨⟨x, hx, rfl⟩, hy1, hy2⟩
    exact hne0 x hx (le_antisymm hy2 hy1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn_im
      (Ici 0) (Iic 0) isClosed_Ici isClosed_Iic hsub_union hdisj with hpos_sub | hneg_sub
  · exact ⟨gv, hgv_cd, hgv_ae, Or.inl fun x hx ↦
      lt_of_le_of_ne (hpos_sub ⟨x, hx, rfl⟩) (hne0 x hx).symm⟩
  · exact ⟨gv, hgv_cd, hgv_ae, Or.inr fun x hx ↦
      lt_of_le_of_ne (hneg_sub ⟨x, hx, rfl⟩) (hne0 x hx)⟩

private lemma sub_valueL_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u v : W1p volume Ω 2) :
    W1p.value (u - v) = W1p.value u - W1p.value v := by
  simpa only [W1p.valueL_apply] using
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_sub u v

private lemma smul_valueL_eq' {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) (u : W1p volume Ω 2) :
    W1p.value (c • u) = c • W1p.value u := by
  simpa only [W1p.valueL_apply] using
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_smul c u

private lemma real_mul_sub_mul_assoc (lam c a b : ℝ) :
    lam * a - c * (lam * b) = lam * (a - c * b) := by ring

private lemma lp_inner_sub_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g h : Lp ℝ 2 μ) (c : ℝ) :
    ⟪f - c • g, h⟫_ℝ = ⟪f, h⟫_ℝ - c * ⟪g, h⟫_ℝ := by
  rw [inner_sub_left, inner_smul_left, conj_trivial]

private lemma schrodinger_sub_smul_weak_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeffV : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam c : ℝ} {w v u₁ : W1p0 volume Ω 2}
    (hw : (w : W1p volume Ω 2) = (v : W1p volume Ω 2) - c • (u₁ : W1p volume Ω 2))
    (hv_eq : ∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
        lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ)
    (hu₁_eq : ∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (φ : W1p volume Ω 2) =
        lam * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ)
    (φ : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (φ : W1p volume Ω 2) =
      lam * ⟪W1p.value (w : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ := by
  have hL : energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (φ : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) -
        c * energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (φ : W1p volume Ω 2) := by
    rw [hw,
      energyFormH1_sub_left hcoeffV (v : W1p volume Ω 2) (φ : W1p volume Ω 2)
        (c • (u₁ : W1p volume Ω 2)),
      energyFormH1_smul_left (fun _ ↦ 1) 0 V c (u₁ : W1p volume Ω 2) (φ : W1p volume Ω 2)]
  have hval : W1p.value (w : W1p volume Ω 2) =
      W1p.value (v : W1p volume Ω 2) - c • W1p.value (u₁ : W1p volume Ω 2) := by
    rw [hw, sub_valueL_eq, smul_valueL_eq']
  have hR : ⟪W1p.value (w : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ =
      ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ -
        c * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ := by
    rw [hval]
    exact lp_inner_sub_smul (W1p.value (v : W1p volume Ω 2))
      (W1p.value (u₁ : W1p volume Ω 2)) (W1p.value (φ : W1p volume Ω 2)) c
  calc energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (φ : W1p volume Ω 2)
      = energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) -
          c * energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (φ : W1p volume Ω 2) := hL
    _ = lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ -
          c * (lam * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) :=
        congrArg₂ (fun a b ↦ a - c * b) (hv_eq φ) (hu₁_eq φ)
    _ = lam * (⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ -
          c * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) :=
        real_mul_sub_mul_assoc lam c _ _
    _ = lam * ⟪W1p.value (w : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ :=
        congrArg (lam * ·) hR.symm

private lemma schrodinger_groundState_simple_of_pos {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α V T)
    {lam M : ℝ} (hM : 0 ≤ M)
    (hM_shift : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ lam - V x + M)
    (hmin : ∀ w : W1p0 volume Ω 2,
      lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    {u₁ : W1p0 volume Ω 2} {g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁_cd : ContDiffOn ℝ 2 g₁ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hg₁_ae : W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g₁)
    (hg₁_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ x)
    (hu₁_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {v : W1p0 volume Ω 2}
    (hv_eq : ∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
        lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) :
    ∃ c : ℝ, v = c • u₁ := by
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨gv, hgv_cd, hgv_ae, -⟩ :=
    exists_contDiffOn_two_schrodinger_eigenfunction hn hV hα hα1 hV_loc hv_eq
  let c : ℝ := gv x₀ / g₁ x₀
  refine ⟨c, ?_⟩
  by_contra hv_ne
  have hw_ne : v - c • u₁ ≠ 0 := sub_ne_zero.2 hv_ne
  have hcoe : ((v - c • u₁ : W1p0 volume Ω 2) : W1p volume Ω 2) =
      (v : W1p volume Ω 2) - c • (u₁ : W1p volume Ω 2) :=
    (Submodule.coe_sub _ v (c • u₁)).trans
      (congrArg ((v : W1p volume Ω 2) - ·) (Submodule.coe_smul c u₁))
  have hw_eq := schrodinger_sub_smul_weak_eq hcoeffV hcoe hv_eq hu₁_eq
  obtain ⟨gw, hgw_cd, hgw_ae, hgw_sign⟩ :=
    eigenfunction_constant_sign_of_groundState hn hΩ_conn hV hα hα1 hV_loc hM hM_shift hmin
      hw_ne hw_eq
  have hcoe_val :
      W1p.value ((v - c • u₁ : W1p0 volume Ω 2) : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ W1p.value (v : W1p volume Ω 2) x - c * W1p.value (u₁ : W1p volume Ω 2) x := by
    rw [hcoe, sub_valueL_eq, smul_valueL_eq']
    filter_upwards [Lp.coeFn_sub (W1p.value (v : W1p volume Ω 2))
        (c • W1p.value (u₁ : W1p volume Ω 2)),
      Lp.coeFn_smul c (W1p.value (u₁ : W1p volume Ω 2))] with x hs hsm
    rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
  have hae_w : gw =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ gv x - c * g₁ x := by
    filter_upwards [hgw_ae, hcoe_val, hgv_ae, hg₁_ae] with x h1 h2 h3 h4
    rw [← h1, h2, h3, h4]
  have heq_w : EqOn gw (fun x ↦ gv x - c * g₁ x) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.eqOn_of_ae_eq hae_w hgw_cd.continuousOn
      (hgv_cd.continuousOn.sub (continuousOn_const.mul hg₁_cd.continuousOn))
      (Ω.isOpen.interior_eq.symm ▸ subset_closure)
  have hgw0 : gw x₀ = 0 := by
    rw [heq_w hx₀]
    dsimp only [c]
    rw [div_mul_cancel₀ _ (hg₁_pos x₀ hx₀).ne', sub_self]
  rcases hgw_sign with hp | hn'
  · exact (hp x₀ hx₀).ne' hgw0
  · exact (hn' x₀ hx₀).ne hgw0

private lemma schrodinger_groundState_from_abs {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α V T)
    {lam : ℝ} {u₀ u₁ : W1p0 volume Ω 2}
    (hu₀_norm : ‖W1p.value (u₀ : W1p volume Ω 2)‖ = 1)
    (heig : IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 V lam)
    (hmin : ∀ w : W1p0 volume Ω 2,
      lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    (hu₁_ae : (W1p.value (u₁ : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ |W1p.value (u₀ : W1p volume Ω 2) x|)
    (habs_norm : ‖W1p.value (u₁ : W1p volume Ω 2)‖ = ‖W1p.value (u₀ : W1p volume Ω 2)‖)
    (hu₁_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hM_shift : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ lam - V x + M)
    {g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁_cd : ContDiffOn ℝ 2 g₁ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hg₁_ae : W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g₁)
    (hg₁_pde : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g₁ x + V x * g₁ x = lam * g₁ x) :
    u₁ ≠ 0 ∧ ‖W1p.value (u₁ : W1p volume Ω 2)‖ = 1 ∧
      IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 V lam ∧
      (∀ w : W1p0 volume Ω 2,
        lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
          energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2)) ∧
      ContDiffOn ℝ 2 g₁ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g₁ ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ x) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g₁ x + V x * g₁ x = lam * g₁ x) ∧
      (∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (v : W1p volume Ω 2) =
          lam * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      (∀ v : W1p0 volume Ω 2, v ≠ 0 →
        (∀ φ : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
            lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) →
        ∃ gv : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 2 gv (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
          W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] gv ∧
          ((∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < gv x) ∨
           (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), gv x < 0))) ∧
      (∀ v : W1p0 volume Ω 2,
        (∀ φ : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
            lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) →
        ∃ c : ℝ, v = c • u₁) := by
  have hu₁_norm : ‖W1p.value (u₁ : W1p volume Ω 2)‖ = 1 := habs_norm.trans hu₀_norm
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
    have hzv : W1p.value (u₁ : W1p volume Ω 2) = 0 := by
      rw [h0]; change W1p.value (0 : W1p volume Ω 2) = 0; rw [← W1p.valueL_apply, map_zero]
    rw [hzv, norm_zero] at hu₁_norm
    norm_num at hu₁_norm
  have hg₁_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ g₁ x := by
    refine nonneg_on_of_ae_nonneg_of_continuousOn hg₁_cd.continuousOn ?_
    filter_upwards [hg₁_ae, hu₁_ae] with x h1 h2
    rw [← h1, h2]
    exact abs_nonneg _
  have hg₁_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ x := by
    have hex : ∃ y₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ y₀ := by
      by_contra hno
      push Not at hno
      have hzero : W1p.value (u₁ : W1p volume Ω 2) = 0 := Lp.ext <| by
        filter_upwards [hg₁_ae, ae_restrict_mem Ω.isOpen.measurableSet,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with
          x hx hxΩ h0
        rw [hx, h0]
        exact le_antisymm (hno x hxΩ) (hg₁_nn x hxΩ)
      rw [hzero, norm_zero] at hu₁_norm
      norm_num at hu₁_norm
    obtain ⟨y₀, hy₀, hy₀_pos⟩ := hex
    refine contDiffOn_two_pos_of_neg_laplacian_add_nonneg_mul_nonneg hn hΩ_conn hg₁_cd hg₁_nn hM
      (fun x hx ↦ ?_) hy₀ hy₀_pos
    have hpde := hg₁_pde x hx
    have hstep : -Δ g₁ x + M * g₁ x = (lam - V x + M) * g₁ x := by linarith
    rw [hstep]
    exact mul_nonneg (hM_shift x hx) (hg₁_nn x hx)
  refine ⟨hu₁_ne, hu₁_norm, heig, hmin, hg₁_cd, hg₁_ae, hg₁_pos, hg₁_pde, hu₁_eq,
    fun v hv_ne hv_eq ↦ eigenfunction_constant_sign_of_groundState hn hΩ_conn hV hα hα1 hV_loc
      hM hM_shift hmin hv_ne hv_eq,
    fun v hv_eq ↦ schrodinger_groundState_simple_of_pos hn hΩ_ne hΩ_conn hV hα hα1 hV_loc hM
      hM_shift hmin hg₁_cd hg₁_ae hg₁_pos hu₁_eq hv_eq⟩

/-- Bundled properties of a strictly positive normalized ground-state eigenpair `(λ₁, u₁, g₁)`
for the Dirichlet Schrödinger operator `-Δ + V` on `Ω`. -/
structure IsSchrodingerGroundState {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (u₁ : W1p0 volume Ω 2)
    (g₁ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- The weak ground state `u₁` is nonzero. -/
  ne_zero : u₁ ≠ 0
  /-- `u₁` is `L²(Ω)`-normalized. -/
  norm_value : ‖W1p.value (u₁ : W1p volume Ω 2)‖ = 1
  /-- `λ₁` is a Dirichlet eigenvalue of `-Δ + V` on `Ω`. -/
  isDirichletEigenvalue : IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 V lam
  /-- `λ₁` bounds the Rayleigh quotient of every `w ∈ H¹₀(Ω)` below. -/
  rayleigh_le : ∀ w : W1p0 volume Ω 2,
    lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2)
  /-- The classical representative `g₁` is `C²(Ω)`. -/
  contDiffOn : ContDiffOn ℝ 2 g₁ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  /-- `u₁` agrees a.e. on `Ω` with `g₁`. -/
  ae_eq : W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g₁
  /-- `g₁` is strictly positive everywhere on `Ω`. -/
  strictPos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ x
  /-- `g₁` solves `-Δ g₁ + V g₁ = λ₁ g₁` pointwise on `Ω`. -/
  pde : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g₁ x + V x * g₁ x = lam * g₁ x
  /-- `u₁` satisfies the weak eigenvalue equation for `λ₁`. -/
  weak_eq : ∀ v : W1p0 volume Ω 2,
    energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (v : W1p volume Ω 2) =
      lam * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ
  /-- Every nonzero weak `λ₁`-eigenfunction has a `C²(Ω)` representative of constant strict
  sign on `Ω`. -/
  constant_sign : ∀ v : W1p0 volume Ω 2, v ≠ 0 →
    (∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
        lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) →
    ∃ gv : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 gv (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] gv ∧
      ((∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < gv x) ∨
       (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), gv x < 0))
  /-- Simplicity: every weak `λ₁`-eigenfunction is a scalar multiple of `u₁`. -/
  simple : ∀ v : W1p0 volume Ω 2,
    (∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
        lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) →
    ∃ c : ℝ, v = c • u₁

/-- **Existence of a strictly positive simple ground state (bundled).**
Bundles `schrodinger_groundState_strictPos_and_simple` into `IsSchrodingerGroundState` for
lightweight downstream consumption. -/
theorem exists_isSchrodingerGroundState {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α V T) :
    ∃ (lam : ℝ) (u₁ : W1p0 volume Ω 2) (g₁ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsSchrodingerGroundState Ω V lam u₁ g₁ := by
  refine (exists_schrodinger_firstEigenvalue_and_minimizer hn hΩ_ne hΩ_bdd hV).elim fun lam h ↦
    h.elim fun u₀ h0 ↦ ?_
  have hu₀_norm : ‖W1p.value (u₀ : W1p volume Ω 2)‖ = 1 := h0.2.1
  have heig : IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 V lam := h0.2.2.1
  have hu₀_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
    h0.2.2.2.1
  have hmin : ∀ w : W1p0 volume Ω 2,
      lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) :=
    h0.2.2.2.2.1
  obtain ⟨M₀, hM₀, hV_pt⟩ := abs_le_of_memLp_top_of_locally_holder hV hα hV_loc
  let M : ℝ := |lam| + M₀
  have hM : 0 ≤ M := add_nonneg (abs_nonneg lam) hM₀
  have hM_shift : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ lam - V x + M := fun x hx ↦ by
    have := (abs_le.1 (hV_pt x hx)).2
    linarith [neg_abs_le lam]
  have hu₀_min : energyFormH1 (fun _ ↦ 1) 0 V (u₀ : W1p volume Ω 2) (u₀ : W1p volume Ω 2) =
      lam * ‖W1p.value (u₀ : W1p volume Ω 2)‖ ^ 2 := by
    rw [hu₀_eq u₀, real_inner_self_eq_norm_sq]
  refine (abs_isWeakEigenfunction_of_isGroundState hV hmin hu₀_min).elim fun u₁ h1 ↦ ?_
  have hu₁_ae := h1.1
  have habs_norm := h1.2.2.1
  have hu₁_eq := h1.2.2.2
  refine (exists_contDiffOn_two_schrodinger_eigenfunction hn hV hα hα1 hV_loc hu₁_eq).elim
    fun g₁ hg ↦ ?_
  have hall := schrodinger_groundState_from_abs hn hΩ_ne hΩ_conn hV hα hα1 hV_loc hu₀_norm heig
    hmin hu₁_ae habs_norm hu₁_eq hM hM_shift hg.1 hg.2.1 hg.2.2
  exact ⟨lam, u₁, g₁, ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1,
    hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Strict positivity and simplicity of the Schrödinger Dirichlet ground state.**
On any nonempty bounded connected open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) with bounded locally `α`-Hölder
potential `V ∈ L^∞(Ω)` (`0 < α < 1`), there exist the least Dirichlet eigenvalue `λ₁`, an
`L²`-normalized ground state `u₁ ∈ H¹₀(Ω)`, and a strictly positive classical eigenfunction
`g₁ ∈ C²(Ω)` (`u₁ = g₁` a.e.) such that every nonzero weak `λ₁`-eigenfunction has a `C²(Ω)`
representative of constant strict sign on `Ω` and is a scalar multiple of `u₁`. -/
theorem schrodinger_groundState_strictPos_and_simple {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α V T) :
    ∃ (lam : ℝ) (u₁ : W1p0 volume Ω 2) (g₁ : EuclideanSpace ℝ (Fin n) → ℝ),
      u₁ ≠ 0 ∧ ‖W1p.value (u₁ : W1p volume Ω 2)‖ = 1 ∧
      IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 V lam ∧
      (∀ w : W1p0 volume Ω 2,
        lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
          energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2)) ∧
      ContDiffOn ℝ 2 g₁ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g₁ ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ x) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g₁ x + V x * g₁ x = lam * g₁ x) ∧
      (∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (v : W1p volume Ω 2) =
          lam * ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      (∀ v : W1p0 volume Ω 2, v ≠ 0 →
        (∀ φ : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
            lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) →
        ∃ gv : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 2 gv (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
          W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] gv ∧
          ((∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < gv x) ∨
           (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), gv x < 0))) ∧
      (∀ v : W1p0 volume Ω 2,
        (∀ φ : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
            lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) →
        ∃ c : ℝ, v = c • u₁) :=
  (exists_isSchrodingerGroundState hn hΩ_ne hΩ_bdd hΩ_conn hV hα hα1 hV_loc).elim fun lam h ↦
    h.elim fun u₁ h' ↦ h'.elim fun g₁ gs ↦ ⟨lam, u₁, g₁, gs.ne_zero, gs.norm_value,
      gs.isDirichletEigenvalue, gs.rayleigh_le, gs.contDiffOn, gs.ae_eq, gs.strictPos, gs.pde,
      gs.weak_eq, gs.constant_sign, gs.simple⟩

end PositivityAndSimplicity

/-! ### 2. Harmonic-potential witness on the Euclidean unit ball -/

section Witness

/-- **Concrete witness on the unit ball `B₁(0) ⊆ ℝⁿ` (`n ≥ 1`) with harmonic potential `‖x‖²`.**
Verifies all hypotheses of `schrodinger_groundState_strictPos_and_simple`, yielding a strictly
positive smooth ground state and a 1-dimensional principal eigenspace. -/
theorem schrodinger_groundState_ball_witness {n : ℕ} (hn : 0 < n) :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
    (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) V T) ∧
    (∃ (lam : ℝ) (u₁ : W1p0 volume Ω 2) (g₁ : EuclideanSpace ℝ (Fin n) → ℝ),
      u₁ ≠ 0 ∧ ‖W1p.value (u₁ : W1p volume Ω 2)‖ = 1 ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ x) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g₁ x + V x * g₁ x = lam * g₁ x) ∧
      ∀ v : W1p0 volume Ω 2,
        (∀ φ : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (φ : W1p volume Ω 2) =
            lam * ⟪W1p.value (v : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) →
        ∃ c : ℝ, v = c • u₁) := by
  intro Ω V
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := isBounded_ball
  have hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (convex_ball 0 1).isPreconnected
  have hV_mem : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine memLp_top_of_bound (continuous_norm.pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hlt : ‖x‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  have hV_loc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) V T := fun x hx ↦ by
    have hlip : LipschitzOnWith 2 V (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      have ha1 : ‖a‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using ha
      have hb1 : ‖b‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hb
      rw [Real.dist_eq, show (V a - V b) = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) by dsimp only [V]; ring,
        abs_mul, abs_of_nonneg (by positivity)]
      have h1 : ‖a‖ + ‖b‖ ≤ 2 := by linarith
      have h2 : |‖a‖ - ‖b‖| ≤ dist a b := abs_norm_sub_norm_le a b
      calc (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| ≤ 2 * dist a b := by gcongr
        _ = ((2 : ℝ≥0) : ℝ) * dist a b := by norm_num
    have hhol : HolderOnWith (2 + 2 * 1) (1 / 2 : ℝ≥0) V
        (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      refine LipschitzOnWith.holderOnWith_of_norm_le (M := (1 : ℝ≥0)) hlip (fun y hy ↦ ?_)
        (by norm_num)
      have hy1 : ‖y‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hy
      change ‖‖y‖ ^ 2‖ ≤ ((1 : ℝ≥0) : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      push_cast
      nlinarith [norm_nonneg y]
    exact ⟨Ω, Ω.isOpen.mem_nhds hx, 2 + 2 * 1, hhol⟩
  refine (exists_isSchrodingerGroundState hn hne hbdd hconn hV_mem
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1) hV_loc).elim
    fun lam h ↦ h.elim fun u₁ h' ↦ h'.elim fun g₁ gs ↦
    ⟨hne, hbdd, hconn, hV_mem, hV_loc, lam, u₁, g₁, gs.ne_zero, gs.norm_value, gs.strictPos,
      gs.pde, gs.simple⟩

end Witness

end EllipticPDE

end
