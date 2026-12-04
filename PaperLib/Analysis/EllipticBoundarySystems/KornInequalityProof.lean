/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import PaperLib.Analysis.EllipticBoundarySystems.NitscheExtension
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Proof of Korn's Second Inequality on Bounded Lipschitz Domains

Under standard Lean axioms, assembly of Korn's second inequality
`TauCeti.PDE.korn_second_inequality_proof` on every
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`):

1. **Cutoff product rule & symmetric-strain estimate**: for a smooth cutoff `ρ` with `|ρ| ≤ 1` and
   `‖Dρ‖ ≤ M`, `‖symmPartOp (D(ρ w))‖_HS² ≤ 2 ‖symmPartOp (Dw)‖_HS² + 2 M² ‖w‖²`.
2. **Smooth Korn's second inequality on bounded Lipschitz domains**: using a finite smooth
   partition of unity (`Set.IsLipschitzDomainWith.exists_contDiff_partitionOfUnity`), apply
   whole-space Korn (`integral_hsNormSq_le_two_mul_symm_of_lipschitz`) to the interior piece and
   Nitsche's epigraph Korn inequality (`epigraph_korn_inequality`) to each boundary chart piece.
3. **Density bridge to `SobolevH1Vec Ω`**: transfer smooth compactly supported fields via
   `euclideanSplitEquiv` and `W1p.denseRange_restrictL_ofTestFunctionₗ_top`, closing the estimate
   by continuity of `sobolevGradL`, `sobolevSymmStrainL`, and `sobolevH1VecValueL`.

## Main declarations

* `TauCeti.PDE.korn_second_inequality_proof`: pure-proof under standard Lean axioms of Korn's
  second inequality.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Cutoff Product Rule and Pointwise Strain Estimate -/

section CutoffEstimate

private theorem hsNormSq_smul {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : OrthonormalBasis ι ℝ H) (c : ℝ) (A : H →L[ℝ] H) :
    hsNormSq b (c • A) = c ^ 2 * hsNormSq b A := by
  rw [hsNormSq_eq_sum_inner_sq, hsNormSq_eq_sum_inner_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_apply, real_inner_smul_left, mul_pow]

private theorem hsNormSq_symm_smul_le {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (b : OrthonormalBasis ι ℝ H) {ρ : H → ℝ} {w : H → H} {y : H} {M : ℝ}
    (hρ : DifferentiableAt ℝ ρ y) (hw : DifferentiableAt ℝ w y)
    (hρ_le : |ρ y| ≤ 1) (hdρ : ‖fderiv ℝ ρ y‖ ≤ M) :
    hsNormSq b (symmPartOp (fderiv ℝ (fun q ↦ ρ q • w q) y)) ≤
      2 * hsNormSq b (symmPartOp (fderiv ℝ w y)) + 2 * M ^ 2 * ‖w y‖ ^ 2 := by
  have hfd : fderiv ℝ (fun q ↦ ρ q • w q) y =
      ρ y • fderiv ℝ w y + (fderiv ℝ ρ y).smulRight (w y) :=
    (hρ.hasFDerivAt.smul hw.hasFDerivAt).fderiv
  rw [hfd, symmPartOp_add, symmPartOp_smul]
  have h1 := hsNormSq_add_le b (ρ y • symmPartOp (fderiv ℝ w y))
    (symmPartOp ((fderiv ℝ ρ y).smulRight (w y)))
  have h2 : hsNormSq b (symmPartOp ((fderiv ℝ ρ y).smulRight (w y))) ≤ M ^ 2 * ‖w y‖ ^ 2 := by
    calc hsNormSq b (symmPartOp ((fderiv ℝ ρ y).smulRight (w y)))
        ≤ hsNormSq b ((fderiv ℝ ρ y).smulRight (w y)) := hsNormSq_symmPartOp_le b _
      _ = ‖fderiv ℝ ρ y‖ ^ 2 * ‖w y‖ ^ 2 := hsNormSq_smulRight b _ _
      _ ≤ M ^ 2 * ‖w y‖ ^ 2 := by gcongr
  have h3 : hsNormSq b (ρ y • symmPartOp (fderiv ℝ w y)) ≤
      hsNormSq b (symmPartOp (fderiv ℝ w y)) := by
    rw [hsNormSq_smul]
    have hsq : (ρ y) ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg (ρ y)) hρ_le 2
      simpa [sq_abs] using h
    nlinarith [hsNormSq_nonneg b (symmPartOp (fderiv ℝ w y))]
  linarith

private theorem integrableOn_hsNormSq_fderiv {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (b : OrthonormalBasis ι ℝ H) {w : H → H} (hw_c1 : ContDiff ℝ 1 w)
    (hw_cpt : HasCompactSupport w) (s : Set H) :
    IntegrableOn (fun y ↦ hsNormSq b (fderiv ℝ w y)) s volume := by
  have hcont : Continuous (fun y ↦ hsNormSq b (fderiv ℝ w y)) :=
    (continuous_hsNormSq b).comp (hw_c1.continuous_fderiv one_ne_zero)
  have hcpt : HasCompactSupport (fun y ↦ hsNormSq b (fderiv ℝ w y)) :=
    (hw_cpt.fderiv ℝ).comp_left (g := hsNormSq b) (hsNormSq_zero b)
  exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn

private theorem integrableOn_hsNormSq_symm {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (b : OrthonormalBasis ι ℝ H) {w : H → H} (hw_c1 : ContDiff ℝ 1 w)
    (hw_cpt : HasCompactSupport w) (s : Set H) :
    IntegrableOn (fun y ↦ hsNormSq b (symmPartOp (fderiv ℝ w y))) s volume := by
  have hcont : Continuous (fun y ↦ hsNormSq b (symmPartOp (fderiv ℝ w y))) :=
    ((continuous_hsNormSq b).comp continuous_symmPartOp).comp
      (hw_c1.continuous_fderiv one_ne_zero)
  have hcpt : HasCompactSupport (fun y ↦ hsNormSq b (symmPartOp (fderiv ℝ w y))) :=
    (hw_cpt.fderiv ℝ).comp_left (g := fun A ↦ hsNormSq b (symmPartOp A)) (by simp)
  exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn

private theorem integrableOn_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {w : H → H} (hw_c1 : ContDiff ℝ 1 w) (hw_cpt : HasCompactSupport w) (s : Set H) :
    IntegrableOn (fun y ↦ ‖w y‖ ^ 2) s volume := by
  have hcont : Continuous (fun y ↦ ‖w y‖ ^ 2) := (hw_c1.continuous.norm).pow 2
  have hcpt : HasCompactSupport (fun y ↦ ‖w y‖ ^ 2) :=
    hw_cpt.comp_left (g := fun x : H ↦ ‖x‖ ^ 2) (by simp)
  exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn

private theorem setIntegral_symm_smul_le {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (b : OrthonormalBasis ι ℝ H) {Ω : Set H} (hΩ : MeasurableSet Ω)
    {ρ : H → ℝ} {M : ℝ} (hρ_c : ContDiff ℝ ∞ ρ) (hρ_rng : range ρ ⊆ Icc 0 1)
    (hdρ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ M)
    {w : H → H} (hw_c1 : ContDiff ℝ 1 w) (hw_cpt : HasCompactSupport w) :
    ∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ (fun q ↦ ρ q • w q) y)) ≤
      2 * (∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
        2 * M ^ 2 * ∫ y in Ω, ‖w y‖ ^ 2 := by
  have hv_c1 : ContDiff ℝ 1 (fun q ↦ ρ q • w q) := (hρ_c.of_le (by simp)).smul hw_c1
  have hv_cpt : HasCompactSupport (fun q ↦ ρ q • w q) := hw_cpt.smul_left
  have hint_v := integrableOn_hsNormSq_symm b hv_c1 hv_cpt Ω
  have hint_w := integrableOn_hsNormSq_symm b hw_c1 hw_cpt Ω
  have hint_n := integrableOn_norm_sq hw_c1 hw_cpt Ω
  have hmono : ∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ (fun q ↦ ρ q • w q) y)) ≤
      ∫ y in Ω, (2 * hsNormSq b (symmPartOp (fderiv ℝ w y)) + 2 * M ^ 2 * ‖w y‖ ^ 2) := by
    refine setIntegral_mono_on hint_v
      ((hint_w.const_mul 2).fun_add (hint_n.const_mul (2 * M ^ 2))) hΩ fun y _ ↦ ?_
    have hmem : ρ y ∈ Icc (0 : ℝ) 1 := hρ_rng ⟨y, rfl⟩
    have habs : |ρ y| ≤ 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
    exact hsNormSq_symm_smul_le b ((hρ_c.of_le (by simp)).differentiable one_ne_zero y)
      (hw_c1.differentiable one_ne_zero y) habs (hdρ y)
  have hrhs : ∫ y in Ω, (2 * hsNormSq b (symmPartOp (fderiv ℝ w y)) + 2 * M ^ 2 * ‖w y‖ ^ 2) =
      2 * (∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
        2 * M ^ 2 * ∫ y in Ω, ‖w y‖ ^ 2 := by
    rw [integral_add (hint_w.const_mul 2) (hint_n.const_mul (2 * M ^ 2)),
      integral_const_mul, integral_const_mul]
  exact hmono.trans_eq hrhs

end CutoffEstimate

/-! ### Section 2: Smooth Korn's Second Inequality on Bounded Lipschitz Domains -/

section SmoothLipschitzKorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Interior partition-of-unity piece: whole-space Korn on a cutoff supported inside `Ω`. -/
private theorem interior_patch_korn_bound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E)))
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ_open : IsOpen Ω)
    {ρ : WithLp 2 (ℝ × E) → ℝ} (hρ_c : ContDiff ℝ ∞ ρ) (hρ_rng : range ρ ⊆ Icc 0 1)
    (hρ_cpt : HasCompactSupport ρ) (hρ_supp : tsupport ρ ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E),
        ContDiff ℝ 1 w → HasCompactSupport w →
        ∫ y in Ω, hsNormSq b (fderiv ℝ (fun q ↦ ρ q • w q) y) ≤
          4 * (∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
            4 * M ^ 2 * ∫ y in Ω, ‖w y‖ ^ 2 := by
  let H := WithLp 2 (ℝ × E)
  obtain ⟨M₀, hM₀⟩ :=
    ((hρ_c.of_le (by simp)).continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (hρ_cpt.fderiv ℝ).norm
  let M : ℝ := max M₀ 0
  have hdρ : ∀ y : H, ‖fderiv ℝ ρ y‖ ≤ M := fun y ↦ (hM₀ ⟨y, rfl⟩).trans (le_max_left M₀ 0)
  refine ⟨M, le_max_right M₀ 0, fun w hw_c1 hw_cpt ↦ ?_⟩
  let v : H → H := fun q ↦ ρ q • w q
  have hv_c1 : ContDiff ℝ 1 v := (hρ_c.of_le (by simp)).smul hw_c1
  have hv_cpt : HasCompactSupport v := hρ_cpt.smul_right
  have hv_supp : tsupport v ⊆ Ω := (tsupport_smul_subset_left ρ w).trans hρ_supp
  obtain ⟨K_v, hK_v⟩ :=
    (hv_c1.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (hv_cpt.fderiv ℝ).norm
  have hv_lip : LipschitzWith K_v.toNNReal v :=
    lipschitzWith_of_nnNorm_fderiv_le (hv_c1.differentiable one_ne_zero) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hK_v ⟨y, rfl⟩).trans (Real.le_coe_toNNReal K_v)
  have hwhole : ∫ y : H, hsNormSq b (fderiv ℝ v y) ≤
      2 * ∫ y : H, hsNormSq b (symmPartOp (fderiv ℝ v y)) :=
    integral_hsNormSq_le_two_mul_symm_of_lipschitz b hv_lip hv_cpt
      (Eventually.of_forall fun y ↦ (hv_c1.differentiable one_ne_zero y).hasFDerivAt)
  have hzero_out : ∀ y : H, y ∉ Ω → fderiv ℝ v y = 0 := fun y hy ↦ by
    have hnot : y ∉ tsupport v := fun hm ↦ hy (hv_supp hm)
    have hev : v =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    rw [hev.fderiv_eq, show (0 : H → H) = fun _ ↦ (0 : H) from rfl, fderiv_const_apply]
  have heq_grad : ∫ y in Ω, hsNormSq b (fderiv ℝ v y) = ∫ y : H, hsNormSq b (fderiv ℝ v y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [hzero_out y hy, hsNormSq_zero]
  have heq_symm : ∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ v y)) =
      ∫ y : H, hsNormSq b (symmPartOp (fderiv ℝ v y)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [hzero_out y hy, symmPartOp_zero, hsNormSq_zero]
  have hcut := setIntegral_symm_smul_le b hΩ_open.measurableSet hρ_c hρ_rng hdρ hw_c1 hw_cpt
  rw [← heq_grad, ← heq_symm] at hwhole
  linarith

/-- Boundary partition-of-unity piece: transport via a Lipschitz chart `g` to the epigraph of `φ`
and apply Nitsche's epigraph Korn inequality. -/
private theorem boundary_patch_korn_bound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E)))
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ_open : IsOpen Ω) {L : ℝ≥0}
    {g : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b_r : ℝ}
    (hchart : Ω.IsLipschitzChartWith L g φ a b_r)
    {ρ : WithLp 2 (ℝ × E) → ℝ} (hρ_c : ContDiff ℝ ∞ ρ) (hρ_rng : range ρ ⊆ Icc 0 1)
    (hρ_cpt : HasCompactSupport ρ)
    (hρ_supp : tsupport ρ ⊆ g ⁻¹' TauCeti.normalCylinder (a - 2 * L * b_r) b_r) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E),
        ContDiff ℝ 1 w → HasCompactSupport w →
        ∫ y in Ω, hsNormSq b (fderiv ℝ (fun q ↦ ρ q • w q) y) ≤
          C * ((∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
            M * ∫ y in Ω, ‖w y‖ ^ 2) := by
  let H := WithLp 2 (ℝ × E)
  obtain ⟨C_ep, hC_ep_pos, h_ep⟩ := epigraph_korn_inequality b hchart.lipschitzWith
  obtain ⟨M₀, hM₀⟩ :=
    ((hρ_c.of_le (by simp)).continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (hρ_cpt.fderiv ℝ).norm
  let M : ℝ := max M₀ 0
  have hdρ : ∀ y : H, ‖fderiv ℝ ρ y‖ ≤ M := fun y ↦ (hM₀ ⟨y, rfl⟩).trans (le_max_left M₀ 0)
  have hb_pos : 0 < b_r := ((Set.isLipschitzChartWith_iff Ω L g φ a b_r).1 hchart).2.1
  have hcyl_sub : TauCeti.normalCylinder (E := E) (a - 2 * L * b_r) b_r ⊆
      TauCeti.normalCylinder (E := E) a b_r :=
    TauCeti.normalCylinder_mono (by nlinarith [L.coe_nonneg, hb_pos]) le_rfl
  refine ⟨2 * C_ep, M ^ 2, by positivity, sq_nonneg M, fun w hw_c1 hw_cpt ↦ ?_⟩
  let v : H → H := fun q ↦ ρ q • w q
  have hv_c1 : ContDiff ℝ 1 v := (hρ_c.of_le (by simp)).smul hw_c1
  have hv_cpt : HasCompactSupport v := hρ_cpt.smul_right
  have hv_supp : tsupport v ⊆ g ⁻¹' TauCeti.normalCylinder a b_r :=
    ((tsupport_smul_subset_left ρ w).trans hρ_supp).trans (preimage_mono hcyl_sub)
  let u : H → H := fun z ↦ g.linearIsometryEquiv (v (g.symm z))
  have haff : (g.symm : H → H) = fun q ↦ g.linearIsometryEquiv.symm q + g.symm 0 :=
    funext fun q ↦ g.injective <| by
      have h := g.map_vadd (g.symm 0) (g.linearIsometryEquiv.symm q)
      simp only [vadd_eq_add, LinearIsometryEquiv.apply_symm_apply,
        AffineIsometryEquiv.apply_symm_apply, add_zero] at h
      rw [AffineIsometryEquiv.apply_symm_apply, h]
  have hgsymm_c1 : ContDiff ℝ 1 (g.symm : H → H) := by
    rw [haff]
    exact (g.linearIsometryEquiv.symm.toContinuousLinearEquiv.contDiff (n := 1)).add
      contDiff_const
  have hu_c1 : ContDiff ℝ 1 u :=
    (g.linearIsometryEquiv.toContinuousLinearEquiv.contDiff (n := 1)).comp
      (hv_c1.comp hgsymm_c1)
  have hu_cpt : HasCompactSupport u :=
    (hv_cpt.comp_homeomorph g.symm.toHomeomorph).comp_left (map_zero g.linearIsometryEquiv)
  have hgsymm_fd : ∀ z : H, HasFDerivAt (g.symm : H → H)
      (g.linearIsometryEquiv.symm.toContinuousLinearEquiv : H →L[ℝ] H) z := fun z ↦ by
    rw [haff]
    exact (g.linearIsometryEquiv.symm.toContinuousLinearEquiv : H →L[ℝ] H).hasFDerivAt.add_const _
  have hu_fd : ∀ z : H, fderiv ℝ u z =
      (g.linearIsometryEquiv.toContinuousLinearEquiv : H →L[ℝ] H).comp
        ((fderiv ℝ v (g.symm z)).comp
          (g.linearIsometryEquiv.symm.toContinuousLinearEquiv : H →L[ℝ] H)) := fun z ↦ by
    have hv_d := (hv_c1.differentiable one_ne_zero (g.symm z)).hasFDerivAt
    have hcomp := hv_d.comp z (hgsymm_fd z)
    have hu_d :=
      (g.linearIsometryEquiv.toContinuousLinearEquiv : H →L[ℝ] H).hasFDerivAt.comp z hcomp
    exact hu_d.fderiv
  have hhs_u : ∀ z : H, hsNormSq b (fderiv ℝ u z) = hsNormSq b (fderiv ℝ v (g.symm z)) := fun z ↦ by
    rw [hu_fd z]
    exact hsNormSq_conj_isometry g.linearIsometryEquiv b b (fderiv ℝ v (g.symm z))
  have hsymm_u : ∀ z : H,
      hsNormSq b (symmPartOp (fderiv ℝ u z)) =
        hsNormSq b (symmPartOp (fderiv ℝ v (g.symm z))) := fun z ↦ by
    rw [hu_fd z, symmPartOp_conj_isometry]
    exact hsNormSq_conj_isometry g.linearIsometryEquiv b b (symmPartOp (fderiv ℝ v (g.symm z)))
  let Gpos : Set H := {z : H | φ z.snd < z.fst}
  have hGpos_meas : MeasurableSet Gpos :=
    (isOpen_lt (hchart.lipschitzWith.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
      (WithLp.prod_continuous_ofLp 2 ℝ E).fst).measurableSet
  have hpre_meas : MeasurableSet (g.symm ⁻¹' Ω) :=
    (hΩ_open.preimage g.symm.continuous).measurableSet
  have hzero_out : ∀ z : H, z ∉ TauCeti.normalCylinder a b_r → fderiv ℝ v (g.symm z) = 0 :=
    fun z hz ↦ by
      have hnot : g.symm z ∉ tsupport v := fun hm ↦ by
        have hmem := hv_supp hm
        simp only [mem_preimage, AffineIsometryEquiv.apply_symm_apply] at hmem
        exact hz hmem
      have hev : v =ᶠ[𝓝 (g.symm z)] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      rw [hev.fderiv_eq, show (0 : H → H) = fun _ ↦ (0 : H) from rfl, fderiv_const_apply]
  have hind_grad : Gpos.indicator (fun z ↦ hsNormSq b (fderiv ℝ u z)) =
      (g.symm ⁻¹' Ω).indicator (fun z ↦ hsNormSq b (fderiv ℝ v (g.symm z))) := by
    funext z
    by_cases hcyl : z ∈ TauCeti.normalCylinder a b_r
    · have hiff : z ∈ Gpos ↔ z ∈ g.symm ⁻¹' Ω := (hchart.symm_mem_iff hcyl).symm
      by_cases hmem : z ∈ Gpos
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.1 hmem), hhs_u z]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.2 hmem)]
    · have hv0 := hzero_out z hcyl
      have hu0 : hsNormSq b (fderiv ℝ u z) = 0 := by rw [hhs_u z, hv0, hsNormSq_zero]
      have hv_hs0 : hsNormSq b (fderiv ℝ v (g.symm z)) = 0 := by rw [hv0, hsNormSq_zero]
      by_cases h1 : z ∈ Gpos <;> by_cases h2 : z ∈ g.symm ⁻¹' Ω <;>
        simp [h1, h2, hu0, hv_hs0]
  have hind_symm : Gpos.indicator (fun z ↦ hsNormSq b (symmPartOp (fderiv ℝ u z))) =
      (g.symm ⁻¹' Ω).indicator (fun z ↦ hsNormSq b (symmPartOp (fderiv ℝ v (g.symm z)))) := by
    funext z
    by_cases hcyl : z ∈ TauCeti.normalCylinder a b_r
    · have hiff : z ∈ Gpos ↔ z ∈ g.symm ⁻¹' Ω := (hchart.symm_mem_iff hcyl).symm
      by_cases hmem : z ∈ Gpos
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.1 hmem), hsymm_u z]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.2 hmem)]
    · have hv0 := hzero_out z hcyl
      have hu0 : hsNormSq b (symmPartOp (fderiv ℝ u z)) = 0 := by
        rw [hsymm_u z, hv0, symmPartOp_zero, hsNormSq_zero]
      have hv_hs0 : hsNormSq b (symmPartOp (fderiv ℝ v (g.symm z))) = 0 := by
        rw [hv0, symmPartOp_zero, hsNormSq_zero]
      by_cases h1 : z ∈ Gpos <;> by_cases h2 : z ∈ g.symm ⁻¹' Ω <;>
        simp [h1, h2, hu0, hv_hs0]
  have hmp := g.symm.measurePreserving
  have hemb := g.symm.toHomeomorph.measurableEmbedding
  have hgrad_eq : ∫ y in Ω, hsNormSq b (fderiv ℝ v y) = ∫ z in Gpos, hsNormSq b (fderiv ℝ u z) := by
    rw [← hmp.setIntegral_preimage_emb hemb (fun y ↦ hsNormSq b (fderiv ℝ v y)) Ω,
      ← integral_indicator hpre_meas, ← hind_grad, integral_indicator hGpos_meas]
  have hsymm_eq : ∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ v y)) =
      ∫ z in Gpos, hsNormSq b (symmPartOp (fderiv ℝ u z)) := by
    rw [← hmp.setIntegral_preimage_emb hemb (fun y ↦ hsNormSq b (symmPartOp (fderiv ℝ v y))) Ω,
      ← integral_indicator hpre_meas, ← hind_symm, integral_indicator hGpos_meas]
  have hep_bd := h_ep u hu_c1 hu_cpt
  have hcut := setIntegral_symm_smul_le b hΩ_open.measurableSet hρ_c hρ_rng hdρ hw_c1 hw_cpt
  calc ∫ y in Ω, hsNormSq b (fderiv ℝ v y)
      = ∫ z in Gpos, hsNormSq b (fderiv ℝ u z) := hgrad_eq
    _ ≤ C_ep * ∫ z in Gpos, hsNormSq b (symmPartOp (fderiv ℝ u z)) := hep_bd
    _ = C_ep * ∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ v y)) := by rw [hsymm_eq]
    _ ≤ C_ep * (2 * (∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
          2 * M ^ 2 * ∫ y in Ω, ‖w y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcut hC_ep_pos.le
    _ = 2 * C_ep * ((∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
          M ^ 2 * ∫ y in Ω, ‖w y‖ ^ 2) := by ring

/-- **Smooth Korn's Second Inequality on Bounded Lipschitz Domains**: for every bounded Lipschitz
domain `Ω ⊆ WithLp 2 (ℝ × E)`, there exists `K ≥ 0` such that every `w ∈ C_c¹` satisfies
`∫_Ω ‖Dw‖_HS² ≤ K (∫_Ω ‖symmPartOp (Dw)‖_HS² + ∫_Ω ‖w‖²)`. -/
private theorem smooth_korn_second_isLipschitzDomainWith {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E)))
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E),
        ContDiff ℝ 1 w → HasCompactSupport w →
        ∫ y in Ω, hsNormSq b (fderiv ℝ w y) ≤
          K * ((∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
            ∫ y in Ω, ‖w y‖ ^ 2) := by
  let H := WithLp 2 (ℝ × E)
  have hΩ_open : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).1
  obtain ⟨t, e, φ, a, b_r, ψ₀, ψ, hchart, hψ₀, hψ, hsum⟩ := hΩ.exists_contDiff_partitionOfUnity hb
  rcases hψ₀ with ⟨hψ₀_c, hψ₀_rng, hψ₀_cpt, hψ₀_supp⟩
  obtain ⟨M₀, hM₀_nn, hint0⟩ := interior_patch_korn_bound b hΩ_open hψ₀_c hψ₀_rng hψ₀_cpt hψ₀_supp
  have hpatch : ∀ x ∈ t, ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ w : H → H, ContDiff ℝ 1 w → HasCompactSupport w →
        ∫ y in Ω, hsNormSq b (fderiv ℝ (fun q ↦ ψ x q • w q) y) ≤
          C * ((∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
            M * ∫ y in Ω, ‖w y‖ ^ 2) := fun x hx ↦
    boundary_patch_korn_bound b hΩ_open (hchart x hx).2.2.1 (hψ x hx).1 (hψ x hx).2.1
      (hψ x hx).2.2.1 (hψ x hx).2.2.2
  classical
  let Cx : H → ℝ := fun x ↦ if hx : x ∈ t then (hpatch x hx).choose else 0
  let Mx : H → ℝ := fun x ↦ if hx : x ∈ t then (hpatch x hx).choose_spec.choose else 0
  have hCx_nn : ∀ x ∈ t, 0 ≤ Cx x := fun x hx ↦ by
    simp only [Cx, dite_eq_left hx]
    exact (hpatch x hx).choose_spec.choose_spec.1
  have hMx_nn : ∀ x ∈ t, 0 ≤ Mx x := fun x hx ↦ by
    simp only [Mx, dite_eq_left hx]
    exact (hpatch x hx).choose_spec.choose_spec.2.1
  have hpatch_le : ∀ x ∈ t, ∀ w : H → H, ContDiff ℝ 1 w → HasCompactSupport w →
      ∫ y in Ω, hsNormSq b (fderiv ℝ (fun q ↦ ψ x q • w q) y) ≤
        Cx x * ((∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))) +
          Mx x * ∫ y in Ω, ‖w y‖ ^ 2) := fun x hx ↦ by
    simp only [Cx, Mx, dite_eq_left hx]
    exact (hpatch x hx).choose_spec.choose_spec.2.2
  let K₁ : ℝ := 8 + 2 * (t.card : ℝ) * ∑ x ∈ t, Cx x
  let K₂ : ℝ := 8 * M₀ ^ 2 + 2 * (t.card : ℝ) * ∑ x ∈ t, Cx x * Mx x
  let K : ℝ := max K₁ K₂
  have hK₁_nn : 0 ≤ K₁ :=
    add_nonneg (by norm_num) (mul_nonneg (by positivity) (Finset.sum_nonneg hCx_nn))
  have hK_nn : 0 ≤ K := hK₁_nn.trans (le_max_left K₁ K₂)
  refine ⟨K, hK_nn, fun w hw_c1 hw_cpt ↦ ?_⟩
  let v₀ : H → H := fun q ↦ ψ₀ q • w q
  let vx : H → H → H := fun x q ↦ ψ x q • w q
  have hv₀_c1 : ContDiff ℝ 1 v₀ := (hψ₀_c.of_le (by simp)).smul hw_c1
  have hv₀_cpt : HasCompactSupport v₀ := hψ₀_cpt.smul_right
  have hvx_c1 : ∀ x ∈ t, ContDiff ℝ 1 (vx x) := fun x hx ↦
    ((hψ x hx).1.of_le (by simp)).smul hw_c1
  have hvx_cpt : ∀ x ∈ t, HasCompactSupport (vx x) := fun x hx ↦ (hψ x hx).2.2.1.smul_right
  have hpt : ∀ y ∈ Ω, hsNormSq b (fderiv ℝ w y) ≤
      2 * hsNormSq b (fderiv ℝ v₀ y) +
        2 * (t.card : ℝ) * ∑ x ∈ t, hsNormSq b (fderiv ℝ (vx x) y) := fun y hy ↦ by
    have hev : w =ᶠ[𝓝 y] fun q ↦ v₀ q + ∑ x ∈ t, vx x q := by
      filter_upwards [hΩ_open.mem_nhds hy] with q hq
      have h1 := hsum q (subset_closure hq)
      simp only [v₀, vx, ← Finset.sum_smul, ← add_smul, h1, one_smul]
    have hfd_sum : HasFDerivAt (fun q ↦ ∑ x ∈ t, vx x q)
        (∑ x ∈ t, fderiv ℝ (vx x) y) y :=
      HasFDerivAt.fun_sum fun x hx ↦ ((hvx_c1 x hx).differentiable one_ne_zero y).hasFDerivAt
    have hfd_tot : HasFDerivAt (fun q ↦ v₀ q + ∑ x ∈ t, vx x q)
        (fderiv ℝ v₀ y + ∑ x ∈ t, fderiv ℝ (vx x) y) y :=
      ((hv₀_c1.differentiable one_ne_zero y).hasFDerivAt).add hfd_sum
    have hfd_eq : fderiv ℝ w y = fderiv ℝ v₀ y + ∑ x ∈ t, fderiv ℝ (vx x) y := by
      rw [hev.fderiv_eq, hfd_tot.fderiv]
    rw [hfd_eq]
    have h1 := hsNormSq_add_le b (fderiv ℝ v₀ y) (∑ x ∈ t, fderiv ℝ (vx x) y)
    have h2 := hsNormSq_sum_le b t (fun x ↦ fderiv ℝ (vx x) y)
    linarith
  have hint_w := integrableOn_hsNormSq_fderiv b hw_c1 hw_cpt Ω
  have hint_v₀ := integrableOn_hsNormSq_fderiv b hv₀_c1 hv₀_cpt Ω
  have hint_vx : ∀ x ∈ t, IntegrableOn (fun y ↦ hsNormSq b (fderiv ℝ (vx x) y)) Ω volume :=
    fun x hx ↦ integrableOn_hsNormSq_fderiv b (hvx_c1 x hx) (hvx_cpt x hx) Ω
  have hint_sum : IntegrableOn (fun y ↦ ∑ x ∈ t, hsNormSq b (fderiv ℝ (vx x) y)) Ω volume :=
    integrable_finsetSum t hint_vx
  have hstep1 : ∫ y in Ω, hsNormSq b (fderiv ℝ w y) ≤
      2 * (∫ y in Ω, hsNormSq b (fderiv ℝ v₀ y)) +
        2 * (t.card : ℝ) * ∑ x ∈ t, ∫ y in Ω, hsNormSq b (fderiv ℝ (vx x) y) := by
    have hmono := setIntegral_mono_on hint_w
      ((hint_v₀.const_mul 2).fun_add (hint_sum.const_mul (2 * (t.card : ℝ))))
      hΩ_open.measurableSet hpt
    have hrhs : ∫ y in Ω, (2 * hsNormSq b (fderiv ℝ v₀ y) +
          2 * (t.card : ℝ) * ∑ x ∈ t, hsNormSq b (fderiv ℝ (vx x) y)) =
        2 * (∫ y in Ω, hsNormSq b (fderiv ℝ v₀ y)) +
          2 * (t.card : ℝ) * ∑ x ∈ t, ∫ y in Ω, hsNormSq b (fderiv ℝ (vx x) y) := by
      rw [integral_add (hint_v₀.const_mul 2) (hint_sum.const_mul (2 * (t.card : ℝ))),
        integral_const_mul, integral_const_mul, integral_finsetSum t hint_vx]
    exact hmono.trans_eq hrhs
  let I_S : ℝ := ∫ y in Ω, hsNormSq b (symmPartOp (fderiv ℝ w y))
  let I_N : ℝ := ∫ y in Ω, ‖w y‖ ^ 2
  have hI_S_nn : 0 ≤ I_S :=
    setIntegral_nonneg hΩ_open.measurableSet fun y _ ↦ hsNormSq_nonneg b _
  have hI_N_nn : 0 ≤ I_N :=
    setIntegral_nonneg hΩ_open.measurableSet fun y _ ↦ sq_nonneg _
  have h0 : ∫ y in Ω, hsNormSq b (fderiv ℝ v₀ y) ≤ 4 * I_S + 4 * M₀ ^ 2 * I_N :=
    hint0 w hw_c1 hw_cpt
  have hsum_bd : ∑ x ∈ t, ∫ y in Ω, hsNormSq b (fderiv ℝ (vx x) y) ≤
      (∑ x ∈ t, Cx x) * I_S + (∑ x ∈ t, Cx x * Mx x) * I_N := by
    calc ∑ x ∈ t, ∫ y in Ω, hsNormSq b (fderiv ℝ (vx x) y)
        ≤ ∑ x ∈ t, (Cx x * I_S + (Cx x * Mx x) * I_N) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have h := hpatch_le x hx w hw_c1 hw_cpt
          linarith
      _ = (∑ x ∈ t, Cx x) * I_S + (∑ x ∈ t, Cx x * Mx x) * I_N := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hcomb : ∫ y in Ω, hsNormSq b (fderiv ℝ w y) ≤ K₁ * I_S + K₂ * I_N := by
    have hcard_nn : (0 : ℝ) ≤ 2 * (t.card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_bd hcard_nn
    dsimp only [K₁, K₂]
    linarith
  have hK1 : K₁ * I_S ≤ K * I_S := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hI_S_nn
  have hK2 : K₂ * I_N ≤ K * I_N := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hI_N_nn
  linarith

end SmoothLipschitzKorn

/-! ### Section 3: Density Bridge and Proof of Korn's Second Inequality -/

section DensityBridge

private theorem denseRange_pull_testFunction_vec {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))}
    {L : ℝ≥0}
    (hLD : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).IsLipschitzDomainWith L)
    (hbdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
    (hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹' (Ω' : Set _))
    (hΩ'_pre : (Ω' : Set _) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹' (Ω : Set _)) :
    DenseRange (fun Φ : Fin d →
        𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ) ↦
      (WithLp.toLp 2 (fun i : Fin d ↦
        W1p.compAffineIsometryEquivL (euclideanSplitEquiv hd).toAffineIsometryEquiv hΩ_pre
          (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (Φ i)))) :
        SobolevH1Vec Ω)) := by
  let eA := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let res : 𝓓((⊤ : Opens _), ℝ) → W1p volume Ω' 2 := fun φ ↦
    W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let pull : W1p volume Ω' 2 →L[ℝ] W1p volume Ω 2 := W1p.compAffineIsometryEquivL eA hΩ_pre
  have hres_dense : DenseRange res :=
    W1p.denseRange_restrictL_ofTestFunctionₗ_top (by norm_num) hLD hbdd
  rw [Metric.denseRange_iff]
  intro u ε hε
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcomp : ∀ i : Fin d, ∃ φ : 𝓓((⊤ : Opens _), ℝ),
      dist (W1p.compAffineIsometryEquivL eA.symm hΩ'_pre (u i)) (res φ) < ε / d := fun i ↦
    Metric.denseRange_iff.1 hres_dense
      (W1p.compAffineIsometryEquivL eA.symm hΩ'_pre (u i)) (ε / d) (div_pos hε hd_pos)
  choose Φ hΦ using hcomp
  refine ⟨Φ, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖u - WithLp.toLp 2 (fun i : Fin d ↦ pull (res (Φ i)))‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin d,
        ‖(u - WithLp.toLp 2 (fun k : Fin d ↦ pull (res (Φ k)))) i‖ ^ 2 < (ε / d) ^ 2 := fun i ↦ by
      have hback : pull (W1p.compAffineIsometryEquivL eA.symm hΩ'_pre (u i)) = u i :=
        W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL eA.symm hΩ'_pre hΩ_pre (u i)
      have hnorm : ‖(u - WithLp.toLp 2 (fun k : Fin d ↦ pull (res (Φ k)))) i‖ ≤
          ‖W1p.compAffineIsometryEquivL eA.symm hΩ'_pre (u i) - res (Φ i)‖ := by
        have heq : (u - WithLp.toLp 2 (fun k : Fin d ↦ pull (res (Φ k)))) i =
            pull (W1p.compAffineIsometryEquivL eA.symm hΩ'_pre (u i) - res (Φ i)) := by
          simp only [PiLp.sub_apply, map_sub, hback]
        rw [heq]
        exact W1p.norm_compAffineIsometryEquivL_le eA hΩ_pre _
      have hlt : ‖(u - WithLp.toLp 2 (fun k : Fin d ↦ pull (res (Φ k)))) i‖ < ε / d :=
        hnorm.trans_lt (by simpa only [dist_eq_norm] using hΦ i)
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    have hsum_lt : ∑ i : Fin d,
        ‖(u - WithLp.toLp 2 (fun k : Fin d ↦ pull (res (Φ k)))) i‖ ^ 2 <
        ∑ _i : Fin d, (ε / d) ^ 2 := by
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm i
    have hval : (∑ _i : Fin d, (ε / d) ^ 2) = ε ^ 2 / d := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']
    have hle : ε ^ 2 / d ≤ ε ^ 2 := div_le_self (sq_nonneg ε) hd_ge
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

private theorem korn_bound_of_testFunction_vec {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))}
    (hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹' (Ω' : Set _))
    {K : ℝ}
    (hsmooth : ∀ w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))),
      ContDiff ℝ 1 w → HasCompactSupport w →
      ∫ y in (Ω' : Set _),
          hsNormSq ((EuclideanSpace.basisFun (Fin d) ℝ).map (euclideanSplitEquiv hd))
            (fderiv ℝ w y) ≤
        K * ((∫ y in (Ω' : Set _),
          hsNormSq ((EuclideanSpace.basisFun (Fin d) ℝ).map (euclideanSplitEquiv hd))
            (symmPartOp (fderiv ℝ w y))) +
          ∫ y in (Ω' : Set _), ‖w y‖ ^ 2))
    (Φ : Fin d → 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ)) :
    let u : SobolevH1Vec Ω := WithLp.toLp 2 (fun i : Fin d ↦
      W1p.compAffineIsometryEquivL (euclideanSplitEquiv hd).toAffineIsometryEquiv hΩ_pre
        (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (Φ i))))
    ‖sobolevGradL u‖ ^ 2 ≤ K * (‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2) := by
  intro u
  let e := euclideanSplitEquiv hd
  let eA := e.toAffineIsometryEquiv
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).map e
  let w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    fun y ↦ ∑ i : Fin d, (Φ i y) • b i
  let res : 𝓓((⊤ : Opens _), ℝ) → W1p volume Ω' 2 := fun φ ↦
    W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hmp : MeasurePreserving eA
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set _)) := by
    have h := eA.measurePreserving.restrict_preimage_emb eA.toHomeomorph.measurableEmbedding
      (Ω' : Set _)
    rwa [← hΩ_pre] at h
  have hw_c1 : ContDiff ℝ 1 w :=
    ContDiff.sum fun i _ ↦ ((Φ i).contDiff.of_le (by simp)).smul contDiff_const
  have hw_cpt : HasCompactSupport w := by
    have h : w = ∑ i : Fin d, fun y ↦ (Φ i y) • b i := by
      funext y; simp [w, Finset.sum_apply]
    rw [h]
    exact HasCompactSupport.finset_sum fun i _ ↦ (Φ i).hasCompactSupport.smul_right
  have hb_orth : ∀ k i : Fin d, ⟪b k, b i⟫_ℝ = if k = i then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  have hw_inner : ∀ y (i : Fin d), ⟪w y, b i⟫_ℝ = Φ i y := fun y i ↦ by
    simp only [w, sum_inner, real_inner_smul_left]
    have hterm : ∀ k : Fin d, Φ k y * ⟪b k, b i⟫_ℝ = if k = i then Φ i y else 0 := fun k ↦ by
      rw [hb_orth k i]
      split_ifs with hki
      · subst hki; ring
      · ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hw_norm_sq : ∀ y, ‖w y‖ ^ 2 = ∑ i : Fin d, (Φ i y) ^ 2 := fun y ↦ by
    rw [← b.sum_sq_inner_left (w y)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_inner y i]
  have hw_fderiv_inner : ∀ y (i j : Fin d),
      ⟪fderiv ℝ w y (b j), b i⟫_ℝ = ⟪∇ (Φ i : _ → ℝ) y, b j⟫_ℝ := fun y i j ↦ by
    have hfd : HasFDerivAt w (∑ k : Fin d, (fderiv ℝ (Φ k : _ → ℝ) y).smulRight (b k)) y :=
      HasFDerivAt.fun_sum fun k _ ↦
        (((Φ k).contDiff.of_le (by simp)).differentiable one_ne_zero y).hasFDerivAt.smul_const
          (b k)
    rw [hfd.fderiv, sum_apply, sum_inner]
    have hterm : ∀ k : Fin d,
        ⟪((fderiv ℝ (Φ k : _ → ℝ) y).smulRight (b k)) (b j), b i⟫_ℝ =
          if k = i then fderiv ℝ (Φ i : _ → ℝ) y (b j) else 0 := fun k ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left]
      rw [hb_orth k i]
      split_ifs with hki
      · subst hki; ring
      · ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_gradient_left]
  have hval_ae : ∀ i : Fin d,
      W1p.value (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ Φ i (eA x) := fun i ↦ by
    have h1 : W1p.value (res (Φ i)) =ᵐ[volume.restrict (Ω' : Set _)] (Φ i : _ → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω' ≤ ⊤) (Φ i)
    have h2 := hmp.quasiMeasurePreserving.ae_eq_comp h1
    exact (W1p.value_compAffineIsometryEquivL_ae eA hΩ_pre (res (Φ i))).trans h2
  have hpart_ae : ∀ i j : Fin d,
      w1pPartialDerivL j (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ⟪fderiv ℝ w (eA x) (b j), b i⟫_ℝ := fun i j ↦ by
    have hg1 : W1p.gradient (res (Φ i)) =ᵐ[volume.restrict (Ω' : Set _)]
        _root_.gradient (Φ i : _ → ℝ) :=
      (W1p.gradient_restrictL_ae (le_top : Ω' ≤ ⊤) _).trans
        (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (Φ i)))
    have hg2 := hmp.quasiMeasurePreserving.ae_eq_comp hg1
    have hg3 := W1p.gradient_compAffineIsometryEquivL_ae eA hΩ_pre (res (Φ i))
    filter_upwards [w1pPartialDerivL_apply_ae j (u i), hg3, hg2] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx3
    have he_lin : eA.linearIsometryEquiv = e := rfl
    rw [hx1, hx2, hx3, he_lin, ← e.inner_map_map, e.apply_symm_apply]
    have hbj : e (EuclideanSpace.single j (1 : ℝ)) = b j := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hbj, ← hw_fderiv_inner (eA x) i j]
  have hnorm_val : ‖sobolevH1VecValueL u‖ ^ 2 = ∫ y in (Ω' : Set _), ‖w y‖ ^ 2 := by
    rw [norm_sobolevH1VecValueL_sq_eq]
    have hterm (i : Fin d) : ‖W1p.value (u i)‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (Φ i (eA x)) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hval_ae i] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hint (i : Fin d) : Integrable (fun x ↦ (Φ i (eA x)) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine ((Lp.memLp (W1p.value (u i))).norm.integrable_sq).congr ?_
      filter_upwards [hval_ae i] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i : Fin d, (Φ i (eA x)) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w (eA x)‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (hw_norm_sq (eA x)).symm)
    rw [hcongr, hΩ_pre]
    exact eA.measurePreserving.setIntegral_preimage_emb eA.toHomeomorph.measurableEmbedding
      (fun y ↦ ‖w y‖ ^ 2) (Ω' : Set _)
  have hnorm_grad : ‖sobolevGradL u‖ ^ 2 =
      ∫ y in (Ω' : Set _), hsNormSq b (fderiv ℝ w y) := by
    have hsum_ij : ‖sobolevGradL u‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialDerivL j (u i)‖ ^ 2 := by
      rw [norm_sobolevGradL_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ (sum_norm_sq_w1pPartialDerivL_eq (u i)).symm
    have hterm (i j : Fin d) : ‖w1pPartialDerivL j (u i)‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪fderiv ℝ w (eA x) (b j), b i⟫_ℝ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hpart_ae i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hint (i j : Fin d) : Integrable (fun x ↦ ⟪fderiv ℝ w (eA x) (b j), b i⟫_ℝ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine ((Lp.memLp (w1pPartialDerivL j (u i))).norm.integrable_sq).congr ?_
      filter_upwards [hpart_ae i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hsum_ij]
    simp_rw [hterm]
    calc ∑ i : Fin d, ∑ j : Fin d,
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪fderiv ℝ w (eA x) (b j), b i⟫_ℝ ^ 2
        = ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ j : Fin d, ⟪fderiv ℝ w (eA x) (b j), b i⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ i : Fin d, ∑ j : Fin d, ⟪fderiv ℝ w (eA x) (b j), b i⟫_ℝ ^ 2 :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), hsNormSq b (fderiv ℝ w (eA x)) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hsNormSq_eq_sum_inner_sq, Finset.sum_comm]
      _ = ∫ y in (Ω' : Set _), hsNormSq b (fderiv ℝ w y) := by
          rw [hΩ_pre]
          exact eA.measurePreserving.setIntegral_preimage_emb eA.toHomeomorph.measurableEmbedding
            (fun y ↦ hsNormSq b (fderiv ℝ w y)) (Ω' : Set _)
  have hnorm_symm : ‖sobolevSymmStrainL u‖ ^ 2 =
      ∫ y in (Ω' : Set _), hsNormSq b (symmPartOp (fderiv ℝ w y)) := by
    have hsum_ij : ‖sobolevSymmStrainL u‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, ‖sobolevSymmStrainL u i j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ PiLp.norm_sq_eq_of_L2 _ _
    have hae_symm (i j : Fin d) :
        sobolevSymmStrainL u i j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ⟪symmPartOp (fderiv ℝ w (eA x)) (b j), b i⟫_ℝ := by
      rw [sobolevSymmStrainL_apply]
      have hsm := Lp.coeFn_smul (1 / 2 : ℝ)
        (w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j))
      have hadd := Lp.coeFn_add (w1pPartialDerivL j (u i)) (w1pPartialDerivL i (u j))
      filter_upwards [hsm, hadd, hpart_ae i j, hpart_ae j i] with x hxsm hxadd h1 h2
      rw [hxsm, Pi.smul_apply, hxadd, Pi.add_apply, h1, h2, smul_eq_mul, inner_symmPartOp,
        real_inner_comm (b j)]
    have hterm (i j : Fin d) : ‖sobolevSymmStrainL u i j‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪symmPartOp (fderiv ℝ w (eA x)) (b j), b i⟫_ℝ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hae_symm i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hint (i j : Fin d) : Integrable
        (fun x ↦ ⟪symmPartOp (fderiv ℝ w (eA x)) (b j), b i⟫_ℝ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine ((Lp.memLp (sobolevSymmStrainL u i j)).norm.integrable_sq).congr ?_
      filter_upwards [hae_symm i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hsum_ij]
    simp_rw [hterm]
    calc ∑ i : Fin d, ∑ j : Fin d,
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ⟪symmPartOp (fderiv ℝ w (eA x)) (b j), b i⟫_ℝ ^ 2
        = ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ j : Fin d, ⟪symmPartOp (fderiv ℝ w (eA x)) (b j), b i⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ i : Fin d, ∑ j : Fin d, ⟪symmPartOp (fderiv ℝ w (eA x)) (b j), b i⟫_ℝ ^ 2 :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            hsNormSq b (symmPartOp (fderiv ℝ w (eA x))) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hsNormSq_eq_sum_inner_sq, Finset.sum_comm]
      _ = ∫ y in (Ω' : Set _), hsNormSq b (symmPartOp (fderiv ℝ w y)) := by
          rw [hΩ_pre]
          exact eA.measurePreserving.setIntegral_preimage_emb eA.toHomeomorph.measurableEmbedding
            (fun y ↦ hsNormSq b (symmPartOp (fderiv ℝ w y))) (Ω' : Set _)
  rw [hnorm_grad, hnorm_symm, hnorm_val]
  exact hsmooth w hw_c1 hw_cpt

/-- Pure-proof under standard Lean axioms of Korn's second inequality on bounded Lipschitz
domains. -/
theorem korn_second_inequality_proof {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH1Vec Ω,
      C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2 := by
  let e := euclideanSplitEquiv hd
  let eA := e.toAffineIsometryEquiv
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).map e
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin d))) = eA ⁻¹' (Ω' : Set _) := by
    ext x
    change x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ↔
      e x ∈ e '' (Ω : Set (EuclideanSpace ℝ (Fin d)))
    exact e.injective.mem_set_image.symm
  have hΩ'_pre : (Ω' : Set _) = eA.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    change y ∈ e '' (Ω : Set (EuclideanSpace ℝ (Fin d))) ↔
      eA.symm y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hsymm : eA.symm y = e.symm y := rfl
    rw [hsymm]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  obtain ⟨L, hLD, hbdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  obtain ⟨K, hK_nn, hsmooth⟩ := smooth_korn_second_isLipschitzDomainWith b hLD hbdd
  let S : Set (SobolevH1Vec Ω) :=
    {u | ‖sobolevGradL u‖ ^ 2 ≤
      K * (‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2)}
  have hS_closed : IsClosed S :=
    isClosed_le ((sobolevGradL.continuous.norm).pow 2)
      (continuous_const.mul
        (((sobolevSymmStrainL.continuous.norm).pow 2).add
          ((sobolevH1VecValueL.continuous.norm).pow 2)))
  have hF_dense := denseRange_pull_testFunction_vec hd hLD hbdd hΩ_pre hΩ'_pre
  have hmem_S : ∀ Φ : Fin d →
      𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ),
      (WithLp.toLp 2 (fun i : Fin d ↦
        W1p.compAffineIsometryEquivL eA hΩ_pre
          (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (Φ i)))) :
        SobolevH1Vec Ω) ∈ S :=
    fun Φ ↦ korn_bound_of_testFunction_vec hd hΩ_pre hsmooth Φ
  have hall : ∀ u : SobolevH1Vec Ω, u ∈ S := fun u ↦
    (hF_dense.closure_eq ▸ hS_closed.closure_subset_iff.2 (Set.range_subset_iff.2 hmem_S))
      (Set.mem_univ u)
  refine ⟨1 / (K + 1), by positivity, fun u ↦ ?_⟩
  have hu : ‖sobolevGradL u‖ ^ 2 ≤
      K * (‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2) := hall u
  have hdecomp := norm_sobolevH1Vec_sq_eq u
  have hK1_pos : (0 : ℝ) < K + 1 := by linarith
  have hle : ‖u‖ ^ 2 ≤ (K + 1) * (‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2) := by
    nlinarith [sq_nonneg ‖sobolevSymmStrainL u‖, sq_nonneg ‖sobolevH1VecValueL u‖]
  calc (1 / (K + 1)) * ‖u‖ ^ 2
      ≤ (1 / (K + 1)) * ((K + 1) * (‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2 := by
        field_simp [hK1_pos.ne']

end DensityBridge

end TauCeti.PDE
