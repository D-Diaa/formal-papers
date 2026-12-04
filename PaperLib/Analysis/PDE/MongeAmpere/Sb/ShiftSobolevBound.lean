/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.TangentialShiftW2s

import PaperLib.Analysis.PDE.MongeAmpere.Sb.JacobiIdentity
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform `W^{2,s}` Bounds and Cauchy Convergence for Tangential Double Shifts

Combines the differentiated Jacobi identity (`strongNonDivergenceOp_shiftDir2_ae`), pointwise RHS
and stability bounds (`jacobiShiftRHS_pointwise_le`, `jacobiShiftRHS_sub_pointwise_le`), inverse
Hessian Lipschitz bounds (`inv_hessian_holder_lipschitz`), and uniform boundary Calderón–Zygmund
estimates (`calderonZygmund_uniform_holder_w2p_estimate_lp` and
`calderonZygmund_uniform_holder_w2p_stability_lp`) to prove uniform `L^s(Ω)` bounds and `L^s(Ω)`
Cauchy convergence of `iteratedFDeriv ℝ 2 (shiftDir2 S₁.X S₂.X (u_seq k).toAmbientFun)` along `σ`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  det_mongeAmpereHessian exists_shift_deriv_bound jacobiShiftRHS jacobiShiftRHS_measurable
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_isSymm
  shiftDir2 shiftDir2Ext shiftDir2Ext_contDiffOn shiftDir2Ext_continuousOn
  shiftDir2Ext_deriv_bound shiftDir2Ext_eqOn_frontier shiftDir2Ext_eqOn_open)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace TauCeti.PDE

section ShiftSobolev

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private lemma exists_domainCkHolder4_from_c5_sb {m : ℕ}
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {Mφ : ℝ} (_hMφ : 0 ≤ Mφ) :
    ∃ Mφ₄ : ℝ, 0 < Mφ₄ ∧
      ∀ {φ : Euc m → ℝ},
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        ∃ φ₄ : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), φ₄ ⟨x, hx⟩ = φ x) ∧
          ‖φ₄‖ ≤ Mφ₄ := by
  let B : ℝ≥0 := Mφ.toNNReal
  let K : ℝ≥0 := B * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - θ)
  let Mφ₄ : ℝ := 5 * (B : ℝ) + (K : ℝ) + 1
  refine ⟨Mφ₄, by positivity, fun {φ} hφ_cont hφ_cd hφ_bdd ↦ ?_⟩
  have hloc : LocalCkHolder 4 θ B K φ Ω :=
    localCkHolder_of_contDiffOn_succ_bound hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 hφ_cd
      fun r hr x hx ↦ (hφ_bdd r hr x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨φ₄, hφ4_eq, hφ4_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hθ hloc
  have hcl : EqOn φ₄.toAmbientFun φ (closure Ω) := by
    intro x hx
    have hF : Continuous (fun z : closure Ω ↦ φ₄.toAmbientFun z.1) :=
      continuousOn_iff_continuous_domRestrict.1 φ₄.continuousOn_closure
    have hG : Continuous (fun z : closure Ω ↦ φ z.1) :=
      continuousOn_iff_continuous_domRestrict.1 hφ_cont
    have hcl_s : IsClosed {z : closure Ω | φ₄.toAmbientFun z.1 = φ z.1} := isClosed_eq hF hG
    have hsub : {z : closure Ω | z.1 ∈ Ω} ⊆
        {z : closure Ω | φ₄.toAmbientFun z.1 = φ z.1} := fun z hz ↦ by
      change φ₄.toAmbientFun z.1 = φ z.1
      rw [φ₄.toAmbientFun_of_mem (subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
        hφ4_eq z.1 hz]
    have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.1 ∈ Ω} := by
      rw [(dense_open_in_closure Ω).closure_eq]; exact mem_univ _
    exact closure_minimal hsub hcl_s hmem
  refine ⟨φ₄, fun x hx ↦ ?_, ?_⟩
  · have h := hcl hx
    rwa [φ₄.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe] at h
  · have h5 : ((4 + 1 : ℕ) : ℝ) * (B : ℝ) + (K : ℝ) = 5 * (B : ℝ) + (K : ℝ) := by norm_num
    rw [h5] at hφ4_norm
    exact hφ4_norm.trans (by dsimp only [Mφ₄]; linarith)

private lemma inv_hessian_extension_props {m : ℕ}
    {Ω : Set (Euc m)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {u : Euc m → ℝ} {lam_H Lam_H M₃ : ℝ}
    (hlamH : 0 < lam_H) (hLamH : lam_H ≤ Lam_H) (hM₃ : 0 ≤ M₃)
    (hu : ContDiffOn ℝ 3 u Ω) (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hdet_ne : ∀ x ∈ Ω, (mongeAmpereHessian u x).det ≠ 0)
    (hu3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M₃) :
    let K_a : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * lam_H⁻¹ ^ 2 * M₃
    let a := extendMatrixClosureLp Ω (fun x ↦ (mongeAmpereHessian u x)⁻¹)
    (∀ x ∈ Ω, a x = (mongeAmpereHessian u x)⁻¹) ∧
    UniformlyEllipticOn Ω a Lam_H⁻¹ lam_H⁻¹ ∧
    (∀ i j : Fin (m + 1), HolderOnWith K_a.toNNReal 1 (fun x ↦ a x i j) (closure Ω)) ∧
    ContinuousOn a Ω := by
  intro K_a a
  have hsym : ∀ x ∈ Ω, (mongeAmpereHessian u x).IsSymm := fun x hx ↦
    mongeAmpereHessian_isSymm ((hu.of_le (by norm_num)).contDiffAt (hΩo.mem_nhds hx))
  have hinv_ell := uniformlyEllipticOn_inv_of_symm hell hsym
  have hbnd : ∀ x ∈ Ω, ∀ i j : Fin (m + 1), |(mongeAmpereHessian u x)⁻¹ i j| ≤ lam_H⁻¹ :=
    fun x hx i j ↦ inv_hessian_entry_le hΩo hlamH (hu.of_le (by norm_num)) hell hx i j
  have hhol := inv_hessian_holder_lipschitz hΩo hΩc hlamH hM₃ hu hell hdet_ne hu3
  obtain ⟨heq, _, hcl_hol, hcl_cont⟩ :=
    extendMatrixClosure_holder_and_continuousOn_lp hΩo (β := 1) zero_lt_one (by positivity)
      hbnd hhol
  refine ⟨heq, ?_, hcl_hol, hcl_cont.mono subset_closure⟩
  have hlam_inv : 0 < Lam_H⁻¹ := inv_pos.2 (lt_of_lt_of_le hlamH hLamH)
  have hlam_Lam_inv : Lam_H⁻¹ ≤ lam_H⁻¹ := inv_anti₀ hlamH hLamH
  refine uniformlyEllipticOn_iff.mpr ⟨hlam_inv, hlam_Lam_inv, fun {x} hx ↦ ?_⟩
  dsimp only [a]
  rw [heq x hx]
  exact (uniformlyEllipticOn_iff.mp hinv_ell).2.2 hx

private lemma inv_hessian_diff_entry_le {m : ℕ}
    {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    {u₁ u₂ : Euc m → ℝ} {lam_H Lam_H δ : ℝ}
    (hlamH : 0 < lam_H) (hδ : 0 ≤ δ)
    (hu₁ : ContDiffOn ℝ 2 u₁ Ω) (hu₂ : ContDiffOn ℝ 2 u₂ Ω)
    (hell₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hell₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hdet₁ : ∀ x ∈ Ω, (mongeAmpereHessian u₁ x).det ≠ 0)
    (hdet₂ : ∀ x ∈ Ω, (mongeAmpereHessian u₂ x).det ≠ 0)
    (hdu2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ)
    {x : Euc m} (hx : x ∈ Ω) (i j : Fin (m + 1)) :
    |(mongeAmpereHessian u₁ x)⁻¹ i j - (mongeAmpereHessian u₂ x)⁻¹ i j| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * lam_H⁻¹ ^ 2 * δ := by
  have hA₁ := fun r s ↦ inv_hessian_entry_le hΩo hlamH hu₁ hell₁ hx r s
  have hA₂ := fun r s ↦ inv_hessian_entry_le hΩo hlamH hu₂ hell₂ hx r s
  have hd_eq1 : fderiv ℝ (u₁ - u₂) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u₁ y - fderiv ℝ u₂ y := by
    filter_upwards [hΩo.mem_nhds hx] with y hy
    have d1 := ((hu₁.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have d2 := ((hu₂.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    exact (d1.sub d2).fderiv
  have hd_eq2 : fderiv ℝ (fderiv ℝ (u₁ - u₂)) x =
      fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x := by
    rw [hd_eq1.fderiv_eq]
    have hu₁1 := hu₁.fderiv_of_isOpen (m := 1) hΩo (by norm_num)
    have hu₂1 := hu₂.fderiv_of_isOpen (m := 1) hΩo (by norm_num)
    have h1 := ((hu₁1.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := ((hu₂1.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    exact fderiv_sub h1.differentiableAt h2.differentiableAt
  have hdu2_x : ‖fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x‖ ≤ δ := by
    rw [← hd_eq2, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
      show (1 + 1 : ℕ) = 2 from rfl, show u₁ - u₂ = fun i ↦ u₁ i - u₂ i from rfl,
      fun_iteratedFDeriv_sub_apply (hu₁.contDiffAt (hΩo.mem_nhds hx))
        (hu₂.contDiffAt (hΩo.mem_nhds hx))]
    exact hdu2 x hx
  have hres := matrix_inv_sub_inv (hdet₁ x hx) (hdet₂ x hx)
  have hent := congrFun (congrFun hres i) j
  change |((mongeAmpereHessian u₁ x)⁻¹ - (mongeAmpereHessian u₂ x)⁻¹) i j| ≤ _
  rw [hent]
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  have hsum_eq :
      ∑ s : Fin (m + 1), (∑ r : Fin (m + 1),
        (mongeAmpereHessian u₁ x)⁻¹ i r *
          (mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s)) *
        (mongeAmpereHessian u₂ x)⁻¹ s j =
      ∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
        (mongeAmpereHessian u₁ x)⁻¹ i r *
          (mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s) *
          (mongeAmpereHessian u₂ x)⁻¹ s j :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul _ _ _
  rw [hsum_eq]
  have hterm : ∀ r s, |(mongeAmpereHessian u₁ x)⁻¹ i r *
      (mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s) *
      (mongeAmpereHessian u₂ x)⁻¹ s j| ≤ lam_H⁻¹ ^ 2 * δ := fun r s ↦ by
    have hdH : |mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s| ≤ δ := by
      have hr : ‖(EuclideanSpace.single r (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hs : ‖(EuclideanSpace.single s (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have heq : mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s =
          -(fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x)
            (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
        simp [mongeAmpereHessian_apply]
      rw [heq, abs_neg]
      exact ((ContinuousLinearMap.le_opNorm₂
        (fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x)
        (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)).trans_eq
        (by rw [hr, hs, mul_one, mul_one])).trans hdu2_x
    rw [abs_mul, abs_mul]
    calc |(mongeAmpereHessian u₁ x)⁻¹ i r| *
            |mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s| *
            |(mongeAmpereHessian u₂ x)⁻¹ s j|
        ≤ lam_H⁻¹ * δ * lam_H⁻¹ :=
          mul_le_mul (mul_le_mul (hA₁ i r) hdH (abs_nonneg _) (by positivity))
            (hA₂ s j) (abs_nonneg _) (by positivity)
      _ = lam_H⁻¹ ^ 2 * δ := by ring
  exact ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
    ((Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦ hterm r s).trans_eq (by
      simp [Finset.sum_const, Finset.card_univ]; ring))

private lemma memLp_iteratedFDeriv2_of_contDiff_lpNorm_le {m : ℕ}
    {Ω : Set (Euc m)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} (_hs_top : s ≠ ⊤) {h : Euc m → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hh_cd : ContDiff ℝ ∞ h)
    (hh_lp : lpNorm (iteratedFDeriv ℝ 2 h) s (volume.restrict Ω) ≤ R) :
    ∃ G : Lp (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Euc m) ℝ) s (volume.restrict Ω),
      (G : Euc m → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Euc m) ℝ) =ᵐ[volume.restrict Ω]
        iteratedFDeriv ℝ 2 h ∧
      ‖G‖ ≤ R := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 2 h x‖) (closure Ω) :=
    (hh_cd.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hcont
  have hmem : MemLp (iteratedFDeriv ℝ 2 h) s (volume.restrict Ω) :=
    MemLp.of_bound
      ((hh_cd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable) M
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          hM x (subset_closure hx))
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  have hne : eLpNorm (iteratedFDeriv ℝ 2 h) s (volume.restrict Ω) ≠ ⊤ := hmem.eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.toReal_le_of_le_ofReal hR (ENNReal.ofReal_le_ofReal hh_lp)

private lemma shift_rhs_lp_bound {m : ℕ}
    {Ω : Set (Euc m)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {u g : Euc m → ℝ} (S₁ S₂ : DomainShiftFamily m Ω)
    {lam_H Lam_H c_g K_g1 K_g2Lp M₃ B_X₁ B_X₂ : ℝ}
    (hlam_H : 0 < lam_H) (hcg : 0 < c_g) (hKg1 : 0 ≤ K_g1) (hKg2 : 0 ≤ K_g2Lp)
    (hM₃ : 0 ≤ M₃) (hBX₁ : 0 ≤ B_X₁) (hBX₂ : 0 ≤ B_X₂)
    (hu : ContDiffOn ℝ 3 u Ω) (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hu_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₃)
    (hg_cd : ContDiff ℝ ∞ g)
    (hg_low : ∀ x ∈ Ω, c_g ≤ g x) (hg1_b : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K_g1)
    (hg_lp2 : lpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ K_g2Lp)
    (hb₁ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁)
    (hb₂ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₂.X x‖ ≤ B_X₂) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let C_A' : ℝ := n ^ 2 * lam_H⁻¹ ^ 2 * M₃ * B_X₂
    let C_const : ℝ :=
      c_g⁻¹ * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ ^ 2 * K_g1 ^ 2 * B_X₁ * B_X₂ +
      2 * n * B_X₁ * B_X₂ +
      n ^ 2 * C_A' * M₃ * B_X₁ +
      n ^ 2 * lam_H⁻¹ * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
      n ^ 2 * C_A' * (4 * M₃ * B_X₁) +
      n ^ 2 * lam_H⁻¹ * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂)
    ∃ fW : Lp ℝ s (volume.restrict Ω),
      (fW : Euc m → ℝ) =ᵐ[volume.restrict Ω] jacobiShiftRHS u g S₁.X S₂.X ∧
      ‖fW‖ ≤ c_g⁻¹ * B_X₁ * B_X₂ * K_g2Lp +
        C_const * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  intro n C_A' C_const
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨G2, hG2_ae, hG2_norm⟩ :=
    memLp_iteratedFDeriv2_of_contDiff_lpNorm_le hΩo hΩb hs_top hKg2 hg_cd hg_lp2
  have hasm : AEStronglyMeasurable (jacobiShiftRHS u g S₁.X S₂.X) (volume.restrict Ω) :=
    jacobiShiftRHS_measurable hΩo hu (hg_cd.contDiffOn.of_le (by simp))
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
      (S₂.contDiff_X.of_le (by norm_num)).contDiffOn
      (fun x hx ↦ lt_of_lt_of_le hcg (hg_low x hx)) hdet
  have hCconst_nn : 0 ≤ C_const := by positivity
  have hc1_nn : 0 ≤ c_g⁻¹ * B_X₁ * B_X₂ := by positivity
  have hpt : ∀ᵐ x ∂volume.restrict Ω,
      ‖jacobiShiftRHS u g S₁.X S₂.X x‖ ≤
        c_g⁻¹ * B_X₁ * B_X₂ * ‖G2 x‖ + C_const := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet, hG2_ae] with x hx hgx
    rw [hgx, Real.norm_eq_abs]
    exact jacobiShiftRHS_pointwise_le hΩo S₁ S₂ hlam_H hcg hKg1 hM₃ hBX₁ hBX₂ hu hell
      hu_b hg_low hg1_b hb₁ hb₂ hx
  have hf_mem : MemLp (jacobiShiftRHS u g S₁.X S₂.X) s (volume.restrict Ω) :=
    (((Lp.memLp G2).norm.const_mul (c_g⁻¹ * B_X₁ * B_X₂)).add
      (memLp_const C_const)).of_le hasm
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hf_mem.toLp _, hf_mem.coeFn_toLp, ?_⟩
  have heq : (hf_mem.toLp (jacobiShiftRHS u g S₁.X S₂.X) : Euc m → ℝ) =ᵐ[volume.restrict Ω]
      jacobiShiftRHS u g S₁.X S₂.X := hf_mem.coeFn_toLp
  have h_el : eLpNorm (hf_mem.toLp (jacobiShiftRHS u g S₁.X S₂.X)) s (volume.restrict Ω) ≤
      eLpNorm (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖G2 x‖) s (volume.restrict Ω) +
      eLpNorm (fun _ : Euc m ↦ C_const) s (volume.restrict Ω) := by
    have h1 : eLpNorm (hf_mem.toLp (jacobiShiftRHS u g S₁.X S₂.X)) s (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖G2 x‖ + C_const) s (volume.restrict Ω) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [heq, hpt] with x hx hpx
      rw [hx]
      exact hpx.trans_eq (Real.norm_of_nonneg (by positivity)).symm
    exact h1.trans (eLpNorm_add_le (p := s) (f := fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖G2 x‖)
      (g := fun _ : Euc m ↦ C_const) Fact.out)
  have ht1 : eLpNorm (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖G2 x‖) s (volume.restrict Ω) ≤
      ENNReal.ofReal (c_g⁻¹ * B_X₁ * B_X₂ * K_g2Lp) := by
    have heq1 : (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖G2 x‖) =
        (c_g⁻¹ * B_X₁ * B_X₂) • (fun x ↦ ‖G2 x‖) := rfl
    rw [heq1, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc1_nn, eLpNorm_norm]
    · have hg2_e : eLpNorm G2 s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2Lp := by
        rw [← ENNReal.ofReal_toReal (Lp.memLp G2).eLpNorm_ne_top, ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal hG2_norm
      exact (mul_le_mul_of_nonneg_left hg2_e (by positivity)).trans_eq
        (ENNReal.ofReal_mul hc1_nn).symm
    · exact Lp.aestronglyMeasurable G2
  have ht2 : eLpNorm (fun _ : Euc m ↦ C_const) s (volume.restrict Ω) ≤
      ENNReal.ofReal (C_const * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal) := by
    obtain ⟨v_c, hv_ae, hv_n⟩ := lp_const_bound_of_ae_lp hs_top hΩb (fun _ : Euc m ↦ C_const)
      hCconst_nn aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg hCconst_nn).le)
    rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n
    rw [← ENNReal.ofReal_toReal (memLp_const C_const).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hv_n
  have hsum : eLpNorm (hf_mem.toLp (jacobiShiftRHS u g S₁.X S₂.X)) s (volume.restrict Ω) ≤
      ENNReal.ofReal (c_g⁻¹ * B_X₁ * B_X₂ * K_g2Lp +
        C_const * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal) := by
    refine h_el.trans ((add_le_add ht1 ht2).trans_eq ?_)
    exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum

private lemma shift_rhs_sub_lp_bound {m : ℕ}
    {Ω : Set (Euc m)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {u₁ u₂ g₁ g₂ : Euc m → ℝ} (S₁ S₂ : DomainShiftFamily m Ω)
    {lam_H Lam_H c_g K_g1 K_g2Lp M₃ B_X₁ B_X₂ δ eps_g2 : ℝ}
    (hlam_H : 0 < lam_H) (hcg : 0 < c_g) (hKg1 : 0 ≤ K_g1) (hKg2 : 0 ≤ K_g2Lp)
    (hM₃ : 0 ≤ M₃) (hBX₁ : 0 ≤ B_X₁) (hBX₂ : 0 ≤ B_X₂) (hδ : 0 ≤ δ) (heps : 0 ≤ eps_g2)
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    (hell₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hell₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hdet₁ : ∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x)
    (hdet₂ : ∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x)
    (hu₁_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ M₃)
    (hu₂_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₂ x‖ ≤ M₃)
    (hg₁_cd : ContDiff ℝ ∞ g₁) (hg₂_cd : ContDiff ℝ ∞ g₂)
    (hg₁_low : ∀ x ∈ Ω, c_g ≤ g₁ x) (hg₂_low : ∀ x ∈ Ω, c_g ≤ g₂ x)
    (hg₁_1b : ∀ x ∈ Ω, ‖fderiv ℝ g₁ x‖ ≤ K_g1) (hg₂_1b : ∀ x ∈ Ω, ‖fderiv ℝ g₂ x‖ ≤ K_g1)
    (hg₂_lp2 : lpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ K_g2Lp)
    (hg_diff_lp2 : lpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤ eps_g2)
    (hb₁ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁)
    (hb₂ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₂.X x‖ ≤ B_X₂)
    (hdu : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖ ≤ δ)
    (hdg : ∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δ)
    (hdDg : ∀ x ∈ Ω, ‖fderiv ℝ g₁ x - fderiv ℝ g₂ x‖ ≤ δ)
    (fW₁ fW₂ : Lp ℝ s (volume.restrict Ω))
    (hfW₁ : (fW₁ : Euc m → ℝ) =ᵐ[volume.restrict Ω] jacobiShiftRHS u₁ g₁ S₁.X S₂.X)
    (hfW₂ : (fW₂ : Euc m → ℝ) =ᵐ[volume.restrict Ω] jacobiShiftRHS u₂ g₂ S₁.X S₂.X) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let C_A : ℝ := n ^ 2 * lam_H⁻¹ ^ 2
    let C_A' : ℝ := n ^ 2 * lam_H⁻¹ ^ 2 * M₃ * B_X₂
    let C_dA' : ℝ := n ^ 2 * (2 * lam_H⁻¹ * C_A * M₃ * B_X₂ + lam_H⁻¹ ^ 2 * B_X₂)
    let C_dconst : ℝ :=
      (c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ * B_X₁ * B_X₂) +
      (2 * c_g⁻¹ ^ 3 * K_g1 ^ 2 * B_X₁ * B_X₂ + 2 * c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂) +
      n ^ 2 * (C_dA' * M₃ * B_X₁ + C_A' * B_X₁) +
      n ^ 2 * (C_A * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
        lam_H⁻¹ * (B_X₂ * B_X₁ + B_X₂ * B_X₁)) +
      n ^ 2 * (C_dA' * (4 * M₃ * B_X₁) + C_A' * (4 * B_X₁)) +
      n ^ 2 * (C_A * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂) +
        lam_H⁻¹ * (4 * B_X₁ * B_X₂ + 4 * B_X₁ * B_X₂ + 2 * B_X₁ * B_X₂))
    ‖fW₁ - fW₂‖ ≤
      c_g⁻¹ * B_X₁ * B_X₂ * eps_g2 +
      c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * K_g2Lp +
      C_dconst * δ * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  intro n C_A C_A' C_dA' C_dconst
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨Gd, hGd_ae, hGd_norm⟩ := memLp_iteratedFDeriv2_of_contDiff_lpNorm_le hΩo hΩb hs_top
    heps (hg₁_cd.sub hg₂_cd) hg_diff_lp2
  obtain ⟨G₂, hG2_ae, hG2_norm⟩ := memLp_iteratedFDeriv2_of_contDiff_lpNorm_le hΩo hΩb hs_top
    hKg2 hg₂_cd hg₂_lp2
  have hdet₁' : ∀ x ∈ Ω, (mongeAmpereHessian u₁ x).det ≠ 0 := fun x hx ↦ by
    rw [det_mongeAmpereHessian, hdet₁ x hx]; exact (lt_of_lt_of_le hcg (hg₁_low x hx)).ne'
  have hdet₂' : ∀ x ∈ Ω, (mongeAmpereHessian u₂ x).det ≠ 0 := fun x hx ↦ by
    rw [det_mongeAmpereHessian, hdet₂ x hx]; exact (lt_of_lt_of_le hcg (hg₂_low x hx)).ne'
  have hc1_nn : 0 ≤ c_g⁻¹ * B_X₁ * B_X₂ := by positivity
  have hc2_nn : 0 ≤ c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ := by positivity
  have hc3_nn : 0 ≤ C_dconst * δ := by positivity
  have hpt : ∀ᵐ x ∂volume.restrict Ω,
      ‖(fW₁ - fW₂) x‖ ≤
        c_g⁻¹ * B_X₁ * B_X₂ * ‖Gd x‖ + c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖G₂ x‖ + C_dconst * δ := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet, Lp.coeFn_sub fW₁ fW₂, hfW₁, hfW₂,
      hGd_ae, hG2_ae] with x hx hsub hf1 hf2 hgd hg2
    rw [hsub, Pi.sub_apply, hf1, hf2, hgd, hg2, Real.norm_eq_abs]
    exact jacobiShiftRHS_sub_pointwise_le hΩo S₁ S₂ hlam_H hcg hKg1 hM₃ hBX₁ hBX₂ hδ hu₁ hu₂
      hell₁ hell₂ hdet₁' hdet₂' hu₁_b hu₂_b hg₁_low hg₂_low hg₁_1b hg₂_1b
      (hg₂_cd.contDiffOn.of_le (by simp)) (hg₁_cd.contDiffOn.of_le (by simp))
      hb₁ hb₂ hdu hdg hdDg hx
  have h_el : eLpNorm (fW₁ - fW₂) s (volume.restrict Ω) ≤
      eLpNorm (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖Gd x‖) s (volume.restrict Ω) +
      eLpNorm (fun x ↦ c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖G₂ x‖) s (volume.restrict Ω) +
      eLpNorm (fun _ : Euc m ↦ C_dconst * δ) s (volume.restrict Ω) := by
    have h1 : eLpNorm (fW₁ - fW₂) s (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖Gd x‖ +
          c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖G₂ x‖ + C_dconst * δ) s (volume.restrict Ω) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      refine hpt.mono fun x hx ↦ hx.trans_eq ?_
      exact (Real.norm_of_nonneg (by positivity)).symm
    refine h1.trans ((eLpNorm_add_le (p := s)
      (f := fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖Gd x‖ + c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖G₂ x‖)
      (g := fun _ : Euc m ↦ C_dconst * δ) Fact.out).trans ?_)
    exact add_le_add (eLpNorm_add_le (p := s)
      (f := fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖Gd x‖)
      (g := fun x ↦ c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖G₂ x‖) Fact.out) le_rfl
  have ht1 : eLpNorm (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖Gd x‖) s (volume.restrict Ω) ≤
      ENNReal.ofReal (c_g⁻¹ * B_X₁ * B_X₂ * eps_g2) := by
    have h_eq : (fun x ↦ c_g⁻¹ * B_X₁ * B_X₂ * ‖Gd x‖) =
        (c_g⁻¹ * B_X₁ * B_X₂) • (fun x ↦ ‖Gd x‖) := rfl
    rw [h_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc1_nn, eLpNorm_norm]
    · have hge : eLpNorm Gd s (volume.restrict Ω) ≤ ENNReal.ofReal eps_g2 := by
        rw [← ENNReal.ofReal_toReal (Lp.memLp Gd).eLpNorm_ne_top, ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal hGd_norm
      exact (mul_le_mul_of_nonneg_left hge (by positivity)).trans_eq
        (ENNReal.ofReal_mul hc1_nn).symm
    · exact Lp.aestronglyMeasurable Gd
  have ht2 : eLpNorm (fun x ↦ c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖G₂ x‖) s (volume.restrict Ω) ≤
      ENNReal.ofReal (c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * K_g2Lp) := by
    have h_eq : (fun x ↦ c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖G₂ x‖) =
        (c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ) • (fun x ↦ ‖G₂ x‖) := rfl
    rw [h_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc2_nn, eLpNorm_norm]
    · have hge : eLpNorm G₂ s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2Lp := by
        rw [← ENNReal.ofReal_toReal (Lp.memLp G₂).eLpNorm_ne_top, ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal hG2_norm
      calc ENNReal.ofReal (c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ) * eLpNorm G₂ s (volume.restrict Ω)
          ≤ ENNReal.ofReal (c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ) * ENNReal.ofReal K_g2Lp := by gcongr
        _ = ENNReal.ofReal (c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * K_g2Lp) :=
            (ENNReal.ofReal_mul hc2_nn).symm
    · exact Lp.aestronglyMeasurable G₂
  have ht3 : eLpNorm (fun _ : Euc m ↦ C_dconst * δ) s (volume.restrict Ω) ≤
      ENNReal.ofReal (C_dconst * δ * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal) := by
    obtain ⟨v_c, hv_ae, hv_n⟩ := lp_const_bound_of_ae_lp hs_top hΩb (fun _ : Euc m ↦ C_dconst * δ)
      hc3_nn aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg hc3_nn).le)
    rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n
    rw [← ENNReal.ofReal_toReal (memLp_const (C_dconst * δ)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hv_n
  have hsum : eLpNorm (fW₁ - fW₂) s (volume.restrict Ω) ≤
      ENNReal.ofReal (c_g⁻¹ * B_X₁ * B_X₂ * eps_g2 +
        c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * K_g2Lp +
        C_dconst * δ * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal) := by
    refine h_el.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum

private lemma shift_w2s_cauchy_arith {C_stab K_g K_δ eps_g2 δ ε : ℝ}
    (hC : 0 < C_stab) (hKg : 0 ≤ K_g) (hKδ : 0 ≤ K_δ) (hε : 0 < ε)
    (heps : eps_g2 = ε / (2 * C_stab * (K_g + 1)))
    (hδ : δ = ε / (2 * C_stab * (K_δ + 1))) :
    C_stab * (K_g * eps_g2 + K_δ * δ) ≤ ε := by
  have h1 : C_stab * (K_g * eps_g2) ≤ ε / 2 := by
    rw [heps]
    calc C_stab * (K_g * (ε / (2 * C_stab * (K_g + 1))))
        = (ε / 2) * (K_g / (K_g + 1)) := by field_simp [hC.ne']
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
  have h2 : C_stab * (K_δ * δ) ≤ ε / 2 := by
    rw [hδ]
    calc C_stab * (K_δ * (ε / (2 * C_stab * (K_δ + 1))))
        = (ε / 2) * (K_δ / (K_δ + 1)) := by field_simp [hC.ne']
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
  calc C_stab * (K_g * eps_g2 + K_δ * δ)
      = C_stab * (K_g * eps_g2) + C_stab * (K_δ * δ) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- **Uniform `W^{2,s}` bounds and `L^s` Cauchy convergence for double tangential shifts.** -/
theorem exists_tangential_shift_w2s_bounds {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {θ' : ℝ≥0} (hθ' : 0 < θ') (hθ'1 : θ' < 1)
    {lam Lam M₃ lam_H Lam_H K_g1 K_g2Lp Mφ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM₃ : 0 ≤ M₃)
    (hlamH : 0 < lam_H) (hLamH : lam_H ≤ Lam_H)
    (hKg1 : 0 ≤ K_g1) (hKg2 : 0 ≤ K_g2Lp) (hMφ : 0 ≤ Mφ)
    (S₁ S₂ : DomainShiftFamily m Ω) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {u_seq : ℕ → DomainCkHolderSpace 4 θ' ⟨Ω, hΩ.isOpen⟩ ℝ}
        {g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {g_cl : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {Dg_cl : EuclideanSpace ℝ (Fin (m + 1)) →
          (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
        {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {σ : ℕ → ℕ},
        StrictMono σ →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        (∀ k, ContDiff ℝ ∞ (g k)) →
        (∀ k, ∀ x ∈ closure Ω, lam / 2 ≤ g k x ∧ g k x ≤ Lam + lam / 2) →
        (∀ k, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ 1 (g k) x‖ ≤ K_g1) →
        (∀ k, lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤ K_g2Lp) →
        (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ closure Ω,
          |g k x - g_cl x| ≤ ε ∧ ‖fderiv ℝ (g k) x - Dg_cl x‖ ≤ ε) →
        (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
          lpNorm (iteratedFDeriv ℝ 2 (g k - g j)) s (volume.restrict Ω) ≤ ε) →
        (∀ k, (∀ z (hz : z ∈ frontier Ω),
            (u_seq k) ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
          (∀ x ∈ Ω, mongeAmpereDet (u_seq k).toAmbientFun x = g k x) ∧
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (u_seq k).toAmbientFun x‖ ≤ M₃) ∧
          UniformlyEllipticOn Ω (mongeAmpereHessian (u_seq k).toAmbientFun) lam_H Lam_H) →
        (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ 3, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ ≤ ε) →
        (∀ k, lpNorm (iteratedFDeriv ℝ 2 (shiftDir2 S₁.X S₂.X (u_seq k).toAmbientFun))
          s (volume.restrict Ω) ≤ C_sh) ∧
        (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
          lpNorm (iteratedFDeriv ℝ 2 (shiftDir2 S₁.X S₂.X (u_seq (σ k)).toAmbientFun -
            shiftDir2 S₁.X S₂.X (u_seq (σ j)).toAmbientFun)) s (volume.restrict Ω) ≤ ε) := by
  have hp1 : 1 < s := by
    have h1m : (1 : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.succ_pos m
    exact lt_of_le_of_lt h1m hs
  have _ := hlamLam
  have hc11 : IsC11Domain hΩ.dim_pos Ω := hΩ.isC11Domain (by norm_num)
  obtain ⟨B_X₁, hBX₁, hb₁_cl⟩ := exists_shift_deriv_bound hΩ.isBounded 4 S₁.contDiff_X
  obtain ⟨B_X₂, hBX₂, hb₂_cl⟩ := exists_shift_deriv_bound hΩ.isBounded 4 S₂.contDiff_X
  have hb₁ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁ :=
    fun j hj x hx ↦ hb₁_cl j hj x (subset_closure hx)
  have hb₂ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₂.X x‖ ≤ B_X₂ :=
    fun j hj x hx ↦ hb₂_cl j hj x (subset_closure hx)
  have hX₁_3 : ContDiffOn ℝ 3 S₁.X Ω := (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
  have hX₁_1 : ContDiffOn ℝ 1 S₁.X Ω := (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
  have hX₂_2 : ContDiffOn ℝ 2 S₂.X Ω := (S₂.contDiff_X.of_le (by norm_num)).contDiffOn
  have hX₁_c : ContinuousOn S₁.X (closure Ω) := S₁.contDiff_X.continuous.continuousOn
  have hDX₁_c : ContinuousOn (fderiv ℝ S₁.X) (closure Ω) :=
    (S₁.contDiff_X.continuous_fderiv (by norm_num)).continuousOn
  have hX₂_c : ContinuousOn S₂.X (closure Ω) := S₂.contDiff_X.continuous.continuousOn
  have hb₁_3 : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁ :=
    fun j hj x hx ↦ hb₁ j (hj.trans (by norm_num)) x hx
  have hb₂_2 : ∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₂.X x‖ ≤ B_X₂ :=
    fun j hj x hx ↦ hb₂ j (hj.trans (by norm_num)) x hx
  have hlam_inv : 0 < Lam_H⁻¹ := inv_pos.2 (lt_of_lt_of_le hlamH hLamH)
  have hlam_Lam_inv : Lam_H⁻¹ ≤ lam_H⁻¹ := inv_anti₀ hlamH hLamH
  let nR : ℝ := ((m + 1 : ℕ) : ℝ)
  let K_a : ℝ := nR ^ 2 * lam_H⁻¹ ^ 2 * M₃
  have hKa_nn : 0 ≤ K_a := by positivity
  obtain ⟨C_cz, hC_cz_pos, _, hC_cz_inh⟩ :=
    calderonZygmund_uniform_holder_w2p_estimate_lp hΩ.dim_pos hp1 hs_top
      (Omega := ⟨Ω, hΩ.isOpen⟩) hc11 hlam_inv hlam_Lam_inv zero_lt_one hKa_nn
  obtain ⟨C_stab, hC_stab_pos, hC_stab⟩ :=
    calderonZygmund_uniform_holder_w2p_stability_lp hΩ.dim_pos hp1 hs_top
      (Omega := ⟨Ω, hΩ.isOpen⟩) hc11 hlam_inv hlam_Lam_inv zero_lt_one hKa_nn
  obtain ⟨Mφ₄, _, hφ4_ex⟩ :=
    exists_domainCkHolder4_from_c5_sb hΩ hθ' hθ'1.le hMφ
  let vol_pow : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  let c_g : ℝ := lam / 2
  have hcg : 0 < c_g := half_pos hlam
  let C_A : ℝ := nR ^ 2 * lam_H⁻¹ ^ 2
  let C_A' : ℝ := nR ^ 2 * lam_H⁻¹ ^ 2 * M₃ * B_X₂
  let C_dA' : ℝ := nR ^ 2 * (2 * lam_H⁻¹ * C_A * M₃ * B_X₂ + lam_H⁻¹ ^ 2 * B_X₂)
  let C_const : ℝ :=
    c_g⁻¹ * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ ^ 2 * K_g1 ^ 2 * B_X₁ * B_X₂ +
    2 * nR * B_X₁ * B_X₂ +
    nR ^ 2 * C_A' * M₃ * B_X₁ +
    nR ^ 2 * lam_H⁻¹ * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
    nR ^ 2 * C_A' * (4 * M₃ * B_X₁) +
    nR ^ 2 * lam_H⁻¹ * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂)
  let C_dconst : ℝ :=
    (c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ * B_X₁ * B_X₂) +
    (2 * c_g⁻¹ ^ 3 * K_g1 ^ 2 * B_X₁ * B_X₂ + 2 * c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂) +
    nR ^ 2 * (C_dA' * M₃ * B_X₁ + C_A' * B_X₁) +
    nR ^ 2 * (C_A * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
      lam_H⁻¹ * (B_X₂ * B_X₁ + B_X₂ * B_X₁)) +
    nR ^ 2 * (C_dA' * (4 * M₃ * B_X₁) + C_A' * (4 * B_X₁)) +
    nR ^ 2 * (C_A * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂) +
      lam_H⁻¹ * (4 * B_X₁ * B_X₂ + 4 * B_X₁ * B_X₂ + 2 * B_X₁ * B_X₂))
  let C_rhs : ℝ := c_g⁻¹ * B_X₁ * B_X₂ * K_g2Lp + C_const * vol_pow
  let C_φ : ℝ := 3 * ((32 * B_X₁ * B_X₂) * Mφ₄) * vol_pow
  let C_sh : ℝ := max (C_cz * (C_rhs + C_φ)) 1
  have hCsh_pos : 0 < C_sh := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_sh, hCsh_pos, ?_⟩
  intro φ u_seq g g_cl Dg_cl u σ hσ hφ_cont hφ_cd hφ_bdd hg_cd hg_bnd hg_d1 hg_lp2 hg_unif
    hg_cauchy hu_props hu_conv
  obtain ⟨φ₄, hφ4_cl, hφ4_norm⟩ := hφ4_ex hφ_cont hφ_cd hφ_bdd
  let wφ_fn : Euc m → ℝ := shiftDir2Ext hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le S₁.X S₂.X φ₄
  have hwφ_b : ∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j wφ_fn x‖ ≤ 32 * B_X₁ * B_X₂ * Mφ₄ :=
    fun j hj x hx ↦ (shiftDir2Ext_deriv_bound hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_3 hX₂_2
      hBX₁ hBX₂ hb₁_3 hb₂_2 φ₄ j hj x hx).trans
      (mul_le_mul_of_nonneg_left hφ4_norm (by positivity))
  obtain ⟨wφW, hwφW_ae, hwφW_norm⟩ :=
    exists_wkp2_of_contDiffOn_lp hΩ.isOpen hΩ.isBounded hs_top (by positivity)
      (shiftDir2Ext_contDiffOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_3 hX₂_2 φ₄) hwφ_b
  have hw_ex : ∀ k : ℕ, ∃ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      (Wkp.value 2 wW : Euc m → ℝ) =ᵐ[volume.restrict Ω]
        shiftDir2 S₁.X S₂.X (u_seq k).toAmbientFun ∧
      (Wkp.value 2 wW : Euc m → ℝ) =ᵐ[volume.restrict Ω]
        shiftDir2Ext hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le S₁.X S₂.X (u_seq k) ∧
      ‖wW‖ ≤ C_sh ∧
      ∃ (a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (fW : Lp ℝ s (volume.restrict Ω)),
        UniformlyEllipticOn Ω a Lam_H⁻¹ lam_H⁻¹ ∧
        (∀ i j : Fin (m + 1), HolderOnWith K_a.toNNReal 1 (fun x ↦ a x i j) (closure Ω)) ∧
        (∀ x ∈ Ω, a x = (mongeAmpereHessian (u_seq k).toAmbientFun x)⁻¹) ∧
        (fW : Euc m → ℝ) =ᵐ[volume.restrict Ω]
          jacobiShiftRHS (u_seq k).toAmbientFun (g k) S₁.X S₂.X ∧
        strongNonDivergenceOp a 0 0 wW =ᵐ[volume.restrict Ω] fW := fun k ↦ by
    obtain ⟨hu_fr, hu_det, hu_b3, hu_ell⟩ := hu_props k
    let uk := u_seq k
    let wk_ext := shiftDir2Ext hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le S₁.X S₂.X uk
    have hwk_cd : ContDiffOn ℝ 2 wk_ext Ω :=
      shiftDir2Ext_contDiffOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_3 hX₂_2 uk
    have hwk_cont : ContinuousOn wk_ext (closure Ω) :=
      shiftDir2Ext_continuousOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_c hDX₁_c hX₂_c uk
    have hwk_b : ∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j wk_ext x‖ ≤ 32 * B_X₁ * B_X₂ * ‖uk‖ :=
      shiftDir2Ext_deriv_bound hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_3 hX₂_2 hBX₁ hBX₂
        hb₁_3 hb₂_2 uk
    obtain ⟨wW, hwW_ae, _⟩ := exists_wkp2_of_contDiffOn_lp hΩ.isOpen hΩ.isBounded hs_top
      (by positivity) hwk_cd hwk_b
    have hdet_ne : ∀ x ∈ Ω, (mongeAmpereHessian uk.toAmbientFun x).det ≠ 0 := fun x hx ↦ by
      rw [det_mongeAmpereHessian, hu_det x hx]
      exact (lt_of_lt_of_le hcg (hg_bnd k x (subset_closure hx)).1).ne'
    obtain ⟨ha_eq, ha_ell, ha_hol, _⟩ := inv_hessian_extension_props hΩ.isOpen hΩ.convex
      hlamH hLamH hM₃ (uk.contDiffOn.of_le (by norm_num)) hu_ell hdet_ne (hu_b3 3 le_rfl)
    let a := extendMatrixClosureLp Ω (fun x ↦ (mongeAmpereHessian uk.toAmbientFun x)⁻¹)
    obtain ⟨fW, hfW_ae, hfW_norm⟩ := shift_rhs_lp_bound hΩ.isOpen hΩ.isBounded hs_top S₁ S₂
      hlamH hcg hKg1 hKg2 hM₃ hBX₁ hBX₂ (uk.contDiffOn.of_le (by norm_num)) hu_ell hu_det
      hu_b3 (hg_cd k) (fun x hx ↦ (hg_bnd k x (subset_closure hx)).1)
      (fun x hx ↦ by simpa [norm_iteratedFDeriv_one] using hg_d1 k x (subset_closure hx))
      (hg_lp2 k) hb₁ hb₂
    have hwW_ae_sh : (Wkp.value 2 wW : Euc m → ℝ) =ᵐ[volume.restrict Ω]
        shiftDir2 S₁.X S₂.X uk.toAmbientFun := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hwW_ae] with x hx h1
      rw [h1]
      exact shiftDir2Ext_eqOn_open hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_1 S₂.X uk hx
    have hpde : strongNonDivergenceOp a 0 0 wW =ᵐ[volume.restrict Ω] fW := by
      have hL := strongNonDivergenceOp_shiftDir2_ae hΩ.isOpen (a := a) S₁ S₂ ha_eq
        uk.contDiffOn ((hg_cd k).of_le (by simp)).contDiffOn
        (fun x hx ↦ lt_of_lt_of_le hcg (hg_bnd k x (subset_closure hx)).1) hu_det
        hwk_cd (shiftDir2Ext_eqOn_open hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_1 S₂.X uk)
        wW hwW_ae
      filter_upwards [hL, hfW_ae] with x h1 h2
      rw [h1, h2]
    have hfr_eq : EqOn wk_ext wφ_fn (frontier Ω) :=
      shiftDir2Ext_eqOn_frontier hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hθ'1.le S₁ S₂ uk φ₄
        fun z hz ↦ (hu_fr z hz).trans (hφ4_cl z (frontier_subset_closure hz)).symm
    have htr : HasZeroDirichletTrace (wW - wφW) :=
      hasZeroDirichletTrace_sub_of_eqOn_frontier_lp hΩ.isOpen hΩ.isBounded hs_top hwk_cont
        (shiftDir2Ext_continuousOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_c hDX₁_c hX₂_c φ₄)
        hfr_eq hwW_ae hwφW_ae
    have hnorm : ‖wW‖ ≤ C_sh :=
      (hC_cz_inh a ha_ell ha_hol wW wφW fW htr hpde).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hfW_norm hwφW_norm) hC_cz_pos.le).trans
          (le_max_left _ _))
    exact ⟨wW, hwW_ae_sh, hwW_ae, hnorm, a, fW, ha_ell, ha_hol, ha_eq, hfW_ae, hpde⟩
  choose wW hwW_sh hwW_ext hwW_norm a_seq fW ha_ell ha_hol ha_eq hfW_ae hpde using hw_ex
  refine ⟨fun k ↦ ?_, fun ε hε ↦ ?_⟩
  · have hcd_sh : ContDiffOn ℝ 2 (shiftDir2 S₁.X S₂.X (u_seq k).toAmbientFun) Ω :=
      (shiftDir2Ext_contDiffOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_3 hX₂_2
        (u_seq k)).congr fun x hx ↦
        (shiftDir2Ext_eqOn_open hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_1 S₂.X
          (u_seq k) hx).symm
    exact (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (wW k) hcd_sh (hwW_sh k) 2 le_rfl).trans
      (hwW_norm k)
  · generalize hCA_def : C_A = C_A_p
    generalize hCd_def : C_dconst = C_dc_p
    generalize hCsh_def : C_sh = C_sh_p
    generalize hnR_def : nR = nR_p
    generalize hvp_def : vol_pow = vp_p
    have hCsh_p_pos : 0 < C_sh_p := hCsh_def ▸ hCsh_pos
    have hCA_p_nn : 0 ≤ C_A_p := hCA_def ▸ by positivity
    have hCdc_p_nn : 0 ≤ C_dc_p := hCd_def ▸ by positivity
    have hnR_p_nn : 0 ≤ nR_p := hnR_def ▸ by positivity
    have hvp_p_nn : 0 ≤ vp_p := hvp_def ▸ ENNReal.toReal_nonneg
    let K_g : ℝ := c_g⁻¹ * B_X₁ * B_X₂
    let K_δ : ℝ := c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * K_g2Lp + C_dc_p * vp_p + nR_p ^ 2 * (C_A_p * C_sh_p)
    let eps_g2 : ℝ := ε / (2 * C_stab * (K_g + 1))
    let δ : ℝ := ε / (2 * C_stab * (K_δ + 1))
    have heps_pos : 0 < eps_g2 := by positivity
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N₁, hN₁⟩ := hg_cauchy eps_g2 heps_pos
    obtain ⟨N₂, hN₂⟩ := hu_conv (δ / 2) (half_pos hδ_pos)
    obtain ⟨N₃, hN₃⟩ := hg_unif (δ / 2) (half_pos hδ_pos)
    refine ⟨max N₁ (max N₂ N₃), fun k hk j hj ↦ ?_⟩
    have hk1 : σ k ≥ N₁ := (le_trans (le_max_left _ _) hk).trans (hσ.id_le k)
    have hj1 : σ j ≥ N₁ := (le_trans (le_max_left _ _) hj).trans (hσ.id_le j)
    have hk2 : k ≥ N₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hj2 : j ≥ N₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
    have hk3 : σ k ≥ N₃ := ((le_max_right _ _).trans ((le_max_right _ _).trans hk)).trans
      (hσ.id_le k)
    have hj3 : σ j ≥ N₃ := ((le_max_right _ _).trans ((le_max_right _ _).trans hj)).trans
      (hσ.id_le j)
    have hdu : ∀ r ≤ 3, ∀ x ∈ Ω,
        ‖iteratedFDeriv ℝ r (u_seq (σ k)).toAmbientFun x -
          iteratedFDeriv ℝ r (u_seq (σ j)).toAmbientFun x‖ ≤ δ := fun r hr x hx ↦ by
      calc ‖iteratedFDeriv ℝ r (u_seq (σ k)).toAmbientFun x -
              iteratedFDeriv ℝ r (u_seq (σ j)).toAmbientFun x‖
          ≤ ‖iteratedFDeriv ℝ r (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ r u x‖ +
              ‖iteratedFDeriv ℝ r u x - iteratedFDeriv ℝ r (u_seq (σ j)).toAmbientFun x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ / 2 + δ / 2 := by
            rw [norm_sub_rev (iteratedFDeriv ℝ r u x)]
            exact add_le_add (hN₂ k hk2 r hr x hx) (hN₂ j hj2 r hr x hx)
        _ = δ := add_halves δ
    have hdg : ∀ x ∈ Ω, |g (σ k) x - g (σ j) x| ≤ δ := fun x hx ↦ by
      have h1 := (hN₃ (σ k) hk3 x (subset_closure hx)).1
      have h2 := (hN₃ (σ j) hj3 x (subset_closure hx)).1
      have htri : |g (σ k) x - g (σ j) x| ≤ |g (σ k) x - g_cl x| + |g (σ j) x - g_cl x| := by
        simpa only [Real.dist_eq] using dist_triangle_right (g (σ k) x) (g (σ j) x) (g_cl x)
      exact htri.trans ((add_le_add h1 h2).trans_eq (add_halves δ))
    have hdDg : ∀ x ∈ Ω, ‖fderiv ℝ (g (σ k)) x - fderiv ℝ (g (σ j)) x‖ ≤ δ := fun x hx ↦ by
      have h1 := (hN₃ (σ k) hk3 x (subset_closure hx)).2
      have h2 := (hN₃ (σ j) hj3 x (subset_closure hx)).2
      have htri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (g (σ k)) x) (Dg_cl x)
        (fderiv ℝ (g (σ j)) x)
      rw [norm_sub_rev (Dg_cl x)] at htri
      exact htri.trans ((add_le_add h1 h2).trans_eq (add_halves δ))
    have hdet_ne : ∀ r, ∀ x ∈ Ω,
        (mongeAmpereHessian (u_seq r).toAmbientFun x).det ≠ 0 := fun r x hx ↦ by
      rw [det_mongeAmpereHessian, (hu_props r).2.1 x hx]
      exact (lt_of_lt_of_le hcg (hg_bnd r x (subset_closure hx)).1).ne'
    have hda : ∀ x ∈ Ω, ∀ r c : Fin (m + 1),
        |a_seq (σ k) x r c - a_seq (σ j) x r c| ≤ C_A_p * δ := fun x hx r c ↦ by
      rw [ha_eq (σ k) x hx, ha_eq (σ j) x hx, ← hCA_def]
      exact inv_hessian_diff_entry_le hΩ.isOpen hlamH hδ_pos.le
        ((u_seq (σ k)).contDiffOn.of_le (by norm_num))
        ((u_seq (σ j)).contDiffOn.of_le (by norm_num))
        (hu_props (σ k)).2.2.2 (hu_props (σ j)).2.2.2
        (hdet_ne (σ k)) (hdet_ne (σ j)) (hdu 2 (by norm_num)) hx r c
    have hdf : ‖fW (σ k) - fW (σ j)‖ ≤
        K_g * eps_g2 + (c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * K_g2Lp + C_dc_p * vp_p) * δ := by
      have hraw := shift_rhs_sub_lp_bound hΩ.isOpen hΩ.isBounded hs_top S₁ S₂
        hlamH hcg hKg1 hKg2 hM₃ hBX₁ hBX₂ hδ_pos.le heps_pos.le
        ((u_seq (σ k)).contDiffOn.of_le (by norm_num))
        ((u_seq (σ j)).contDiffOn.of_le (by norm_num))
        (hu_props (σ k)).2.2.2 (hu_props (σ j)).2.2.2
        (hu_props (σ k)).2.1 (hu_props (σ j)).2.1
        (hu_props (σ k)).2.2.1 (hu_props (σ j)).2.2.1
        (hg_cd (σ k)) (hg_cd (σ j))
        (fun x hx ↦ (hg_bnd (σ k) x (subset_closure hx)).1)
        (fun x hx ↦ (hg_bnd (σ j) x (subset_closure hx)).1)
        (fun x hx ↦ by simpa [norm_iteratedFDeriv_one] using hg_d1 (σ k) x (subset_closure hx))
        (fun x hx ↦ by simpa [norm_iteratedFDeriv_one] using hg_d1 (σ j) x (subset_closure hx))
        (hg_lp2 (σ j)) (hN₁ (σ k) hk1 (σ j) hj1) hb₁ hb₂ hdu hdg hdDg
        (fW (σ k)) (fW (σ j)) (hfW_ae (σ k)) (hfW_ae (σ j))
      rw [← hCd_def, ← hvp_def]
      refine hraw.trans_eq (by dsimp only [K_g, C_A, C_A', C_dA', C_dconst, nR, vol_pow]; ring)
    have ha_cont_j : ContinuousOn (a_seq (σ j)) Ω :=
      continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦
        ((ha_hol (σ j) r c).continuousOn zero_lt_one).mono subset_closure
    have hfr_kj : EqOn
        (shiftDir2Ext hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le S₁.X S₂.X (u_seq (σ k)))
        (shiftDir2Ext hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le S₁.X S₂.X (u_seq (σ j)))
        (frontier Ω) := by
      have hk_fr := shiftDir2Ext_eqOn_frontier hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hθ'1.le
        S₁ S₂ (u_seq (σ k)) φ₄
        fun z hz ↦ ((hu_props (σ k)).1 z hz).trans (hφ4_cl z (frontier_subset_closure hz)).symm
      have hj_fr := shiftDir2Ext_eqOn_frontier hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hθ'1.le
        S₁ S₂ (u_seq (σ j)) φ₄
        fun z hz ↦ ((hu_props (σ j)).1 z hz).trans (hφ4_cl z (frontier_subset_closure hz)).symm
      exact fun z hz ↦ (hk_fr hz).trans (hj_fr hz).symm
    have htr_kj : HasZeroDirichletTrace (wW (σ k) - wW (σ j)) :=
      hasZeroDirichletTrace_sub_of_eqOn_frontier_lp hΩ.isOpen hΩ.isBounded hs_top
        (shiftDir2Ext_continuousOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le
          hX₁_c hDX₁_c hX₂_c (u_seq (σ k)))
        (shiftDir2Ext_continuousOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le
          hX₁_c hDX₁_c hX₂_c (u_seq (σ j)))
        hfr_kj (hwW_ext (σ k)) (hwW_ext (σ j))
    have hstab := hC_stab (a_seq (σ k)) (a_seq (σ j)) (by positivity)
      (ha_ell (σ k)) (ha_hol (σ k)) ha_cont_j hda (wW (σ k)) (wW (σ j))
      (fW (σ k)) (fW (σ j)) htr_kj (hpde (σ k)) (hpde (σ j))
    have hw_sub : ‖wW (σ k) - wW (σ j)‖ ≤ ε := by
      have h1 : ‖wW (σ k) - wW (σ j)‖ ≤
          C_stab * (K_g * eps_g2 + K_δ * δ) := by
        refine hstab.trans (mul_le_mul_of_nonneg_left ?_ hC_stab_pos.le)
        have hm_eq : ((m + 1 : ℕ) : ℝ) = nR_p := by dsimp only [nR] at hnR_def; exact hnR_def
        have hmult : ((m + 1 : ℕ) : ℝ) ^ 2 * (C_A_p * δ) * ‖wW (σ j)‖ ≤
            nR_p ^ 2 * (C_A_p * C_sh_p) * δ := by
          rw [hm_eq]
          calc nR_p ^ 2 * (C_A_p * δ) * ‖wW (σ j)‖
              ≤ nR_p ^ 2 * (C_A_p * δ) * C_sh_p :=
                mul_le_mul_of_nonneg_left (hCsh_def ▸ hwW_norm (σ j)) (by positivity)
            _ = nR_p ^ 2 * (C_A_p * C_sh_p) * δ := by ring
        calc ‖fW (σ k) - fW (σ j)‖ + ((m + 1 : ℕ) : ℝ) ^ 2 * (C_A_p * δ) * ‖wW (σ j)‖
            ≤ (K_g * eps_g2 + (c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * K_g2Lp + C_dc_p * vp_p) * δ) +
                nR_p ^ 2 * (C_A_p * C_sh_p) * δ := add_le_add hdf hmult
          _ = K_g * eps_g2 + K_δ * δ := by dsimp only [K_δ]; ring
      exact h1.trans (shift_w2s_cauchy_arith hC_stab_pos (by positivity) (by positivity) hε rfl rfl)
    have hcd_k : ContDiffOn ℝ 2 (shiftDir2 S₁.X S₂.X (u_seq (σ k)).toAmbientFun) Ω :=
      (shiftDir2Ext_contDiffOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_3 hX₂_2
        (u_seq (σ k))).congr fun x hx ↦
        (shiftDir2Ext_eqOn_open hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_1 S₂.X
          (u_seq (σ k)) hx).symm
    have hcd_j : ContDiffOn ℝ 2 (shiftDir2 S₁.X S₂.X (u_seq (σ j)).toAmbientFun) Ω :=
      (shiftDir2Ext_contDiffOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_3 hX₂_2
        (u_seq (σ j))).congr fun x hx ↦
        (shiftDir2Ext_eqOn_open hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le hX₁_1 S₂.X
          (u_seq (σ j)) hx).symm
    have hval_sub : (Wkp.value 2 (wW (σ k) - wW (σ j)) : Euc m → ℝ) =ᵐ[volume.restrict Ω]
        shiftDir2 S₁.X S₂.X (u_seq (σ k)).toAmbientFun -
          shiftDir2 S₁.X S₂.X (u_seq (σ j)).toAmbientFun := by
      have hv : Wkp.value 2 (wW (σ k) - wW (σ j)) =
          Wkp.value 2 (wW (σ k)) - Wkp.value 2 (wW (σ j)) := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      filter_upwards [hv ▸ Lp.coeFn_sub (Wkp.value 2 (wW (σ k))) (Wkp.value 2 (wW (σ j))),
        hwW_sh (σ k), hwW_sh (σ j)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    exact (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (wW (σ k) - wW (σ j))
      (hcd_k.sub hcd_j) hval_sub 2 le_rfl).trans hw_sub

end ShiftSobolev

end TauCeti.PDE

end
