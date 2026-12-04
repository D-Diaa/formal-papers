/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryMixed
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

/-!
# `L^s` (`s > n`) Interior-to-Boundary `C²` Reduction and Global `C²` Bounds

This module adapts `MongeAmpereC1.mongeAmpere_interior_c2_le_boundary` and
`MongeAmpereC2.exists_mongeAmpere_c2_bound` to right-hand sides `g` whose second derivatives
(via `H₂ ≥ 0` bounding `-∂_{vv}(log g) ≤ H₂ ‖v‖²`) belong to `L^s(Ω)` with `n < s < ∞`:

1. `log_g_hessian_lower_of_bound`: pointwise lower bound
   `-(c_g⁻¹ * ‖D²g(x)‖ + K_g1 ^ 2) * ‖v‖² ≤ ∂_{vv}(log g)(x)` when `g ≥ c_g > 0` and
   `‖∇(log g)‖ ≤ K_g1`.
2. `memLp_and_eLpNorm_H2_le`: `L^s(Ω)` norm bound for `H₂ = c_g⁻¹ * ‖D²g‖ + K_g1 ^ 2`.
3. `mongeAmpere_interior_c2_le_boundary_ls`: ABP maximum principle replacing the pointwise
   `B * R²` interior-to-boundary `C²` bound by `C_abp * K_H2s`.
4. `exists_mongeAmpere_c2_bound_ls`: global `C²` bound and uniform ellipticity depending ONLY on
   `(Ω, s, c_g, C_g, K_g1, K_g2s, Mφ)`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  dotProduct_mongeAmpereHessian_mulVec isUniformlyConvexDomainOfClass_iff mongeAmpereCofactor
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace

section SobC2Helpers

/-- Pointwise Hessian lower bound for `log g` in terms of `c_g⁻¹ * ‖D²g‖ + K_g1 ^ 2` when
`0 < c_g ≤ g` and `‖∇(log g)‖ ≤ K_g1` on open `Ω`. -/
theorem log_g_hessian_lower_of_bound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} {c_g K_g1 : ℝ}
    (hc_g : 0 < c_g) (_hKg1 : 0 ≤ K_g1) (hg_cd : ContDiffOn ℝ 2 g Ω)
    (hg_low : ∀ x ∈ Ω, c_g ≤ g x)
    (hlog_g1 : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1) :
    ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ + K_g1 ^ 2) * ‖v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v := by
  intro x hx v
  have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_low x hx)
  have hlog1 : ∀ y ∈ Ω,
      fderiv ℝ (fun z ↦ Real.log (g z)) y = (g y)⁻¹ • fderiv ℝ g y := fun y hy ↦ by
    have hgd := ((hg_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
    have hgy : g y ≠ 0 := (lt_of_lt_of_le hc_g (hg_low y hy)).ne'
    exact ((Real.hasDerivAt_log hgy).comp_hasFDerivAt y hgd).fderiv
  have hev : fderiv ℝ (fun y ↦ Real.log (g y)) =ᶠ[𝓝 x]
      fun y ↦ (g y)⁻¹ • fderiv ℝ g y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy; exact hlog1 y hy
  rw [hev.fderiv_eq (𝕜 := ℝ)]
  have hgd := ((hg_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
  have hinv_d : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
    have h := (hasDerivAt_inv hgp.ne').comp_hasFDerivAt x hgd
    refine h.congr_fderiv ?_
    ext w; simp [smul_apply, smul_eq_mul]
  have hdg_d := (((hg_cd.fderiv_of_isOpen (m := 1) hΩ le_rfl).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hsmul := hinv_d.smul hdg_d
  have hfun_eq : (fun y ↦ (g y)⁻¹ • fderiv ℝ g y) = (fun y ↦ (g y)⁻¹) • fderiv ℝ g := rfl
  rw [hfun_eq, hsmul.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have h1 : |fderiv ℝ (fderiv ℝ g) x v v| ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2 := by
    calc |fderiv ℝ (fderiv ℝ g) x v v|
        ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖v‖ := abs_fderiv_fderiv_le
      _ = ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2 := by ring
  have ht1 : -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) * ‖v‖ ^ 2 ≤
      (g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v := by
    have hab : |(g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v| ≤
        c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hgp)]
      calc (g x)⁻¹ * |fderiv ℝ (fderiv ℝ g) x v v|
          ≤ c_g⁻¹ * (‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2) :=
              mul_le_mul (inv_anti₀ hc_g (hg_low x hx)) h1 (abs_nonneg _)
                (inv_nonneg.2 hc_g.le)
        _ = c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2 := by ring
    linarith only [(abs_le.1 hab).1]
  have ht2 : -(K_g1 ^ 2) * ‖v‖ ^ 2 ≤
      -((g x ^ 2)⁻¹ * fderiv ℝ g x v * fderiv ℝ g x v) := by
    have hlog_v : |(g x)⁻¹ * fderiv ℝ g x v| ≤ K_g1 * ‖v‖ := by
      have hlv : fderiv ℝ (fun z ↦ Real.log (g z)) x v = (g x)⁻¹ * fderiv ℝ g x v := by
        rw [hlog1 x hx]; simp [smul_apply, smul_eq_mul]
      rw [← hlv]
      exact ((fderiv ℝ (fun z ↦ Real.log (g z)) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hlog_g1 x hx) (norm_nonneg _))
    have hsq : ((g x)⁻¹ * fderiv ℝ g x v) ^ 2 ≤ (K_g1 * ‖v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlog_v 2
    have hrew : ((g x)⁻¹ * fderiv ℝ g x v) ^ 2 =
        (g x ^ 2)⁻¹ * fderiv ℝ g x v * fderiv ℝ g x v := by ring
    have hrew2 : (K_g1 * ‖v‖) ^ 2 = K_g1 ^ 2 * ‖v‖ ^ 2 := by ring
    linarith only [hsq, hrew, hrew2]
  linarith only [ht1, ht2]

/-- `L^s` norm bound and `MemLp` property for `H2 := c_g⁻¹ * ‖D²g‖ + K_g1 ^ 2` on bounded
open `Ω`. -/
theorem memLp_and_eLpNorm_H2_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (_hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {c_g K_g1 K_g2s : ℝ}
    (hc_g : 0 < c_g) (_hKg1 : 0 ≤ K_g1) (_hKg2s : 0 ≤ K_g2s)
    (_hg_cd : ContDiffOn ℝ 2 g Ω)
    (hg2_mem : MemLp (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω))
    (hg2_norm : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s) :
    let H2 : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ + K_g1 ^ 2
    MemLp H2 s (volume.restrict Ω) ∧
      eLpNorm H2 s (volume.restrict Ω) ≤
        ENNReal.ofReal (c_g⁻¹ * K_g2s + K_g1 ^ 2 * (volume Ω).toReal ^ (1 / s.toReal)) := by
  intro H2
  have hs_ne0 : s ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs_ne0 hs_top
  have hvol_lt : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  have h1 : MemLp (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) s (volume.restrict Ω) :=
    hg2_mem.norm.const_mul c_g⁻¹
  have h2 : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ K_g1 ^ 2) s (volume.restrict Ω) :=
    (memLp_const_iff hs_ne0 hs_top).2
      (Or.inr (by rw [Measure.restrict_apply_univ]; exact hvol_lt))
  refine ⟨h1.add h2, ?_⟩
  have hadd : eLpNorm H2 s (volume.restrict Ω) ≤
      eLpNorm (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) s (volume.restrict Ω) +
        eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ K_g1 ^ 2) s (volume.restrict Ω) :=
    eLpNorm_add_le Fact.out
  have hterm1 : eLpNorm (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) s (volume.restrict Ω) ≤
      ENNReal.ofReal (c_g⁻¹ * K_g2s) := by
    change eLpNorm (c_g⁻¹ • (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖)) s (volume.restrict Ω) ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hc_g.le),
      eLpNorm_norm (iteratedFDeriv ℝ 2 g) hg2_mem.aestronglyMeasurable,
      ENNReal.ofReal_mul (inv_nonneg.2 hc_g.le)]
    exact mul_le_mul_of_nonneg_left hg2_norm (by positivity)
  have hterm2 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ K_g1 ^ 2) s (volume.restrict Ω) =
      ENNReal.ofReal (K_g1 ^ 2 * (volume Ω).toReal ^ (1 / s.toReal)) := by
    rw [eLpNorm_const' (K_g1 ^ 2) hs_ne0 hs_top, Measure.restrict_apply_univ,
      Real.eNorm_eq_ofReal (sq_nonneg K_g1), ENNReal.ofReal_mul (sq_nonneg K_g1)]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hvol_lt.ne]
  calc eLpNorm H2 s (volume.restrict Ω)
      ≤ ENNReal.ofReal (c_g⁻¹ * K_g2s) +
          ENNReal.ofReal (K_g1 ^ 2 * (volume Ω).toReal ^ (1 / s.toReal)) := by
          rw [← hterm2]; exact hadd.trans (by gcongr)
    _ = ENNReal.ofReal (c_g⁻¹ * K_g2s + K_g1 ^ 2 * (volume Ω).toReal ^ (1 / s.toReal)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm

private lemma defining_function_bounds_ek {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 4 Ω) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
      (c_ρ M_ρ : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 4 ρ W ∧ 0 < c_ρ ∧ c_ρ ≤ M_ρ ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
      (∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) ∧
      (∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) := by
  rw [isUniformlyConvexDomainOfClass_iff] at hΩ
  obtain ⟨_, hΩ_open, hΩ_bdd, hΩ_ne, _, W, ρ, c_ρ, hW_open, hW_cl, _, hρ_cd4,
    hc_ρ, hΩ_eq, hfr_ρ, hρ_lo⟩ := hΩ
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hcont_m : ∀ m ≤ 4,
      ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ m ρ x‖) (closure Ω) := fun m hm ↦
    ((hρ_cd4.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm)
      hW_open.uniqueDiffOn).congr fun z hz ↦
        (iteratedFDerivWithin_of_isOpen m hW_open hz).symm).norm.mono hW_cl
  have hex_m : ∀ m ≤ 4, ∃ M : ℝ, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M := fun m hm ↦ by
    obtain ⟨x_m, _, hmax⟩ :=
      hcl_comp.exists_isMaxOn (hΩ_ne.mono subset_closure) (hcont_m m hm)
    exact ⟨‖iteratedFDeriv ℝ m ρ x_m‖, fun x hx ↦ hmax hx⟩
  obtain ⟨M0, hM0⟩ := hex_m 0 (by norm_num)
  obtain ⟨M1, hM1⟩ := hex_m 1 (by norm_num)
  obtain ⟨M2, hM2⟩ := hex_m 2 (by norm_num)
  obtain ⟨M3, hM3⟩ := hex_m 3 (by norm_num)
  obtain ⟨M4, hM4⟩ := hex_m 4 le_rfl
  let M_ρ : ℝ := max c_ρ (max M0 (max M1 (max M2 (max M3 M4))))
  refine ⟨W, ρ, c_ρ, M_ρ, hW_open, hW_cl, hρ_cd4, hc_ρ, le_max_left _ _, hΩ_eq, hfr_ρ,
    hρ_lo, fun m hm x hx ↦ ?_⟩
  interval_cases m
  · exact (hM0 x hx).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hM1 x hx).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _))
  · exact (hM2 x hx).trans (le_trans (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  · exact (hM3 x hx).trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  · exact (hM4 x hx).trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))

end SobC2Helpers

/-! ## Section 1: ABP Interior-to-Boundary `C²` Reduction and Global `C²` Bound for `L^s` Data -/

section AbpGlobalC2

/-- **ABP interior `C²` reduction to boundary `C²` for `L^s` (`s > n`) right-hand sides**:
for a `C⁴` convex solution of `mongeAmpereDet u = g` (`0 < g ≤ C_g`) on bounded open `Ω` with
`-H₂ x ≤ ∂_{vv}(log g)(x)` (`‖v‖ = 1`, `H₂ ≥ 0`, `‖H₂‖_{L^s(Ω)} ≤ K_H2s`), any continuous
extension `H_vv` of `∂_{vv} u` to `closure Ω` obeys `H_vv x ≤ M_bdry + C_abp * K_H2s` on
`closure Ω`. -/
theorem mongeAmpere_interior_c2_le_boundary_ls {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {C_g : ℝ} (hCg : 0 < C_g) :
    ∃ C_abp : ℝ, 0 < C_abp ∧
      ∀ {M_bdry K_H2s : ℝ}, 0 ≤ K_H2s →
      ∀ {u g H_vv H₂ : EuclideanSpace ℝ (Fin n) → ℝ} (v : EuclideanSpace ℝ (Fin n)),
        ‖v‖ = 1 → ConvexOn ℝ Ω u → ContDiffOn ℝ 4 u Ω →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, 0 < g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, 0 ≤ H₂ x) →
        MemLp H₂ s (volume.restrict Ω) →
        eLpNorm H₂ s (volume.restrict Ω) ≤ ENNReal.ofReal K_H2s →
        (∀ x ∈ Ω, -H₂ x ≤ fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v) →
        ContinuousOn H_vv (closure Ω) →
        (∀ x ∈ Ω, H_vv x = fderiv ℝ (fderiv ℝ u) x v v) →
        (∀ x ∈ frontier Ω, H_vv x ≤ M_bdry) →
        ∀ x ∈ closure Ω, H_vv x ≤ M_bdry + C_abp * K_H2s := by
  let _hnemp : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs_pos : 0 < s.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hs_top
  have hn_lt_s : (n : ℝ) < s.toReal := by
    have := ENNReal.toReal_strict_mono hs_top hs
    simpa only [ENNReal.toReal_natCast] using this
  let ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvol_lt : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  let vol_r : ℝ := (volume Ω).toReal ^ (1 / (n : ℝ) - 1 / s.toReal)
  have hvol_r_nn : 0 ≤ vol_r := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let C_raw : ℝ := (Metric.diam Ω / ((n : ℝ) * ω ^ (n : ℝ)⁻¹)) * C_g ^ (n : ℝ)⁻¹ * vol_r
  let C_abp : ℝ := max C_raw 1
  have hCabp_pos : 0 < C_abp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_abp, hCabp_pos, fun {M_bdry K_H2s} hKH2s {u g H_vv H₂} v hv_norm hu_conv hu_cd hg_cd
      hg_bnd hdet hH2_nn hH2_mem hH2_lp hlog_lb hH_cont hH_eq hH_bdry ↦ ?_⟩
  have hΩ_bound : ∀ x ∈ Ω, H_vv x ≤ M_bdry + C_abp * K_H2s := fun x hx ↦ by
    let a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
      fun y ↦ (mongeAmpereHessian u y)⁻¹
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -H₂ y
    have hH_cd : ContDiffOn ℝ 2 H_vv Ω := by
      have hu2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
        (hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).fderiv_of_isOpen (m := 2)
          hΩ_open (by norm_num)
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ v)
      exact (ev.contDiff.comp_contDiffOn hu2).congr fun y hy ↦ hH_eq y hy
    have hA_pd : ∀ y ∈ Ω, (mongeAmpereHessian u y).PosDef := fun y hy ↦ by
      have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
        (hu_cd.of_le (by norm_num)) hy
      have hdet_ne : (mongeAmpereHessian u y).det ≠ 0 := by
        rw [det_mongeAmpereHessian, hdet y hy]; exact (hg_bnd y hy).1.ne'
      exact hpsd.posDef_iff_det_ne_zero.2 hdet_ne
    have ha_pd : ∀ y ∈ upperContactSet H_vv Ω, (a y).PosDef := fun y hy ↦
      (hA_pd y (upperContactSet_subset hy)).inv
    have hH_ev : ∀ y ∈ Ω, fderiv ℝ (fderiv ℝ H_vv) y =
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z v v)) y := fun y hy ↦ by
      have hev : H_vv =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (fderiv ℝ u) z v v := by
        filter_upwards [hΩ_open.mem_nhds hy] with z hz; exact hH_eq z hz
      exact hev.fderiv.fderiv_eq (𝕜 := ℝ)
    have hf_sub : ∀ y ∈ upperContactSet H_vv Ω,
        f y ≤ ∑ i : Fin n, ∑ j : Fin n, a y i j *
          fderiv ℝ (fderiv ℝ H_vv) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) :=
      fun y hy ↦ by
        have hyΩ : y ∈ Ω := upperContactSet_subset hy
        rw [hH_ev y hyΩ]
        have hconc := mongeAmpere_second_deriv_log_det_ge hΩ_open hu_conv hu_cd hg_cd
          (fun z hz ↦ (hg_bnd z hz).1) hdet hyΩ v
        exact (hlog_lb y hyΩ).trans hconc
    have hDstar_le : ∀ y ∈ Ω, ((a y).det ^ (n : ℝ)⁻¹)⁻¹ ≤ C_g ^ (n : ℝ)⁻¹ := fun y hy ↦ by
      have hdet_a : (a y).det = (g y)⁻¹ := by
        dsimp [a]
        rw [Matrix.det_nonsing_inv, det_mongeAmpereHessian, hdet y hy, Ring.inverse_eq_inv']
      rw [hdet_a, Real.inv_rpow (hg_bnd y hy).1.le, inv_inv]
      exact Real.rpow_le_rpow (hg_bnd y hy).1.le (hg_bnd y hy).2 (by positivity)
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹
    have hψ_meas_Ω : AEStronglyMeasurable ψ (volume.restrict Ω) := by
      have hu2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
        ((hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).fderiv_of_isOpen (m := 2)
          hΩ_open (by norm_num)).continuousOn
      have hcont_H : ContinuousOn (mongeAmpereHessian u) Ω := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_matrix fun i j ↦ ?_
        have hcomp : Continuous (fun x : Ω ↦ ((fderiv ℝ (fderiv ℝ u) x.1)
            (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) :=
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
            (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))).continuous.comp
              (continuousOn_iff_continuous_domRestrict.1 hu2)
        exact hcomp.congr fun x ↦ (mongeAmpereHessian_apply u x.1 i j).symm
      have hmeas_a_inv : AEStronglyMeasurable (fun y ↦ ((a y).det ^ (n : ℝ)⁻¹)⁻¹)
          (volume.restrict Ω) := by
        have hcont_det : ContinuousOn
            (fun y ↦ ((mongeAmpereHessian u y).det)⁻¹ ^ (n : ℝ)⁻¹) Ω :=
          (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).comp_continuousOn
            ((continuous_id.matrix_det.comp_continuousOn hcont_H).inv₀ fun y hy ↦ by
              change (mongeAmpereHessian u y).det ≠ 0
              rw [det_mongeAmpereHessian, hdet y hy]; exact (hg_bnd y hy).1.ne')
        have hcont_inv : ContinuousOn
            (fun y ↦ (((mongeAmpereHessian u y).det)⁻¹ ^ (n : ℝ)⁻¹)⁻¹) Ω :=
          hcont_det.inv₀ fun y hy ↦ by
            have hdet_pos : 0 < (mongeAmpereHessian u y).det := by
              rw [det_mongeAmpereHessian, hdet y hy]; exact (hg_bnd y hy).1
            exact (Real.rpow_pos_of_pos (inv_pos.2 hdet_pos) _).ne'
        refine (hcont_inv.aestronglyMeasurable hΩ_open.measurableSet).congr ?_
        filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with y _
        dsimp [a]; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hmeas_neg : AEStronglyMeasurable (fun y ↦ (f y)⁻) (volume.restrict Ω) := by
        have hpos_eq : (fun y ↦ (f y)⁻) = fun y ↦ max (-f y) 0 := by
          ext y; rw [negPart_def]
        rw [hpos_eq]
        exact hH2_mem.aestronglyMeasurable.neg.neg.sup aestronglyMeasurable_const
      exact (hmeas_neg.mul hmeas_a_inv).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    have hψ_dom_ae : ∀ᵐ y ∂(volume.restrict Ω),
        ‖ψ y‖ ≤ ‖C_g ^ (n : ℝ)⁻¹ * H₂ y‖ :=
      (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy ↦ by
        have hneg : (f y)⁻ = H₂ y := by
          dsimp [f]; rw [negPart_def, neg_neg, max_eq_left (hH2_nn y hy)]
        have hnn : 0 ≤ ψ y := by
          dsimp [ψ]; rw [hneg]
          exact div_nonneg (hH2_nn y hy) (Real.rpow_nonneg (hA_pd y hy).inv.det_pos.le _)
        have hdom_nn : 0 ≤ C_g ^ (n : ℝ)⁻¹ * H₂ y :=
          mul_nonneg (Real.rpow_nonneg hCg.le _) (hH2_nn y hy)
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hdom_nn]
        dsimp [ψ]
        rw [hneg, div_eq_mul_inv, mul_comm (H₂ y)]
        exact mul_le_mul_of_nonneg_right (hDstar_le y hy) (hH2_nn y hy)
    have hdom_mem : MemLp (fun y ↦ C_g ^ (n : ℝ)⁻¹ * H₂ y) s (volume.restrict Ω) :=
      hH2_mem.const_mul (C_g ^ (n : ℝ)⁻¹)
    have hψ_mem_Ω : MemLp ψ s (volume.restrict Ω) := hdom_mem.of_le hψ_meas_Ω hψ_dom_ae
    have hψ_lp_Ω : eLpNorm ψ s (volume.restrict Ω) ≤
        ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ * K_H2s) := by
      have h1 : eLpNorm ψ s (volume.restrict Ω) ≤
          eLpNorm (fun y ↦ C_g ^ (n : ℝ)⁻¹ * H₂ y) s (volume.restrict Ω) :=
        eLpNorm_mono_ae hψ_meas_Ω hψ_dom_ae
      have h2 : eLpNorm (fun y ↦ C_g ^ (n : ℝ)⁻¹ * H₂ y) s (volume.restrict Ω) ≤
          ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ * K_H2s) := by
        change eLpNorm (C_g ^ (n : ℝ)⁻¹ • H₂) s (volume.restrict Ω) ≤ _
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hCg.le _),
          ENNReal.ofReal_mul (Real.rpow_nonneg hCg.le _)]
        exact mul_le_mul_of_nonneg_left hH2_lp (by positivity)
      exact h1.trans h2
    have hsub_Γ : upperContactSet H_vv Ω ⊆ Ω := upperContactSet_subset
    have hψ_mem_Γ : MemLp ψ s (volume.restrict (upperContactSet H_vv Ω)) :=
      hψ_mem_Ω.mono_measure (Measure.restrict_mono hsub_Γ le_rfl)
    have hn_le_s : (Fintype.card (Fin n) : ℝ≥0∞) ≤ s := by
      rw [Fintype.card_fin]; exact hs.le
    have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hn_le_s
      hψ_mem_Γ.aestronglyMeasurable
    have hmeas_Γ : (volume.restrict (upperContactSet H_vv Ω)) univ ≤ volume Ω := by
      rw [Measure.restrict_apply_univ]; exact measure_mono hsub_Γ
    have hexp_eq : 1 / ((Fintype.card (Fin n) : ℝ≥0∞)).toReal - 1 / s.toReal =
        1 / (n : ℝ) - 1 / s.toReal := by
      rw [Fintype.card_fin, ENNReal.toReal_natCast]
    have hexp_nn : 0 ≤ 1 / (n : ℝ) - 1 / s.toReal := by
      rw [sub_nonneg, one_div_le_one_div hs_pos hn_pos]; exact hn_lt_s.le
    have hvol_pow : (volume.restrict (upperContactSet H_vv Ω) univ) ^
        (1 / ((Fintype.card (Fin n) : ℝ≥0∞)).toReal - 1 / s.toReal) ≤
        ENNReal.ofReal vol_r := by
      rw [hexp_eq]
      calc (volume.restrict (upperContactSet H_vv Ω) univ) ^ (1 / (n : ℝ) - 1 / s.toReal)
          ≤ (volume Ω) ^ (1 / (n : ℝ) - 1 / s.toReal) := by gcongr
        _ = ENNReal.ofReal vol_r := by
            dsimp [vol_r]
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn,
              ENNReal.ofReal_toReal hvol_lt.ne]
    have hψ_lp_Γ : eLpNorm ψ (Fintype.card (Fin n))
        (volume.restrict (upperContactSet H_vv Ω)) ≤
        ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ * K_H2s * vol_r) := by
      have hs_Γ : eLpNorm ψ s (volume.restrict (upperContactSet H_vv Ω)) ≤
          eLpNorm ψ s (volume.restrict Ω) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hsub_Γ le_rfl)
      calc eLpNorm ψ (Fintype.card (Fin n)) (volume.restrict (upperContactSet H_vv Ω))
          ≤ eLpNorm ψ s (volume.restrict (upperContactSet H_vv Ω)) *
              (volume.restrict (upperContactSet H_vv Ω) univ) ^
                (1 / ((Fintype.card (Fin n) : ℝ≥0∞)).toReal - 1 / s.toReal) := hhol
        _ ≤ ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ * K_H2s) * ENNReal.ofReal vol_r :=
              mul_le_mul (hs_Γ.trans hψ_lp_Ω) hvol_pow (by positivity) (by positivity)
        _ = ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ * K_H2s * vol_r) :=
              (ENNReal.ofReal_mul (by positivity)).symm
    have hψ_mem_n : MemLp (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
        (Fintype.card (Fin n)) (volume.restrict (upperContactSet H_vv Ω)) := by
      have hmem : MemLp ψ (Fintype.card (Fin n)) (volume.restrict (upperContactSet H_vv Ω)) :=
        memLp_iff.2 (lt_of_le_of_lt hψ_lp_Γ ENNReal.ofReal_lt_top)
      simpa only [ψ, Fintype.card_fin] using hmem
    have hψ_real : (eLpNorm ψ (Fintype.card (Fin n))
        (volume.restrict (upperContactSet H_vv Ω))).toReal ≤
        C_g ^ (n : ℝ)⁻¹ * K_H2s * vol_r :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hψ_lp_Γ
    have habp := @le_add_mul_eLpNorm_negPart_div_det_rpow (Fin n) _ _ Ω H_vv f a M_bdry x
      _hnemp hΩ_bdd hΩ_open hH_cont (hH_cd.of_le (by norm_num))
      ha_pd hf_sub hψ_mem_n hH_bdry hx
    rw [Fintype.card_fin] at habp hψ_real
    have hcoef_nn : 0 ≤ Metric.diam Ω / ((n : ℝ) * ω ^ (n : ℝ)⁻¹) :=
      div_nonneg Metric.diam_nonneg (by positivity)
    calc H_vv x
        ≤ M_bdry + Metric.diam Ω / ((n : ℝ) * ω ^ (n : ℝ)⁻¹) *
            (eLpNorm ψ n (volume.restrict (upperContactSet H_vv Ω))).toReal := habp
      _ ≤ M_bdry + Metric.diam Ω / ((n : ℝ) * ω ^ (n : ℝ)⁻¹) *
            (C_g ^ (n : ℝ)⁻¹ * K_H2s * vol_r) := by gcongr
      _ = M_bdry + C_raw * K_H2s := by dsimp [C_raw, ω]; ring
      _ ≤ M_bdry + C_abp * K_H2s := by gcongr; exact le_max_left _ _
  intro x hx
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  exact le_of_tendsto ((hH_cont x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
    (Eventually.of_forall fun k ↦ hΩ_bound (seq k) (hseq k))

/-- **Global `C²` a priori bound and uniform ellipticity for `L^s` (`s > n`) right-hand sides**:
every classical convex `C⁴` solution `u` of `mongeAmpereDet u = g` (`0 < c_g ≤ g ≤ C_g`,
`‖∇(log g)‖ ≤ K_g1`, `‖D²g‖_{L^s(Ω)} ≤ K_g2s`) with `u = φ` on `frontier Ω` obeys uniform global
`C⁰`, `C¹`, `C²` bounds and uniform ellipticity for `mongeAmpereHessian u` and
`mongeAmpereCofactor u` depending ONLY on `(Ω, s, c_g, C_g, K_g1, K_g2s, Mφ)`. -/
theorem exists_mongeAmpere_c2_bound_ls {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 4 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {c_g C_g K_g1 K_g2s Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg1 : 0 ≤ K_g1) (hKg2s : 0 ≤ K_g2s)
    (hMφ : 0 ≤ Mφ) :
    ∃ (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1) →
        MemLp (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂) ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U := by
  have hn : 0 < n := hΩ.dim_pos
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  obtain ⟨W, ρ, c_ρ, M_ρ, _, hW_cl, hρ_cd4, hc_ρ, _, hΩ_eq, hfr_ρ, hρ_lo, hρ_bdd⟩ :=
    defining_function_bounds_ek hΩ
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  have hΩ_conv : Convex ℝ Ω := hΩ.convex
  obtain ⟨M_bdry, _, hbdry_c2⟩ := exists_mongeAmpere_boundary_c2_bound hΩ hc_g hCg hKg1 hMφ
  obtain ⟨C_abp, hCabp_pos, habp_c2⟩ :=
    mongeAmpere_interior_c2_le_boundary_ls hn hΩ_open hΩ_bdd hs hs_top hCg_pos
  let K_H2s : ℝ := c_g⁻¹ * K_g2s + K_g1 ^ 2 * (volume Ω).toReal ^ (1 / s.toReal)
  have hKH2s_nn : 0 ≤ K_H2s := by positivity
  let M0 : ℝ := Mφ + ((Mφ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * M_ρ
  let M1 : ℝ := Mφ + ((Mφ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * max M_ρ 0
  let M2_raw : ℝ := M_bdry + C_abp * K_H2s
  let M₂ : ℝ := max (max M0 M1) (max M2_raw (max c_g 1))
  have hM2_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hcg_le : c_g ≤ M₂ ^ n := by
    have h1 : (1 : ℝ) ≤ M₂ := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : c_g ≤ M₂ := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    calc c_g ≤ M₂ := h2
      _ = M₂ ^ 1 := (pow_one M₂).symm
      _ ≤ M₂ ^ n := pow_le_pow_right₀ h1 hn
  let lam_H : ℝ := c_g / M₂ ^ (n - 1)
  let lam_U : ℝ := c_g / M₂
  have hlamH_pos : 0 < lam_H := div_pos hc_g (pow_pos hM2_pos (n - 1))
  have hlamU_pos : 0 < lam_U := div_pos hc_g hM2_pos
  have hMpow_eq : M₂ * M₂ ^ (n - 1) = M₂ ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hlamH_le : lam_H ≤ M₂ :=
    (div_le_iff₀ (pow_pos hM2_pos (n - 1))).2 (by rw [hMpow_eq]; exact hcg_le)
  have hlamU_le : lam_U ≤ M₂ ^ (n - 1) :=
    (div_le_iff₀ hM2_pos).2 (by rw [mul_comm, hMpow_eq]; exact hcg_le)
  refine ⟨M₂, lam_H, M₂, lam_U, M₂ ^ (n - 1), hM2_pos, hlamH_pos, hlamH_le, hlamU_pos,
    hlamU_le, ?_⟩
  intro u φ g D1u D2u hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hg_cd hg_bnd hdet
    hlog_g1 hg2_mem hg2_lp hφ_cont hφ_cd hφ_bdd hbdry
  have hφ_cl0 : ∀ x ∈ closure Ω, |φ x| ≤ Mφ := fun x hx ↦ by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    refine le_of_tendsto ((hφ_cont.norm x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
      (Eventually.of_forall fun k ↦ by
        simpa [iteratedFDeriv_zero_eq_comp] using hφ_bdd 0 (by norm_num) (seq k) (hseq k))
  have hρ_cl0 : ∀ x ∈ closure Ω, |ρ x| ≤ M_ρ := fun x hx ↦ by
    simpa [iteratedFDeriv_zero_eq_comp] using hρ_bdd 0 (by norm_num) x hx
  have hφ_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ φ) x v v| ≤ Mφ * ‖v‖ ^ 2 := fun x hx v ↦
    calc |fderiv ℝ (fderiv ℝ φ) x v v|
        ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ * ‖v‖ := abs_fderiv_fderiv_le
      _ ≤ Mφ * ‖v‖ * ‖v‖ := by have := hφ_bdd 2 (by norm_num) x hx; gcongr
      _ = Mφ * ‖v‖ ^ 2 := by ring
  have hc0 : ∀ x ∈ Ω, |u x| ≤ M0 := fun x hx ↦
    mongeAmpere_c0_bound hn hΩ_open hΩ_bdd hΩ_conv hW_cl (hρ_cd4.of_le (by norm_num)) hc_ρ
      (fun z hz ↦ (hfr_ρ z hz).1) hρ_cl0 hρ_lo hφ_cont (hφ_cd.of_le (by norm_num)) hφ_cl0
      hMφ hφ_hess hu_cont (hu_cd.of_le (by norm_num)) hu_conv (fun z hz ↦ hbdry hz)
      hCg_pos.le (fun z hz ↦ by rw [hdet z hz]; exact (hg_bnd z hz).2) x (subset_closure hx)
  have hc1 : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M1 :=
    mongeAmpere_c1_bound hn hΩ_open hΩ_bdd hΩ_conv hW_cl (hρ_cd4.of_le (by norm_num)) hc_ρ
      (fun z hz ↦ (hfr_ρ z hz).1)
      (fun z hz ↦ by
        have h1 := hρ_bdd 1 (by norm_num) z (subset_closure hz)
        rwa [show ‖fderiv ℝ ρ z‖ = ‖iteratedFDeriv ℝ 1 ρ z‖ from by
          rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map]
          congr 1; ext w; simp [iteratedFDeriv_one_apply]])
      hρ_lo hφ_cont (hφ_cd.of_le (by norm_num)) hMφ
      (fun z hz ↦ by
        have h1 := hφ_bdd 1 (by norm_num) z hz
        rwa [show ‖fderiv ℝ φ z‖ = ‖iteratedFDeriv ℝ 1 φ z‖ from by
          rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map]
          congr 1; ext w; simp [iteratedFDeriv_one_apply]])
      hMφ hφ_hess hu_cont (hu_cd.of_le (by norm_num)) hu_conv (fun z hz ↦ hbdry hz)
      hCg_pos.le (fun z hz ↦ by rw [hdet z hz]; exact (hg_bnd z hz).2)
  let H2 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ + K_g1 ^ 2
  obtain ⟨hH2_mem, hH2_lp⟩ :=
    memLp_and_eLpNorm_H2_le hΩ_open hΩ_bdd hs_top hc_g hKg1 hKg2s hg_cd hg2_mem hg2_lp
  have hlog_g2 := log_g_hessian_lower_of_bound hΩ_open hc_g hKg1 hg_cd
    (fun z hz ↦ (hg_bnd z hz).1) hlog_g1
  have hc2_dir : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ u) x v v ≤ M2_raw * ‖v‖ ^ 2 := fun x hx v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hvn), inv_mul_cancel₀ hvn.ne']
      let H_ww : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ D2u y w w
      have hH_cont : ContinuousOn H_ww (closure Ω) :=
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ _ w)).continuous
          |>.comp_continuousOn hD2u_c
      have hle := habp_c2 hKH2s_nn w hw_norm hu_conv hu_cd hg_cd
        (fun z hz ↦ ⟨lt_of_lt_of_le hc_g (hg_bnd z hz).1, (hg_bnd z hz).2⟩) hdet
        (fun z _ ↦ add_nonneg (mul_nonneg (inv_nonneg.2 hc_g.le) (norm_nonneg _)) (sq_nonneg _))
        hH2_mem hH2_lp
        (fun z hz ↦ by simpa [hw_norm] using hlog_g2 z hz w)
        hH_cont (fun z hz ↦ by dsimp [H_ww]; rw [hD2u_eq z hz])
        (fun z hz ↦ by
          simpa [H_ww, hw_norm] using hbdry_c2 hu_cont (hu_cd.of_le (by norm_num)) hu_conv
            hD1u_c hD1u_eq hD2u_c hD2u_eq (hg_cd.of_le (by norm_num)) hg_bnd hdet hlog_g1
            hφ_cont hφ_cd hφ_bdd hbdry z hz w)
        x (subset_closure hx)
      dsimp [H_ww] at hle
      rw [hD2u_eq x hx] at hle
      simp only [w, map_smul, smul_apply, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      have hsimp : ‖v‖⁻¹ * (‖v‖⁻¹ * fderiv ℝ (fderiv ℝ u) x v v) * ‖v‖ ^ 2 =
          fderiv ℝ (fderiv ℝ u) x v v := by field_simp [hvn.ne']
      linarith only [hmul, hsimp]
  have hM2raw_nn : 0 ≤ M2_raw := by
    obtain ⟨x_in, hx_in⟩ := hΩ.nonempty
    have hbd_nn : 0 ≤ M_bdry := by
      have hex_fr : ∃ z ∈ frontier Ω, True := by
        by_contra hemp; push Not at hemp
        have hcl : IsClosed Ω := closure_subset_iff_isClosed.1 fun z hz ↦ by
          by_contra hnz; exact hemp z ⟨hz, by rwa [hΩ_open.interior_eq]⟩
        have huniv : Ω = univ := (isClopen_iff.1 ⟨hcl, hΩ_open⟩).resolve_left
          hΩ.nonempty.ne_empty
        rw [huniv] at hΩ_bdd
        obtain ⟨r, hr⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
        have hmem : ((max r 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) ∈
            closedBall (0 : EuclideanSpace ℝ (Fin n)) r := hr (mem_univ _)
        have he1 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
        simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he1,
          mul_one] at hmem
        have hnn : 0 ≤ max r 0 + 1 := by linarith [le_max_right r 0]
        rw [abs_of_nonneg hnn] at hmem
        linarith [le_max_left r 0]
      obtain ⟨z, hz, _⟩ := hex_fr
      have hbd0 := hbdry_c2 hu_cont (hu_cd.of_le (by norm_num)) hu_conv hD1u_c hD1u_eq
        hD2u_c hD2u_eq (hg_cd.of_le (by norm_num)) hg_bnd hdet hlog_g1 hφ_cont hφ_cd hφ_bdd
        hbdry z hz (EuclideanSpace.single ⟨0, hn⟩ 1)
      have hnn_z : 0 ≤ D2u z (EuclideanSpace.single ⟨0, hn⟩ 1)
          (EuclideanSpace.single ⟨0, hn⟩ 1) := by
        obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 (frontier_subset_closure hz)
        let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single ⟨0, hn⟩ 1)).comp
            (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single ⟨0, hn⟩ 1))
        refine ge_of_tendsto ((ev.continuous.tendsto (D2u z)).comp
          ((hD2u_c z (frontier_subset_closure hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩)))
          (Eventually.of_forall fun k ↦ ?_)
        change 0 ≤ D2u (seq k) (EuclideanSpace.single ⟨0, hn⟩ 1)
          (EuclideanSpace.single ⟨0, hn⟩ 1)
        rw [hD2u_eq _ (hseq k), ← dotProduct_mongeAmpereHessian_mulVec]
        have hpd_k := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
          (hu_cd.of_le (by norm_num)) (hseq k)
        simpa [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpd_k).2
            (WithLp.ofLp (EuclideanSpace.single ⟨0, hn⟩ 1))
      have he1 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
      rw [he1, one_pow, mul_one] at hbd0
      exact hnn_z.trans hbd0
    positivity
  have hhess_le : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂ := fun x hx ↦ by
    have hM_le : M2_raw ≤ M₂ := le_trans (le_max_left _ _) (le_max_right _ _)
    refine ContinuousMultilinearMap.opNorm_le_bound hM2_pos.le fun m ↦ ?_
    have hm_eq : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm_eq, iteratedFDeriv_two_apply]
    have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ u) x a b = fderiv ℝ (fderiv ℝ u) x b a := fun a b ↦
      (((hu_cd.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)).contDiffAt
        (hΩ_open.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)).eq a b
    have hpsd : ∀ a, 0 ≤ fderiv ℝ (fderiv ℝ u) x a a := fun a ↦ by
      rw [← dotProduct_mongeAmpereHessian_mulVec]
      have hpd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
        (hu_cd.of_le (by norm_num)) hx
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpd).2 (WithLp.ofLp a)
    have habs := psd_bilinear_abs_le (fderiv ℝ (fderiv ℝ u) x) hM2raw_nn hsymm hpsd
      (hc2_dir x hx) (m 0) (m 1)
    simp only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc |fderiv ℝ (fderiv ℝ u) x (m 0) (m 1)| ≤ M2_raw * ‖m 0‖ * ‖m 1‖ := habs
      _ ≤ M₂ * ‖m 0‖ * ‖m 1‖ := by gcongr
      _ = M₂ * (‖m 0‖ * ‖m 1‖) := by ring
  have hiter : ∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂ := fun m hm x hx ↦ by
    interval_cases m
    · have h0 : ‖iteratedFDeriv ℝ 0 u x‖ = |u x| := by simp [iteratedFDeriv_zero_eq_comp]
      rw [h0]; exact (hc0 x hx).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · have h1 : ‖iteratedFDeriv ℝ 1 u x‖ = ‖fderiv ℝ u x‖ := by
        rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map]
        congr 1; ext w; simp [iteratedFDeriv_one_apply]
      rw [h1]; exact (hc1 x hx).trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hhess_le x hx
  have hell := uniformlyEllipticOn_hessian_and_cofactor_of_bounds hn hc_g hM2_pos hcg_le
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
      (hu_cd.of_le (by norm_num)) hx)
    (fun x hx ↦ by rw [hdet x hx]; exact (hg_bnd x hx).1)
    hhess_le
  exact ⟨hiter, hell.1, hell.2⟩

end AbpGlobalC2

end TauCeti.PDE

end
