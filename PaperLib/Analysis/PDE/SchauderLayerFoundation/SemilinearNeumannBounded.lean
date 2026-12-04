/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SemilinearFixedPoint
import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannEnergy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InitialApprox
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorBootstrap
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorSmoothing
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.MaximumPrinciple
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.TemporalGluing
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping
import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallWitness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Global Semilinear Parabolic Homogeneous Neumann Existence on Bounded `C^{2,\theta}` Domains

Under standard Lean axioms, this module upgrades the compatible existence result of
`SemilinearFixedPoint` to arbitrary continuous initial data `u₀ ∈ C⁰(closure Ω)` with
interior parabolic Schauder regularity `C^{2+\delta', 1+\delta'/2}_{\mathrm{int}}` and lifts it
onto bounded `C^{2,\theta}` Euclidean domains.

## Main results

1.
`PaperLib.Analysis.PDE.SchauderLayerFoundation`
`semilinearParabolicNeumann_exists_of_isSmoothNeumannDomain`:
   global existence with interior parabolic Schauder regularity
   (`MemParabolicInteriorC21Holder δ'`) for arbitrary continuous initial data `u₀ ∈ C⁰(closure Ω)`
   on smooth `C^{2,\theta}` Neumann domains.
2. `PaperLib.Analysis.PDE.SchauderLayerFoundation.semilinearParabolicNeumann_exists_ckHolder`: lift
onto
   `TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω`.

## References

* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations
  of Parabolic Type*, Amer. Math. Soc., Providence, RI, 1968.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti ParabolicSpaceTime
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Gradient NNReal
  RealInnerProductSpace Laplacian

section GeneralInitialDataAndBootstrap

private lemma ofCoords_mem_closure_parabolicCylinder {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ofCoords x t ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) := by
  rw [TauCeti.PDE.mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]
  exact ⟨hx, ht⟩

private lemma timeShift_mem_closure_parabolicCylinder {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T r : ℝ} (hT : 0 < T) (hr0 : 0 ≤ r)
    {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))}
    (hp : p ∈ closure (TauCeti.PDE.parabolicCylinder Ω (T - r))) (hTr : 0 < T - r) :
    timeShift r p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) := by
  obtain ⟨hpx, hpt⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hTr).mp hp
  rw [TauCeti.PDE.mem_closure_parabolicCylinder_iff hT, space_timeShift, time_timeShift]
  exact ⟨hpx, ⟨by linarith [hpt.1], by linarith [hpt.2]⟩⟩

private lemma exists_nat_mul_inv_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → C * ((m : ℝ) + 1)⁻¹ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have h1 : C / ε < (m : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
  exact (mul_lt_mul_of_pos_left (by simpa only [inv_div] using inv_strictAnti₀ (div_pos hC hε) h1)
    hC).trans_eq (mul_div_cancel₀ ε hC.ne')

private lemma space_sub_rpow_le_dist_sl {n : ℕ} {δ' δ R_dom : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hδ'₀ : 0 < δ') (hδ'δ : δ' ≤ δ)
    (hδ0 : 0 < δ) (hT : 0 < T) (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R_dom)
    {p q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))}
    (hp : p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T))
    (hq : q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T)) :
    ‖p.space - q.space‖ ^ δ ≤ max 1 ((2 * R_dom) ^ (δ - δ')) * dist p q ^ δ' := by
  set K_diam := max 1 ((2 * R_dom) ^ (δ - δ'))
  have hK_nn : 0 ≤ K_diam := le_max_of_le_left zero_le_one
  rcases eq_or_lt_of_le (norm_nonneg (p.space - q.space)) with hd0 | hd_pos
  · rw [← hd0, Real.zero_rpow hδ0.ne']; exact mul_nonneg hK_nn (Real.rpow_nonneg dist_nonneg _)
  · have hpx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1
    have hqx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq).1
    have hdiam : ‖p.space - q.space‖ ≤ 2 * R_dom := by
      linarith [norm_sub_le p.space q.space, hΩ_R p.space hpx, hΩ_R q.space hqx]
    have hsp_le : ‖p.space - q.space‖ ≤ dist p q := by
      rw [ParabolicSpaceTime.dist_eq,
        dist_eq_norm]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hr1 : ‖p.space - q.space‖ ^ δ ≤ K_diam * ‖p.space - q.space‖ ^ δ' := by
      rcases le_or_gt ‖p.space - q.space‖ 1 with hle1 | _hgt1
      · exact (Real.rpow_le_rpow_of_exponent_ge hd_pos hle1 hδ'δ).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hd_pos.le _) (le_max_left _ _))
      · rw [show ‖p.space - q.space‖ ^ δ =
            ‖p.space - q.space‖ ^ (δ - δ') * ‖p.space - q.space‖ ^ δ' by
          rw [← Real.rpow_add hd_pos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hd_pos.le hdiam
          (sub_nonneg.mpr hδ'δ)).trans (le_max_right _ _)) (Real.rpow_nonneg hd_pos.le _)
    exact hr1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd_pos.le hsp_le hδ'₀.le) hK_nn)

private lemma continuousOn_of_parabolicHolder_diff_sl {n : ℕ} {δ' C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hδ'₀ : 0 < δ') (hC : 0 ≤ C) {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hdiff : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      ∀ q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) \ {p},
        |g p - g q| ≤ C * dist p q ^ δ') :
    ContinuousOn g (closure (TauCeti.PDE.parabolicCylinder Ω T)) := by
  rw [Metric.continuousOn_iff]; intro p hp ε hε
  have hC1_pos : 0 < C + 1 := by linarith
  refine ⟨(ε / (C + 1)) ^ (1 / δ'), by positivity, fun q hq hdist ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; simpa using hε
  · rw [Real.dist_eq, abs_sub_comm]
    have hpow : ((ε / (C + 1)) ^ (1 / δ')) ^ δ' = ε / (C + 1) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ'₀.ne', Real.rpow_one]
    have hstrict : dist p q ^ δ' < ((ε / (C + 1)) ^ (1 / δ')) ^ δ' :=
      Real.rpow_lt_rpow dist_nonneg (by rwa [dist_comm] : dist p q < _) hδ'₀
    exact (hdiff p hp q ⟨hq, hqp⟩).trans_lt ((mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg dist_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hstrict hC1_pos).trans_eq
      (by rw [hpow]; field_simp [hC1_pos.ne'])))

private lemma zero_spatialC2Holder_compat_sl {n : ℕ} {δ' θ : ℝ} {D : GaussGreenBundle n}
    (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D) (hδ'₀ : 0 < δ') (hδ'₁ : δ' < 1) :
    TauCeti.PDE.MemSpatialC2Holder δ' D.interiorSet (fun _ ↦ 0) ∧
      (∀ x ∈ D.boundarySet,
        ⟪gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x, D.outwardNormal x⟫_ℝ = 0) ∧
      TauCeti.PDE.spatialC2HolderNorm δ' D.interiorSet (fun _ ↦ 0) = 0 := by
  have hg0 : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0 := fun x ↦ by
    ext i; rw [PiLp.zero_apply, TauCeti.PDE.gradient_apply_eq_fderiv,
      (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  refine ⟨TauCeti.PDE.MemSpatialC2Holder.of_contDiff hδ'₀ hδ'₁ hD.isBounded contDiff_const,
    fun x _ ↦ by rw [hg0, inner_zero_left], ?_⟩
  have hsp0 : TauCeti.PDE.spatialHolderENorm δ' D.interiorSet (fun _ ↦ 0) = 0 := by
    rw [TauCeti.PDE.spatialHolderENorm_apply, TauCeti.PDE.spatialC0ENorm_apply]; simp
  have hgc : ∀ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) ↦ gradient (fun _ ↦ (0 : ℝ)) x i) = fun _ ↦ 0 :=
    fun i ↦ funext fun x ↦ by rw [hg0, PiLp.zero_apply]
  have hs0 : ∀ i j : Fin n,
      TauCeti.PDE.spatialSecondPartial i j (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) =
        fun _ ↦ 0 := fun i j ↦ funext fun x ↦ by
    rw [TauCeti.PDE.spatialSecondPartial_apply, hgc j, (hasFDerivAt_const (0 : ℝ) x).fderiv,
      zero_apply]
  rw [TauCeti.PDE.spatialC2HolderNorm_apply, TauCeti.PDE.spatialC2HolderENorm_apply]
  simp_rw [hgc, hs0, hsp0]; simp

private def truncClamp (R₀ r : ℝ) : ℝ := max (-R₀) (min R₀ r)

private lemma abs_truncClamp_le {R₀ r : ℝ} (hR₀ : 0 ≤ R₀) : |truncClamp R₀ r| ≤ R₀ :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma truncClamp_eq_self {R₀ r : ℝ} (hr : |r| ≤ R₀) : truncClamp R₀ r = r := by
  have hbd := abs_le.mp hr; dsimp [truncClamp]; rw [min_eq_right hbd.2, max_eq_right hbd.1]

private lemma abs_truncClamp_sub_le (R₀ r₁ r₂ : ℝ) :
    |truncClamp R₀ r₁ - truncClamp R₀ r₂| ≤ |r₁ - r₂| := by
  have hmin : ∀ c x y : ℝ, |min c x - min c y| ≤ |x - y| := fun c x y ↦ by
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [min_eq_right hx, min_eq_left hy]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_right hx, min_eq_right hy]
  have hmax : ∀ c x y : ℝ, |max c x - max c y| ≤ |x - y| := fun c x y ↦ by
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [max_eq_left hx, max_eq_right hy]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · simp [max_eq_left hx, max_eq_left hy]
  exact (hmax (-R₀) _ _).trans (hmin R₀ r₁ r₂)

private lemma memParabolicHolder_comp_trunc_of_reg {n : ℕ} {δ' δ T R_dom MF R₀ KR : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ'₀ : 0 < δ') (hδ'δ : δ' ≤ δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R_dom)
    (hMF : 0 ≤ MF) (hR₀ : 0 ≤ R₀) (hKR : 0 ≤ KR)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_lin : ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ∀ r₁ ∈ Icc (-R₀) R₀, ∀ r₂ ∈ Icc (-R₀) R₀,
        |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ δ + |r₁ - r₂|))
    {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hv : TauCeti.PDE.MemParabolicHolder δ' Ω T v) :
    let K_diam := max 1 ((2 * R_dom) ^ (δ - δ'))
    TauCeti.PDE.MemParabolicHolder δ' Ω T (fun p ↦ F p.space (truncClamp R₀ (v p))) ∧
      TauCeti.PDE.parabolicHolderNorm δ' Ω T (fun p ↦ F p.space (truncClamp R₀ (v p))) ≤
        MF * (1 + R₀) + KR * K_diam + KR * TauCeti.PDE.parabolicHolderNorm δ' Ω T v := by
  intro K_diam
  set M_v : ℝ := TauCeti.PDE.parabolicHolderNorm δ' Ω T v
  have hMv_nn : 0 ≤ M_v := by
    rw [show M_v = TauCeti.PDE.parabolicHolderNorm δ' Ω T v from rfl,
      TauCeti.PDE.parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hsup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      |F p.space (truncClamp R₀ (v p))| ≤ MF * (1 + R₀) := fun p hp ↦
    (hF_lin p.space ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1 _).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_truncClamp_le (r := v p) hR₀]) hMF)
  have hdiff : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      ∀ q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) \ {p},
        |F p.space (truncClamp R₀ (v p)) - F q.space (truncClamp R₀ (v q))| ≤
          (KR * K_diam + KR * M_v) * dist p q ^ δ' := fun p hp q hq ↦ by
    have hpx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1
    have hqx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq.1).1
    have hreg := hF_reg p.space hpx q.space hqx (truncClamp R₀ (v p))
      (abs_le.mp (abs_truncClamp_le hR₀)) (truncClamp R₀ (v q)) (abs_le.mp (abs_truncClamp_le hR₀))
    have hsp := space_sub_rpow_le_dist_sl hδ'₀ hδ'δ (hδ'₀.trans_le hδ'δ) hT hΩ_R hp hq.1
    have htr := (abs_truncClamp_sub_le R₀ (v p) (v q)).trans
      (TauCeti.PDE.abs_sub_le_parabolicHolderNorm hv hp hq.1)
    exact (hreg.trans (mul_le_mul_of_nonneg_left (add_le_add hsp htr) hKR)).trans_eq (by ring)
  have hen : TauCeti.PDE.parabolicHolderENorm δ' Ω T (fun p ↦ F p.space (truncClamp R₀ (v p))) ≤
      ENNReal.ofReal (MF * (1 + R₀) + (KR * K_diam + KR * M_v)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact TauCeti.PDE.parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨TauCeti.PDE.memParabolicHolder_iff.mpr ⟨hδ'₀, hδ'δ.trans_lt hδ₁,
    continuousOn_of_parabolicHolder_diff_sl hδ'₀ (by positivity) hdiff,
    hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [TauCeti.PDE.parabolicHolderNorm_apply]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hen).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_eq (by ring)

private lemma memParabolicHolder_congr_eqOn {n : ℕ} {δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g₁ g₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hEq : EqOn g₁ g₂ (closure (TauCeti.PDE.parabolicCylinder Ω T)))
    (hg₁ : TauCeti.PDE.MemParabolicHolder δ Ω T g₁) :
    TauCeti.PDE.MemParabolicHolder δ Ω T g₂ ∧
      TauCeti.PDE.parabolicHolderNorm δ Ω T g₂ = TauCeti.PDE.parabolicHolderNorm δ Ω T g₁ := by
  obtain ⟨hδ0, hδ1, hcont, hlt⟩ := TauCeti.PDE.memParabolicHolder_iff.mp hg₁
  have hen : TauCeti.PDE.parabolicHolderENorm δ Ω T g₂ =
      TauCeti.PDE.parabolicHolderENorm δ Ω T g₁ := by
    rw [TauCeti.PDE.parabolicHolderENorm_apply, TauCeti.PDE.parabolicHolderENorm_apply]
    congr 1
    · exact iSup_congr fun p ↦ iSup_congr fun hp ↦ by rw [hEq hp]
    · exact iSup_congr fun p ↦ iSup_congr fun hp ↦ iSup_congr fun q ↦ iSup_congr fun hq ↦ by
        rw [hEq hp, hEq hq.1]
  refine ⟨TauCeti.PDE.memParabolicHolder_iff.mpr ⟨hδ0, hδ1, hcont.congr hEq.symm, hen ▸ hlt⟩, ?_⟩
  rw [TauCeti.PDE.parabolicHolderNorm_apply, TauCeti.PDE.parabolicHolderNorm_apply, hen]

private lemma parabolicHolderNorm_mul_timeCutoff_of_shift_le {n : ℕ} {δ T r₁ r₂ L₁ M_g : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr₁_pos : 0 < r₁) (hr : r₁ < r₂) (hr₂_lt : r₂ < T) (hL₁ : 1 ≤ L₁)
    (hlip : ∀ t s : ℝ, |TauCeti.PDE.timeCutoff r₁ r₂ t - TauCeti.PDE.timeCutoff r₁ r₂ s| ≤
      L₁ * (r₂ - r₁)⁻¹ * |t - s|)
    (hMg : 0 ≤ M_g) {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg_cont : ContinuousOn g (closure (TauCeti.PDE.parabolicCylinder Ω T)))
    (hg_sup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T), |g p| ≤ M_g)
    (hg_sh : TauCeti.PDE.MemParabolicHolder δ Ω (T - r₁) (fun p ↦ g (timeShift r₁ p))) :
    let d := r₂ - r₁
    let K₂' := L₁ * (T ^ (1 - δ / 2) + 2)
    TauCeti.PDE.MemParabolicHolder δ Ω T (fun p ↦ TauCeti.PDE.timeCutoff r₁ r₂ p.time * g p) ∧
      TauCeti.PDE.parabolicHolderNorm δ Ω T (fun p ↦ TauCeti.PDE.timeCutoff r₁ r₂ p.time * g p) ≤
        TauCeti.PDE.parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ g (timeShift r₁ p)) +
          (1 + K₂' * d⁻¹) * M_g := by
  intro d K₂'
  have hT : 0 < T := hr₁_pos.trans (hr.trans hr₂_lt)
  have hTr₁ : 0 < T - r₁ := sub_pos.mpr (hr.trans hr₂_lt)
  set η := TauCeti.PDE.timeCutoff r₁ r₂
  set M_sh := TauCeti.PDE.parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ g (timeShift r₁ p))
  have hMsh_nn : 0 ≤ M_sh := by
    rw [show M_sh = TauCeti.PDE.parabolicHolderNorm δ Ω (T - r₁) _ from rfl,
      TauCeti.PDE.parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hcont_prod : ContinuousOn (fun p ↦ η p.time * g p)
      (closure (TauCeti.PDE.parabolicCylinder Ω T)) :=
    ((TauCeti.PDE.contDiff_timeCutoff r₁ r₂).continuous.comp
      continuous_time).continuousOn.mul hg_cont
  have hsup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T), |η p.time * g p| ≤ M_g :=
    fun p hp ↦ by
      rw [abs_mul]; simpa using mul_le_mul (TauCeti.PDE.abs_timeCutoff_le_one r₁ r₂ p.time)
        (hg_sup p hp) (abs_nonneg _) zero_le_one
  have hη_diff : ∀ {p q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))} {t s : ℝ},
      p.time ∈ Icc (0 : ℝ) T → q.time ∈ Icc (0 : ℝ) T → |t - s| ≤ |p.time - q.time| →
      |η t - η s| * M_g ≤ K₂' * d⁻¹ * M_g * dist p q ^ δ := fun {p q t s} hp_tm hq_tm hts_le ↦ by
    have ht_sqrt : |p.time - q.time| ^ (1 / 2 : ℝ) ≤ dist p q := by
      rw [← Real.sqrt_eq_rpow, ParabolicSpaceTime.dist_eq]; exact le_add_of_nonneg_left dist_nonneg
    have hts_rpow : |p.time - q.time| ^ (δ / 2) ≤ dist p q ^ δ := by
      rw [show |p.time - q.time| ^ (δ / 2) = (|p.time - q.time| ^ (1 / 2 : ℝ)) ^ δ by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
      exact Real.rpow_le_rpow (by positivity) ht_sqrt hδ0.le
    have htm : |p.time - q.time| ≤ (T ^ (1 - δ / 2) + 2) * dist p q ^ δ := by
      rcases eq_or_lt_of_le (abs_nonneg (p.time - q.time)) with h0 | hpos
      · rw [← h0]; exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg δ)
      · have hleT : |p.time - q.time| ≤ T :=
          abs_le.mpr ⟨by linarith [hp_tm.1, hq_tm.2], by linarith [hp_tm.2, hq_tm.1]⟩
        have hpow1 : |p.time - q.time| ^ (1 - δ / 2) ≤ T ^ (1 - δ / 2) + 2 := by
          rcases le_or_gt |p.time - q.time| 1 with hle1 | _hgt1
          · exact (Real.rpow_le_one hpos.le hle1 (by linarith)).trans
              (by linarith [Real.rpow_nonneg hT.le (1 - δ / 2)])
          · exact (Real.rpow_le_rpow hpos.le hleT (by linarith)).trans (by linarith)
        rw [show |p.time - q.time| =
          |p.time - q.time| ^ (1 - δ / 2) * |p.time - q.time| ^ (δ / 2) by
          conv_lhs => rw [← Real.rpow_one |p.time - q.time|]
          rw [← Real.rpow_add hpos, sub_add_cancel]]
        exact mul_le_mul hpow1 hts_rpow (by positivity) (by positivity)
    have hmul : |η t - η s| * M_g ≤ (L₁ * d⁻¹ * |p.time - q.time|) * M_g :=
      mul_le_mul_of_nonneg_right ((hlip t s).trans (mul_le_mul_of_nonneg_left hts_le
        (by positivity))) hMg
    exact (hmul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htm (by positivity))
      hMg)).trans_eq (by dsimp [K₂']; ring)
  have hcross_le_r1 : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      ∀ q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T), p.time ≤ r₁ →
      |η p.time * g p - η q.time * g q| ≤ K₂' * d⁻¹ * M_g * dist p q ^ δ := fun p hp q hq hpr₁ ↦ by
    obtain ⟨_, hp_tm⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨_, hq_tm⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq
    rw [show η p.time = 0 from TauCeti.PDE.timeCutoff_of_le hr hpr₁, zero_mul, zero_sub, abs_neg]
    rcases le_or_gt q.time r₁ with hqr₁ | hqr₁
    · rw [show η q.time = 0 from TauCeti.PDE.timeCutoff_of_le hr hqr₁, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg δ)
    · have hqr : |q.time - r₁| ≤ |p.time - q.time| := by
        rw [abs_of_pos (sub_pos.mpr hqr₁), abs_sub_comm,
          abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hpr₁ hqr₁))]; linarith
      have hr1_0 : η r₁ = 0 := TauCeti.PDE.timeCutoff_of_le hr le_rfl
      calc |η q.time * g q| = |η q.time - η r₁| * |g q| := by rw [hr1_0, sub_zero, abs_mul]
        _ ≤ |η q.time - η r₁| * M_g := mul_le_mul_of_nonneg_left (hg_sup q hq) (abs_nonneg _)
        _ ≤ K₂' * d⁻¹ * M_g * dist p q ^ δ := hη_diff hp_tm hq_tm hqr
  have hdiff : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      ∀ q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) \ {p},
        |η p.time * g p - η q.time * g q| ≤ (M_sh + K₂' * d⁻¹ * M_g) * dist p q ^ δ := by
    intro p hp q hq
    obtain ⟨hpx, hp_tm⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨hqx, hq_tm⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq.1
    rcases le_or_gt p.time r₁ with hpr₁ | hpr₁
    · exact (hcross_le_r1 p hp q hq.1 hpr₁).trans
        (by nlinarith [hMsh_nn, Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) δ])
    · rcases le_or_gt q.time r₁ with hqr₁ | hqr₁
      · rw [abs_sub_comm, dist_comm]; exact (hcross_le_r1 q hq.1 p hp hqr₁).trans
          (by nlinarith [hMsh_nn, Real.rpow_nonneg (dist_nonneg (x := q) (y := p)) δ])
      · have hsh : ∀ z : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)),
            z.space ∈ closure Ω → z.time ∈ Icc 0 T → r₁ ≤ z.time →
            timeShift (-r₁) z ∈ closure (TauCeti.PDE.parabolicCylinder Ω (T - r₁)) :=
          fun z hz_sp hz_tm hzr ↦ (TauCeti.PDE.mem_closure_parabolicCylinder_iff hTr₁).mpr
            (by rw [space_timeShift, time_timeShift]
                exact ⟨hz_sp, ⟨by linarith [hz_tm.1, hzr], by linarith [hz_tm.2]⟩⟩)
        have hsh_eq : ∀ z : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)),
            timeShift r₁ (timeShift (-r₁) z) = z := fun z ↦ by
          rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]; rfl
        have hg_pq : |g p - g q| ≤ M_sh * dist p q ^ δ := by
          have h1 := TauCeti.PDE.abs_sub_le_parabolicHolderNorm hg_sh
            (hsh p hpx hp_tm hpr₁.le) (hsh q hqx hq_tm hqr₁.le)
          rwa [hsh_eq p, hsh_eq q, (timeShift (-r₁)).dist_eq p q] at h1
        have h1 : |η p.time * (g p - g q)| ≤ M_sh * dist p q ^ δ := by
          rw [abs_mul]; simpa using mul_le_mul (TauCeti.PDE.abs_timeCutoff_le_one r₁ r₂ p.time)
            hg_pq (abs_nonneg _) zero_le_one
        have h2 : |(η p.time - η q.time) * g q| ≤ K₂' * d⁻¹ * M_g * dist p q ^ δ := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hg_sup q hq.1) (abs_nonneg _)).trans
            (hη_diff hp_tm hq_tm le_rfl)
        rw [show η p.time * g p - η q.time * g q =
          η p.time * (g p - g q) + (η p.time - η q.time) * g q by ring]
        linarith [abs_add_le (η p.time * (g p - g q)) ((η p.time - η q.time) * g q)]
  have hhenorm : TauCeti.PDE.parabolicHolderENorm δ Ω T (fun p ↦ η p.time * g p) ≤
      ENNReal.ofReal (M_sh + (1 + K₂' * d⁻¹) * M_g) := by
    rw [show M_sh + (1 + K₂' * d⁻¹) * M_g = M_g + (M_sh + K₂' * d⁻¹ * M_g) by ring,
      ENNReal.ofReal_add hMg (by positivity)]
    exact TauCeti.PDE.parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨TauCeti.PDE.memParabolicHolder_iff.mpr
    ⟨hδ0, hδ1, hcont_prod, hhenorm.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [TauCeti.PDE.parabolicHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhenorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma geom_absorb_sl {a : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ k : ℕ, a k ≤ (1 / 8 : ℝ) * a (k + 1) + B * (4 : ℝ) ^ k) :
    ∀ K : ℕ, a 0 ≤ (1 / 8 : ℝ) ^ K * a K + 2 * B * (1 - (1 / 2 : ℝ) ^ K) := by
  intro K; induction K with
  | zero => simp
  | succ m ih =>
    have hmul := mul_le_mul_of_nonneg_left (hstep m) (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ m)
    have hpow1 : (1 / 8 : ℝ) ^ m * ((1 / 8 : ℝ) * a (m + 1)) =
        (1 / 8 : ℝ) ^ (m + 1) * a (m + 1) := by rw [pow_succ']; ring
    have hpow2 : (1 / 8 : ℝ) ^ m * (B * (4 : ℝ) ^ m) = B * (1 / 2 : ℝ) ^ m := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    have hgeom : 2 * B * (1 - (1 / 2 : ℝ) ^ m) + B * (1 / 2 : ℝ) ^ m =
        2 * B * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by rw [pow_succ']; ring
    linarith

private lemma semilinear_interior_c21_uniform_bound {n : ℕ}
    {θ δ' δ T R_dom M_b R₀ MF KR : ℝ} {D : GaussGreenBundle n}
    (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D) (hδ'₀ : 0 < δ') (hδ'δ : δ' ≤ δ)
    (hδ'θ : δ' ≤ θ) (hδ'half : δ' < 1 / 2) (hδ₁ : δ < 1) (hT : 0 < T)
    (hΩ_R : ∀ x ∈ closure D.interiorSet, ‖x‖ ≤ R_dom)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbc : TauCeti.PDE.IsHolderRegularParabolicCoeffs δ' D.interiorSet T
      (fun p ↦ b p.space) (fun _ ↦ 0))
    (hMb_nn : 0 ≤ M_b)
    (hb_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t).space‖ ≤ M_b)
    (hR₀ : 0 < R₀) (hMF_nn : 0 ≤ MF) (hKR_nn : 0 ≤ KR)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_lin : ∀ x ∈ closure D.interiorSet, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ x ∈ closure D.interiorSet, ∀ y ∈ closure D.interiorSet,
      ∀ r₁ ∈ Icc (-R₀) R₀, ∀ r₂ ∈ Icc (-R₀) R₀,
        |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ δ + |r₁ - r₂|)) :
    ∃ B_boot : ℝ, 0 ≤ B_boot ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
        {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ},
        TauCeti.PDE.MemParabolicC21Holder δ' D.interiorSet T u →
        TauCeti.PDE.IsClassicalParabolicNeumannSolution D T (fun p ↦ b p.space) (fun _ ↦ 0)
          (fun p ↦ F p.space (u p)) u₀ u →
        (∀ p ∈ closure (TauCeti.PDE.parabolicCylinder D.interiorSet T), |u p| ≤ R₀) →
        ∀ τ ∈ Ioo (0 : ℝ) T,
          TauCeti.PDE.parabolicC21HolderNorm δ' D.interiorSet (T - τ)
            (fun p ↦ u (timeShift τ p)) ≤ B_boot * (min 1 τ)⁻¹ ^ 2 := by
  set Ω := D.interiorSet; have hδ'₁ : δ' < 1 := hδ'half.trans (by norm_num)
  obtain ⟨C_par0, _, hsolve⟩ := TauCeti.PDE.parabolic_neumann_schauder_same_exponent
    (α := (⟨δ', hδ'₀.le⟩ : ℝ≥0)) (NNReal.coe_lt_coe.mp hδ'₀) (NNReal.coe_lt_coe.mp hδ'₁)
    hT (hD.mono_exponent hδ'₀ hδ'θ) hbc
  set C_par : ℝ := max 1 C_par0; have hCpar_ge1 : 1 ≤ C_par := le_max_left _ _
  obtain ⟨L₁, L₂, hL₁, hL₂, hcut_bds⟩ := TauCeti.PDE.exists_timeCutoff_deriv_bounds
  obtain ⟨C_interp, _, hinterp⟩ :=
    TauCeti.PDE.parabolicHolderNorm_le_add_parabolicC21HolderNorm hD hδ'₀ hδ'half
  obtain ⟨hzero_c2, hzero_compat, hzero_norm⟩ := zero_spatialC2Holder_compat_sl hD hδ'₀ hδ'₁
  set K₁ : ℝ := L₁ * max 1 (T ^ (1 - δ' / 2)); set K₂ : ℝ := L₂ * (T ^ (1 - δ' / 2) + 2)
  set K₂' : ℝ := L₁ * (T ^ (1 - δ' / 2) + 2)
  have hK1_ge1 : 1 ≤ K₁ := by have : 1 ≤ max 1 (T ^ (1 - δ' / 2)) := le_max_left _ _; nlinarith
  set M_F_sup : ℝ := MF * (1 + R₀); set K_diam : ℝ := max 1 ((2 * R_dom) ^ (δ - δ'))
  set K_mult : ℝ := K₁ + KR; have hKmult_ge1 : 1 ≤ K_mult := by linarith
  set M_c : ℝ := 2 * M_F_sup + KR * K_diam + K₂' * M_F_sup + (L₁ + K₂) * R₀
  set C_step : ℝ := 8 * C_par ^ 2 * K_mult ^ 2 * C_interp * R₀ + C_par * M_c
  have hCstep_nn : 0 ≤ C_step := by positivity
  refine ⟨8 * C_step, by positivity, fun {u₀ u} hu hu_sol hu_sup τ hτ ↦ ?_⟩
  have hsingle : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < T →
      TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - r₂) (fun p ↦ u (timeShift r₂ p)) ≤
        (1 / 8 : ℝ) *
          TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) +
          C_step * (min 1 (r₂ - r₁))⁻¹ ^ 2 := by
    intro r₁ r₂ hr₁_pos hr₁₂ hr₂_lt
    set d : ℝ := min 1 (r₂ - r₁)
    have hd_pos : 0 < d := lt_min zero_lt_one (sub_pos.mpr hr₁₂)
    have hd_le1 : d ≤ 1 := min_le_left _ _
    have hdinv_ge1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd_pos).mpr hd_le1
    have hdinv_le_sq : d⁻¹ ≤ d⁻¹ ^ 2 :=
      (mul_one _).symm.trans_le ((mul_le_mul_of_nonneg_left hdinv_ge1 (by positivity)).trans_eq
        (sq d⁻¹).symm)
    have h1_le_sq : (1 : ℝ) ≤ d⁻¹ ^ 2 := one_le_pow₀ hdinv_ge1
    set r₁' : ℝ := r₂ - d
    have hr₁'_ge : r₁ ≤ r₁' := by dsimp [r₁']; linarith [min_le_right (1 : ℝ) (r₂ - r₁)]
    have hr₁'_pos : 0 < r₁' := lt_of_lt_of_le hr₁_pos hr₁'_ge
    have hr₁'_lt : r₁' < r₂ := by dsimp [r₁']; linarith
    have hr₂_sub_r₁' : r₂ - r₁' = d := by dsimp [r₁']; ring
    have hTr₁'_pos : 0 < T - r₁' := sub_pos.mpr (hr₁'_lt.trans hr₂_lt)
    have hTr₂_pos : 0 < T - r₂ := sub_pos.mpr hr₂_lt
    set η : ℝ → ℝ := TauCeti.PDE.timeCutoff r₁' r₂
    obtain ⟨hd1, _, hlip1, hlip2⟩ := hcut_bds hr₁'_lt
    have hu_int := hu.memParabolicInteriorC21Holder
    have hu_sh_c21 := (TauCeti.PDE.memParabolicInteriorC21Holder_iff.mp hu_int).2.2.2 r₁'
      ⟨hr₁'_pos, hr₁'_lt.trans hr₂_lt⟩
    set f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ F p.space (u p)
    have hf_cont : ContinuousOn f (closure (TauCeti.PDE.parabolicCylinder Ω T)) := by
      have htr := memParabolicHolder_comp_trunc_of_reg hδ'₀ hδ'δ hδ₁ hT hΩ_R hMF_nn hR₀.le
        hKR_nn hF_lin hF_reg hu.memParabolicHolder
      exact (TauCeti.PDE.memParabolicHolder_iff.mp (memParabolicHolder_congr_eqOn (g₂ := f)
        (fun p hp ↦ by dsimp only [f]; rw [truncClamp_eq_self (hu_sup p hp)]) htr.1).1).2.2.1
    have hf_sup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T), |f p| ≤ M_F_sup :=
      fun p hp ↦ (hF_lin p.space ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1
        _).trans (mul_le_mul_of_nonneg_left (by linarith [hu_sup p hp]) hMF_nn)
    have hf_sh_est : TauCeti.PDE.MemParabolicHolder δ' Ω (T - r₁') (fun p ↦ f (timeShift r₁' p)) ∧
        TauCeti.PDE.parabolicHolderNorm δ' Ω (T - r₁') (fun p ↦ f (timeShift r₁' p)) ≤
          M_F_sup + KR * K_diam + KR *
            TauCeti.PDE.parabolicHolderNorm δ' Ω (T - r₁') (fun p ↦ u (timeShift r₁' p)) := by
      have htr := memParabolicHolder_comp_trunc_of_reg hδ'₀ hδ'δ hδ₁ hTr₁'_pos hΩ_R hMF_nn
        hR₀.le hKR_nn hF_lin hF_reg hu_sh_c21.memParabolicHolder
      obtain ⟨hm, hnm⟩ := memParabolicHolder_congr_eqOn (g₂ := fun p ↦ f (timeShift r₁' p))
        (fun p hp ↦ by
          have hp_sh := timeShift_mem_closure_parabolicCylinder hT hr₁'_pos.le hp hTr₁'_pos
          dsimp only [f]; rw [space_timeShift, truncClamp_eq_self (hu_sup _ hp_sh)]) htr.1
      exact ⟨hm, hnm.symm ▸ htr.2⟩
    have hηf := parabolicHolderNorm_mul_timeCutoff_of_shift_le hδ'₀ hδ'₁ hr₁'_pos hr₁'_lt hr₂_lt
      hL₁ hlip1 (by positivity) hf_cont hf_sup hf_sh_est.1
    rw [hr₂_sub_r₁'] at hηf
    have hη'u := TauCeti.PDE.parabolicHolderNorm_deriv_timeCutoff_mul_le hδ'₀ hδ'₁ hr₁'_pos hr₁'_lt
      hr₂_lt (by rw [hr₂_sub_r₁']; exact hd_le1) hL₁ hL₂ hd1 hlip2 hR₀.le
      (TauCeti.PDE.memParabolicC21Holder_iff.mp hu).2.2.2.2.2.1 hu_sup hu_sh_c21.memParabolicHolder
    rw [hr₂_sub_r₁'] at hη'u
    set g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ η p.time * f p + deriv η p.time * u p
    obtain ⟨hg_mem, hg_norm⟩ := TauCeti.PDE.memParabolicHolder_add hηf.1 hη'u.1
    obtain ⟨w, hw_c21, hw_sol, hw_est⟩ := hsolve g (fun _ ↦ 0) hg_mem hzero_c2 hzero_compat
    have hwu_eqOn_r2 : EqOn (fun p ↦ u (timeShift r₂ p)) (fun p ↦ w (timeShift r₂ p))
        (closure (TauCeti.PDE.parabolicCylinder Ω (T - r₂))) := fun p hp ↦ by
      have hv_sol := TauCeti.PDE.isClassicalParabolicNeumannSolution_mul_timeCutoff hr₁'_pos hr₁'_lt
        hu_sol
      have h0 := TauCeti.PDE.abs_le_of_isClassicalParabolicNeumannSolution hD (M₀ := 0) (M_f := 0)
        (hw_sol.sub hv_sol) hMb_nn le_rfl le_rfl le_rfl hb_bd (fun _ _ _ _ ↦ by simp)
        (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [g, η, f]) (timeShift r₂ p)
        (timeShift_mem_closure_parabolicCylinder hT (hr₁'_pos.trans hr₁'_lt).le hp hTr₂_pos)
      have hη1 : η (timeShift r₂ p).time = 1 := by
        rw [time_timeShift]; exact TauCeti.PDE.timeCutoff_of_ge hr₁'_lt
          (by linarith [((TauCeti.PDE.mem_closure_parabolicCylinder_iff hTr₂_pos).mp hp).2.1])
      simp only [zero_add, mul_zero] at h0
      have h0' := sub_eq_zero.mp (abs_nonpos_iff.mp h0)
      change w (timeShift r₂ p) = η (timeShift r₂ p).time * u (timeShift r₂ p) at h0'
      rw [hη1, one_mul] at h0'
      exact h0'.symm
    have hnorm_u_le_w : TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - r₂)
        (fun p ↦ u (timeShift r₂ p)) ≤ TauCeti.PDE.parabolicC21HolderNorm δ' Ω T w := by
      have hu_r2 := (TauCeti.PDE.memParabolicInteriorC21Holder_iff.mp hu_int).2.2.2 r₂
        ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩
      have hw_r2 := (TauCeti.PDE.memParabolicInteriorC21Holder_iff.mp
        hw_c21.memParabolicInteriorC21Holder).2.2.2 r₂ ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩
      rw [TauCeti.PDE.parabolicC21HolderNorm_congr_of_eqOn hD.isOpen hu_r2 hw_r2 hwu_eqOn_r2]
      exact TauCeti.PDE.parabolicC21HolderNorm_timeShift_le hw_c21 ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩
    set ε : ℝ := (8 * C_par * K_mult * d⁻¹)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have h1prod : 1 ≤ C_par * K_mult * d⁻¹ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpar_ge1 hKmult_ge1) hdinv_ge1
    have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hinterp_sh := hinterp hTr₁'_pos hR₀.le hε_pos hε_le1 hu_sh_c21 (fun p hp ↦
      hu_sup _ (timeShift_mem_closure_parabolicCylinder hT hr₁'_pos.le hp hTr₁'_pos))
    have hsh_mono : TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - r₁')
        (fun p ↦ u (timeShift r₁' p)) ≤
        TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) := by
      rcases hr₁'_ge.eq_or_lt with h_eq | h_lt
      · rw [← h_eq]
      · have h1 := TauCeti.PDE.parabolicC21HolderNorm_timeShift_le
          ((TauCeti.PDE.memParabolicInteriorC21Holder_iff.mp hu_int).2.2.2 r₁
            ⟨hr₁_pos, hr₁₂.trans hr₂_lt⟩) ⟨sub_pos.mpr h_lt, by linarith⟩
        rwa [show T - r₁ - (r₁' - r₁) = T - r₁' by ring,
          show (fun p ↦ u (timeShift r₁ (timeShift (r₁' - r₁) p))) =
            fun p ↦ u (timeShift r₁' p) from funext fun p ↦ by
            rw [timeShift_timeShift, show r₁ + (r₁' - r₁) = r₁' by ring]] at h1
    set S_sh := TauCeti.PDE.parabolicHolderNorm δ' Ω (T - r₁') (fun p ↦ u (timeShift r₁' p))
    set A_r1 := TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p))
    have hS_sh_nn : 0 ≤ S_sh := by
      rw [show S_sh = TauCeti.PDE.parabolicHolderNorm δ' Ω (T - r₁') _ from rfl,
        TauCeti.PDE.parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
    have hS_sh_le := hinterp_sh.trans (add_le_add (mul_le_mul_of_nonneg_left hsh_mono hε_pos.le)
      le_rfl)
    have hg_bound : TauCeti.PDE.parabolicHolderNorm δ' Ω T g ≤
        K_mult * d⁻¹ * (ε * A_r1 + C_interp * ε⁻¹ * R₀) + M_c * d⁻¹ ^ 2 := by
      have hK_le : KR * S_sh + K₁ * d⁻¹ * S_sh ≤ K_mult * d⁻¹ * S_sh := by
        have hkr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdinv_ge1 hKR_nn) hS_sh_nn
        rw [mul_one] at hkr
        have : (KR + K₁) * d⁻¹ * S_sh = K_mult * d⁻¹ * S_sh := by dsimp [K_mult]; ring
        linarith
      have hconst_le : M_F_sup + KR * K_diam + (1 + K₂' * d⁻¹) * M_F_sup +
          (L₁ + K₂) * d⁻¹ ^ 2 * R₀ ≤ M_c * d⁻¹ ^ 2 := by
        have : 0 ≤ K_diam := le_max_of_le_left zero_le_one
        have h2m := mul_le_mul_of_nonneg_left h1_le_sq (by positivity : 0 ≤
          2 * M_F_sup + KR * K_diam)
        have hk2m := mul_le_mul_of_nonneg_left hdinv_le_sq (by positivity : 0 ≤ K₂' * M_F_sup)
        have : M_c * d⁻¹ ^ 2 = (2 * M_F_sup + KR * K_diam) * d⁻¹ ^ 2 +
            K₂' * M_F_sup * d⁻¹ ^ 2 + (L₁ + K₂) * R₀ * d⁻¹ ^ 2 := by dsimp [M_c]; ring
        linarith
      have ht1 := hηf.2.trans (add_le_add hf_sh_est.2 le_rfl)
      have ht2 : TauCeti.PDE.parabolicHolderNorm δ' Ω T (fun p ↦ deriv η p.time * u p) ≤
          K₁ * d⁻¹ * S_sh + (L₁ + K₂) * d⁻¹ ^ 2 * R₀ := by simpa only [K₁, K₂] using hη'u.2
      have hmul_S := mul_le_mul_of_nonneg_left hS_sh_le (by positivity : 0 ≤ K_mult * d⁻¹)
      linarith [hg_norm]
    have hw_bound : TauCeti.PDE.parabolicC21HolderNorm δ' Ω T w ≤
        (1 / 8 : ℝ) * A_r1 + C_step * d⁻¹ ^ 2 := by
      have hCpar_le : C_par0 * (TauCeti.PDE.spatialC2HolderNorm δ' Ω (fun _ ↦ 0) +
          TauCeti.PDE.parabolicHolderNorm δ' Ω T g) ≤
          C_par * TauCeti.PDE.parabolicHolderNorm δ' Ω T g := by
        rw [hzero_norm, zero_add]; exact mul_le_mul_of_nonneg_right (le_max_right 1 C_par0)
          (by rw [TauCeti.PDE.parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg)
      have hmul := hw_est.trans
        (hCpar_le.trans (mul_le_mul_of_nonneg_left hg_bound (by positivity)))
      have hε_cancel : C_par * (K_mult * d⁻¹ * ε) = (1 / 8 : ℝ) := by
        have hne : 8 * C_par * K_mult * d⁻¹ ≠ 0 := by positivity
        dsimp only [ε]; field_simp [hne]
      rw [show C_par * (K_mult * d⁻¹ * (ε * A_r1 + C_interp * ε⁻¹ * R₀) + M_c * d⁻¹ ^ 2) =
          (C_par * (K_mult * d⁻¹ * ε)) * A_r1 + C_step * d⁻¹ ^ 2 by
        rw [show ε⁻¹ = 8 * C_par * K_mult * d⁻¹ from inv_inv _]; dsimp [C_step]; ring,
        hε_cancel] at hmul
      exact hmul
    exact hnorm_u_le_w.trans hw_bound
  let a : ℕ → ℝ := fun k ↦
    TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - τ / (2 : ℝ) ^ k)
      (fun p ↦ u (timeShift (τ / (2 : ℝ) ^ k) p))
  have ha_step : ∀ k : ℕ, a k ≤ (1 / 8 : ℝ) * a (k + 1) +
      (4 * C_step * (min 1 τ)⁻¹ ^ 2) * (4 : ℝ) ^ k := fun k ↦ by
    have ht_lt : τ / (2 : ℝ) ^ (k + 1) < τ / (2 : ℝ) ^ k := by
      rw [pow_succ, ← div_div]; exact half_lt_self (div_pos hτ.1 (by positivity))
    have hstep_k := hsingle (τ / (2 : ℝ) ^ (k + 1)) (τ / (2 : ℝ) ^ k)
      (div_pos hτ.1 (by positivity)) ht_lt
      ((div_le_self hτ.1.le (one_le_pow₀ (by norm_num))).trans_lt hτ.2)
    have hmin_ge : min 1 τ / (2 : ℝ) ^ (k + 1) ≤ min 1 (τ / (2 : ℝ) ^ (k + 1)) :=
      le_min ((div_le_self (le_min zero_le_one hτ.1.le) (one_le_pow₀ (by norm_num))).trans
        (min_le_left _ _)) (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
    have hinv_le : (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ≤ (min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1) :=
      (inv_anti₀ (div_pos (lt_min zero_lt_one hτ.1) (by positivity)) hmin_ge).trans_eq
        (by rw [inv_div]; ring)
    have hpow4 : ((min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1)) ^ 2 = (min 1 τ)⁻¹ ^ 2 * (4 * (4 : ℝ) ^ k) := by
      rw [mul_pow, show ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k by
        rw [pow_succ 2 k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring]
    have hsq_le : (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ^ 2 ≤ (min 1 τ)⁻¹ ^ 2 * (4 * (4 : ℝ) ^ k) :=
      (pow_le_pow_left₀ (inv_nonneg.mpr (le_min zero_le_one
        (div_nonneg hτ.1.le (by positivity)))) hinv_le 2).trans_eq hpow4
    have hmul_le := mul_le_mul_of_nonneg_left hsq_le hCstep_nn
    rw [show τ / (2 : ℝ) ^ k - τ / (2 : ℝ) ^ (k + 1) = τ / (2 : ℝ) ^ (k + 1) by
      rw [pow_succ]; ring] at hstep_k
    linarith
  set B_dyad : ℝ := 4 * C_step * (min 1 τ)⁻¹ ^ 2
  set M_u : ℝ := TauCeti.PDE.parabolicC21HolderNorm δ' Ω T u
  have ha0 : a 0 = TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T - τ)
      (fun p ↦ u (timeShift τ p)) := by dsimp [a]; rw [pow_zero, div_one]
  rw [← ha0, show 8 * C_step * (min 1 τ)⁻¹ ^ 2 = 2 * B_dyad by dsimp [B_dyad]; ring]
  have hbound_K : ∀ K : ℕ, a 0 ≤ (1 / 8 : ℝ) ^ K * M_u + 2 * B_dyad := fun K ↦ by
    have ha_le : a K ≤ M_u := TauCeti.PDE.parabolicC21HolderNorm_timeShift_le hu
      ⟨div_pos hτ.1 (by positivity),
        (div_le_self hτ.1.le (one_le_pow₀ (by norm_num))).trans_lt hτ.2⟩
    have h1 := geom_absorb_sl ha_step K
    have h2 := mul_le_mul_of_nonneg_left ha_le (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ K)
    have h3 : 2 * B_dyad * (1 - (1 / 2 : ℝ) ^ K) ≤ 2 * B_dyad := by
      have : 0 ≤ B_dyad := by positivity
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      nlinarith
    linarith
  have htend : Tendsto (fun K : ℕ ↦ (1 / 8 : ℝ) ^ K * M_u + 2 * B_dyad) atTop
      (𝓝 (0 * M_u + 2 * B_dyad)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M_u).add
      tendsto_const_nhds
  rw [zero_mul, zero_add] at htend; exact ge_of_tendsto htend (Eventually.of_forall hbound_K)

/-- Global-in-time existence with interior parabolic Schauder regularity
(`MemParabolicInteriorC21Holder δ'`) for semilinear parabolic homogeneous Neumann problems on
`IsSmoothNeumannDomain θ D` with arbitrary continuous initial data `u₀ ∈ C⁰(closure Ω)`. -/
theorem semilinearParabolicNeumann_exists_of_isSmoothNeumannDomain {n : ℕ} {θ δ T : ℝ}
    {D : GaussGreenBundle n} (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D)
    (hδ₀ : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb : ∃ Mb : ℝ, (∀ x ∈ closure D.interiorSet, ‖b x‖ ≤ Mb) ∧
      (∀ x ∈ closure D.interiorSet, ∀ y ∈ closure D.interiorSet,
        ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ δ))
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧
      ∀ x ∈ closure D.interiorSet, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x ∈ closure D.interiorSet, ∀ y ∈ closure D.interiorSet,
        ∀ r₁ ∈ Icc (-R) R, ∀ r₂ ∈ Icc (-R) R,
          |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ δ + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : ContinuousOn u₀ (closure D.interiorSet)) :
    let δ' := min (δ / 2) (1 / 4)
    ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      TauCeti.PDE.MemParabolicInteriorC21Holder δ' D.interiorSet T u ∧
        TauCeti.PDE.IsClassicalParabolicNeumannSolution D T (fun p ↦ b p.space) (fun _ ↦ 0)
          (fun p ↦ F p.space (u p)) u₀ u := by
  classical
  intro δ'; set Ω := D.interiorSet; set T₁ : ℝ := T + 1
  have hT₁ : 0 < T₁ := by dsimp [T₁]; linarith
  have hTT₁ : T ≤ T₁ := by dsimp [T₁]; linarith
  have hδ₁ : δ < 1 := hδθ.trans_lt hD.theta_lt_one
  have hδ'₀ : 0 < δ' := lt_min (half_pos hδ₀) (by norm_num)
  have hδ'δ : δ' ≤ δ := (min_le_left _ _).trans (half_le_self hδ₀.le)
  have hδ'ltθ : δ' < θ := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hδ₀) hδθ)
  have hδ'half : δ' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'₁ : δ' < 1 := hδ'half.trans (by norm_num)
  have hDδ' : TauCeti.PDE.IsSmoothNeumannDomain δ' D := hD.mono_exponent hδ'₀ hδ'ltθ.le
  obtain ⟨R_dom, _, hΩ_R⟩ := hD.isBounded.closure.exists_pos_norm_le
  obtain ⟨Mb0, hb_bd0, hb_hol0⟩ := hb
  set M_b : ℝ := max Mb0 0; have hMb_nn : 0 ≤ M_b := le_max_right _ _
  have hb_bd : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T₁, ‖b (ofCoords x t).space‖ ≤ M_b := fun x hx _ _ ↦ by
    rw [space_ofCoords]; exact (hb_bd0 x (subset_closure hx)).trans (le_max_left Mb0 0)
  have hbc := isHolderRegularParabolicCoeffs_spatial hδ'₀ hδ'δ hδ₁ hT₁ hD.isBounded
    ⟨Mb0, hb_bd0, hb_hol0⟩
  set M₀ : ℝ := TauCeti.PDE.spatialC0Norm Ω u₀
  have hM₀_nn : 0 ≤ M₀ := TauCeti.PDE.spatialC0Norm_nonneg Ω u₀
  obtain ⟨MF, hMF_nn, hF_lin_bd⟩ := hF_lin
  set R₀ : ℝ := (M₀ + 1) * Real.exp ((2 * MF + 1) * T₁); have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨KR, hKR_nn, hF_reg_bd⟩ := hF_reg R₀ hR₀_pos
  obtain ⟨u₀_raw, hu₀_raw_c2, hu₀_raw_compat, hu₀_raw_ceil, hu₀_raw_conv⟩ :=
    TauCeti.PDE.exists_neumann_compatible_c2Holder_approx_of_continuousOn hD hδ'₀ hδ'ltθ hu₀
  have hidx_ex : ∀ m : ℕ, ∃ idx : ℕ, ∀ x ∈ closure Ω, |u₀_raw idx x - u₀ x| < ((m : ℝ) + 1)⁻¹ :=
    fun m ↦ by obtain ⟨N, hN⟩ := hu₀_raw_conv (((m : ℝ) + 1)⁻¹) (by positivity)
               exact ⟨N, hN N le_rfl⟩
  choose idx_m hu₀_err using hidx_ex
  let u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m ↦ u₀_raw (idx_m m)
  have hcompat_ex : ∀ m : ℕ, ∃ u_m : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      TauCeti.PDE.MemParabolicC21Holder δ' Ω T₁ u_m ∧
        TauCeti.PDE.IsClassicalParabolicNeumannSolution D T₁ (fun p ↦ b p.space) (fun _ ↦ 0)
          (fun p ↦ F p.space (u_m p)) (u₀_seq m) u_m := fun m ↦
    semilinearParabolicNeumann_exists_of_compatible hD hδ₀ hδθ hT₁ ⟨Mb0, hb_bd0, hb_hol0⟩
      ⟨MF, hMF_nn, hF_lin_bd⟩ hF_reg (hu₀_raw_c2 (idx_m m)) (hu₀_raw_compat (idx_m m))
  choose u_seq hu_seq_c21 hu_seq_sol using hcompat_ex
  have hu_seq_sup : ∀ m : ℕ, ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁),
      |u_seq m p| ≤ R₀ := fun m p hp ↦
    abs_le_exp_of_parabolic_semilinear_growth hD (hu_seq_sol m) hMb_nn hM₀_nn hMF_nn hb_bd
      (hu₀_raw_ceil (idx_m m)) (fun x hx t _ ↦ by
        rw [space_ofCoords]; exact hF_lin_bd x (subset_closure hx) _) p hp
  set C_lip_exp : ℝ := Real.exp ((2 * KR + 1) * T₁)
  have hClip_exp_pos : 0 < C_lip_exp := Real.exp_pos _
  have hu_seq_cauchy : ∀ m k : ℕ, ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁),
      |u_seq m p - u_seq k p| ≤ C_lip_exp * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) := fun m k p hp ↦ by
    have hbd := abs_le_exp_sub_of_parabolic_lipschitz hD (hu_seq_sol m) (hu_seq_sol k) hMb_nn
      (M₀ := ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) (by positivity) hKR_nn hb_bd
      (fun x hx ↦ by
        have htri := abs_sub_le (u₀_seq m x) (u₀ x) (u₀_seq k x)
        rw [abs_sub_comm (u₀ x) (u₀_seq k x)] at htri
        linarith [(hu₀_err m x hx).le, (hu₀_err k x hx).le])
      (fun x hx t ht ↦ by
        have hp_xt := ofCoords_mem_closure_parabolicCylinder hT₁ (subset_closure hx) ⟨ht.1.le, ht.2⟩
        have hreg := hF_reg_bd x (subset_closure hx) x (subset_closure hx)
          (u_seq m (ofCoords x t)) (abs_le.mp (hu_seq_sup m _ hp_xt))
          (u_seq k (ofCoords x t)) (abs_le.mp (hu_seq_sup k _ hp_xt))
        rw [sub_self, norm_zero, Real.zero_rpow hδ₀.ne', zero_add] at hreg
        simpa only [space_ofCoords] using hreg) p hp
    simpa only [C_lip_exp, mul_comm] using hbd
  have hu_seq_conv : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁),
      ∃ L : ℝ, Tendsto (fun m ↦ u_seq m p) atTop (𝓝 L) := fun p hp ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_mul_inv_lt hClip_exp_pos (half_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hu_seq_cauchy m k p hp).trans_lt (by rw [mul_add]; linarith [hN m hm, hN k hk])
  let u_lim : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ if hp : p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁) then
      Classical.choose (hu_seq_conv p hp) else 0
  have hu_lim_tendsto : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁),
      Tendsto (fun m ↦ u_seq m p) atTop (𝓝 (u_lim p)) := fun p hp ↦ by
    dsimp only [u_lim]; rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact Classical.choose_spec (hu_seq_conv p hp)
  have hu_lim_err : ∀ m : ℕ, ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁),
      |u_seq m p - u_lim p| ≤ C_lip_exp * ((m : ℝ) + 1)⁻¹ := fun m p hp ↦ by
    have ht_rhs : Tendsto (fun k : ℕ ↦ C_lip_exp * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (C_lip_exp * ((m : ℝ) + 1)⁻¹)) := by
      simpa only [add_zero, one_div] using Tendsto.const_mul C_lip_exp
        (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hu_lim_tendsto p hp)).abs ht_rhs
      (Eventually.of_forall fun k ↦ hu_seq_cauchy m k p hp)
  have hu_lim_sup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁), |u_lim p| ≤ R₀ :=
    fun p hp ↦
      le_of_tendsto (hu_lim_tendsto p hp).abs (Eventually.of_forall fun m ↦ hu_seq_sup m p hp)
  have hu_lim_cont : ContinuousOn u_lim (closure (TauCeti.PDE.parabolicCylinder Ω T₁)) := by
    rw [Metric.continuousOn_iff]; intro p hp ε hε
    obtain ⟨m, hm_err⟩ := exists_nat_mul_inv_lt hClip_exp_pos (by positivity : 0 < ε / 3)
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousOn_iff.mp
      (TauCeti.PDE.memParabolicC21Holder_iff.mp (hu_seq_c21 m)).2.2.2.2.2.1 p hp (ε / 3)
        (by positivity)
    refine ⟨δ_c, hδ_c_pos, fun q hq hdist ↦ ?_⟩
    have h2 : |u_seq m q - u_seq m p| < ε / 3 := by simpa only [Real.dist_eq] using hδ_c q hq hdist
    have htri := (abs_sub_le (u_lim q) (u_seq m q) (u_lim p)).trans
      (add_le_add le_rfl (abs_sub_le (u_seq m q) (u_seq m p) (u_lim p)))
    rw [Real.dist_eq]; rw [abs_sub_comm (u_lim q) (u_seq m q)] at htri
    linarith [hu_lim_err m q hq, hu_lim_err m p hp, hm_err m le_rfl]
  have hu_lim_ic : ∀ x ∈ closure Ω, u_lim (ofCoords x 0) = u₀ x := fun x hx ↦ by
    have ht2 : Tendsto (fun m ↦ u_seq m (ofCoords x 0)) atTop (𝓝 (u₀ x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_mul_inv_lt one_pos hε
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, (TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp
        (hu_seq_sol m)).2.2.2.2.2.2 x hx]
      exact (hu₀_err m x hx).trans (by simpa using hN m hm)
    exact tendsto_nhds_unique
      (hu_lim_tendsto _ (ofCoords_mem_closure_parabolicCylinder hT₁ hx ⟨le_rfl, hT₁.le⟩)) ht2
  obtain ⟨B_boot, _, hboot_unif⟩ := semilinear_interior_c21_uniform_bound hD hδ'₀ hδ'δ hδ'ltθ.le
    hδ'half hδ₁ hT₁ hΩ_R hbc hMb_nn hb_bd hR₀_pos hMF_nn hKR_nn hF_lin_bd hF_reg_bd
  obtain ⟨C_lip, _, hlip_dom⟩ :=
    TauCeti.PDE.exists_spatial_lipschitz_const_of_isSmoothNeumannDomain hD
  have hu_lim_shift_holder : ∀ r ∈ Ioo (0 : ℝ) T₁,
      TauCeti.PDE.MemParabolicHolder δ' Ω (T₁ - r) (fun p ↦ u_lim (timeShift r p)) := fun r hr ↦ by
    have hT₁r : 0 < T₁ - r := sub_pos.mpr hr.2
    set B_r : ℝ := B_boot * (min 1 r)⁻¹ ^ 2
    have hm_c21_le : ∀ m : ℕ, TauCeti.PDE.parabolicC21HolderNorm δ' Ω (T₁ - r)
        (fun p ↦ u_seq m (timeShift r p)) ≤ B_r :=
      fun m ↦ hboot_unif (hu_seq_c21 m) (hu_seq_sol m) (hu_seq_sup m) r hr
    have hmem_sh : ∀ {z} {t : ℝ}, z ∈ closure Ω → t ∈ Icc (0 : ℝ) (T₁ - r) →
        timeShift r (ofCoords z t) ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁) :=
      fun hz ht ↦ timeShift_mem_closure_parabolicCylinder hT₁ hr.1.le
        (ofCoords_mem_closure_parabolicCylinder hT₁r hz ht) hT₁r
    have hsp_lim : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (T₁ - r),
        |u_lim (timeShift r (ofCoords x t)) - u_lim (timeShift r (ofCoords y t))| ≤
          (C_lip * (R₀ + (n : ℝ) * B_r)) * ‖x - y‖ := fun x hx y hy t ht ↦ by
      refine le_of_tendsto
        (((hu_lim_tendsto _ (hmem_sh hx ht)).sub (hu_lim_tendsto _ (hmem_sh hy ht))).abs)
        (Eventually.of_forall fun m ↦ ?_)
      have hsh_c21 := (TauCeti.PDE.memParabolicInteriorC21Holder_iff.mp
        (hu_seq_c21 m).memParabolicInteriorC21Holder).2.2.2 r hr
      exact hlip_dom (((TauCeti.PDE.memParabolicC21Holder_iff.mp hsh_c21).2.2.2.1 t ht).of_le
        (by norm_num)) hR₀_pos.le (by positivity) (fun z hz ↦ hu_seq_sup m _ (hmem_sh hz ht))
        (fun z hz ↦ (TauCeti.PDE.gradient_norm_le_of_memParabolicC21Holder hsh_c21 z hz t ht).trans
          (mul_le_mul_of_nonneg_left (hm_c21_le m) (Nat.cast_nonneg n))) x hx y hy
    have htm_lim : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (T₁ - r), ∀ s ∈ Icc (0 : ℝ) (T₁ - r),
        |u_lim (timeShift r (ofCoords x t)) - u_lim (timeShift r (ofCoords x s))| ≤
          B_r * |t - s| := fun x hx t ht s hs ↦ by
      refine le_of_tendsto
        (((hu_lim_tendsto _ (hmem_sh hx ht)).sub (hu_lim_tendsto _ (hmem_sh hx hs))).abs)
        (Eventually.of_forall fun m ↦ ?_)
      have hsh_c21 := (TauCeti.PDE.memParabolicInteriorC21Holder_iff.mp
        (hu_seq_c21 m).memParabolicInteriorC21Holder).2.2.2 r hr
      exact (TauCeti.PDE.time_lipschitz_of_memParabolicC21Holder hsh_c21 x hx t ht s hs).trans
        (mul_le_mul_of_nonneg_right (hm_c21_le m) (abs_nonneg _))
    exact (TauCeti.PDE.memParabolicHolder_of_lipschitz_slices hδ'₀ hδ'₁ hT₁r hΩ_R hR₀_pos.le
      (by positivity) (by positivity)
      (fun x hx t ht ↦ hu_lim_sup (timeShift r (ofCoords x t)) (hmem_sh hx ht))
      hsp_lim htm_lim).1
  obtain ⟨_, _, hsolve_δ'⟩ := TauCeti.PDE.parabolic_neumann_schauder_same_exponent
    (α := (⟨δ', hδ'₀.le⟩ : ℝ≥0)) (NNReal.coe_lt_coe.mp hδ'₀) (NNReal.coe_lt_coe.mp hδ'₁)
    hT₁ hDδ' hbc
  obtain ⟨L₁, L₂, hL₁, hL₂, hcut_bds⟩ := TauCeti.PDE.exists_timeCutoff_deriv_bounds
  obtain ⟨hzero_c2, hzero_compat, _⟩ := zero_spatialC2Holder_compat_sl hD hδ'₀ hδ'₁
  set f_lim : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ F p.space (u_lim p)
  have hf_lim_cont : ContinuousOn f_lim (closure (TauCeti.PDE.parabolicCylinder Ω T₁)) := by
    rw [Metric.continuousOn_iff]; intro p hp ε hε
    obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.continuousOn_iff.mp hu_lim_cont p hp
      (ε / (2 * (KR + 1))) (by positivity)
    set δ_x := (ε / (2 * (KR + 1))) ^ (1 / δ)
    refine ⟨min δ_u δ_x, lt_min hδu_pos (by positivity), fun q hq hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hreg := hF_reg_bd q.space ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT₁).mp hq).1
      p.space ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT₁).mp hp).1 _
      (abs_le.mp (hu_lim_sup q hq)) _ (abs_le.mp (hu_lim_sup p hp))
    have hsp_rpow : ‖q.space - p.space‖ ^ δ < ε / (2 * (KR + 1)) := by
      rcases eq_or_lt_of_le (norm_nonneg (q.space - p.space)) with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow hδ₀.ne']; positivity
      · have hsp_le : ‖q.space - p.space‖ ≤ dist q p := by
          rw [ParabolicSpaceTime.dist_eq,
            dist_eq_norm]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        have hpow_eq : δ_x ^ δ = ε / (2 * (KR + 1)) := by
          dsimp [δ_x]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ₀.ne',
            Real.rpow_one]
        exact (Real.rpow_lt_rpow hd_pos.le (hsp_le.trans_lt (hdist.trans_le (min_le_right _ _)))
          hδ₀).trans_eq hpow_eq
    have hu_lt : |u_lim q - u_lim p| < ε / (2 * (KR + 1)) := by
      simpa only [Real.dist_eq] using hδu q hq (hdist.trans_le (min_le_left _ _))
    have hdiv_eq : ε / (2 * (KR + 1)) + ε / (2 * (KR + 1)) = ε / (KR + 1) := by
      field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left (by linarith [add_lt_add hsp_rpow hu_lt, hdiv_eq] :
      ‖q.space - p.space‖ ^ δ + |u_lim q - u_lim p| ≤ ε / (KR + 1)) hKR_nn
    have hlt2 : KR * (ε / (KR + 1)) < (KR + 1) * (ε / (KR + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
    exact hreg.trans_lt (hmul.trans_lt (hlt2.trans_eq (by field_simp [(by linarith : KR + 1 ≠ 0)])))
  have hf_lim_sup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁), |f_lim p| ≤ MF * (1 + R₀) :=
    fun p hp ↦ (hF_lin_bd _ ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT₁).mp hp).1 _).trans
      (mul_le_mul_of_nonneg_left (by linarith [hu_lim_sup p hp]) hMF_nn)
  have hcutoff_upgrade : ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < T₁ → r₂ - r₁ ≤ 1 →
      ∃ W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
        TauCeti.PDE.MemParabolicC21Holder δ' Ω T₁ W ∧
          TauCeti.PDE.IsClassicalParabolicNeumannSolution D T₁ (fun p ↦ b p.space) (fun _ ↦ 0)
            (fun p ↦ TauCeti.PDE.timeCutoff r₁ r₂ p.time * f_lim p +
              deriv (TauCeti.PDE.timeCutoff r₁ r₂) p.time * u_lim p) (fun _ ↦ 0) W ∧
          ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁),
            W p = TauCeti.PDE.timeCutoff r₁ r₂ p.time * u_lim p := by
    intro r₁ r₂ hr₁_pos hr₁₂ hr₂_lt hd_le1
    set η := TauCeti.PDE.timeCutoff r₁ r₂; obtain ⟨hd1, _, hlip1, hlip2⟩ := hcut_bds hr₁₂
    have hT₁r₁ : 0 < T₁ - r₁ := sub_pos.mpr (hr₁₂.trans hr₂_lt)
    have hu_sh := hu_lim_shift_holder r₁ ⟨hr₁_pos, hr₁₂.trans hr₂_lt⟩
    have hf_lim_sh : TauCeti.PDE.MemParabolicHolder δ' Ω (T₁ - r₁)
        (fun p ↦ f_lim (timeShift r₁ p)) :=
      (memParabolicHolder_congr_eqOn (g₂ := fun p ↦ f_lim (timeShift r₁ p)) (fun p hp ↦ by
        have hp_sh := timeShift_mem_closure_parabolicCylinder hT₁ hr₁_pos.le hp hT₁r₁
        dsimp only [f_lim]; rw [space_timeShift, truncClamp_eq_self (hu_lim_sup _ hp_sh)])
        (memParabolicHolder_comp_trunc_of_reg hδ'₀ hδ'δ hδ₁ hT₁r₁ hΩ_R hMF_nn hR₀_pos.le hKR_nn
          hF_lin_bd hF_reg_bd hu_sh).1).1
    have hηf := parabolicHolderNorm_mul_timeCutoff_of_shift_le hδ'₀ hδ'₁ hr₁_pos hr₁₂ hr₂_lt hL₁
      hlip1 (by positivity) hf_lim_cont hf_lim_sup hf_lim_sh
    have hη'u := TauCeti.PDE.parabolicHolderNorm_deriv_timeCutoff_mul_le hδ'₀ hδ'₁ hr₁_pos
      hr₁₂ hr₂_lt hd_le1 hL₁ hL₂ hd1 hlip2 hR₀_pos.le hu_lim_cont hu_lim_sup hu_sh
    set g_cut : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ η p.time * f_lim p + deriv η p.time * u_lim p
    obtain ⟨hg_mem, _⟩ := TauCeti.PDE.memParabolicHolder_add hηf.1 hη'u.1
    obtain ⟨W, hW_c21, hW_sol, _⟩ := hsolve_δ' g_cut (fun _ ↦ 0) hg_mem hzero_c2 hzero_compat
    refine ⟨W, hW_c21, hW_sol, fun p hp ↦ ?_⟩
    set C_diff := Real.exp T₁ * ((KR + L₁ * (r₂ - r₁)⁻¹) * C_lip_exp)
    have hm_diff : ∀ m : ℕ, |W p - η p.time * u_seq m p| ≤ C_diff * ((m : ℝ) + 1)⁻¹ := fun m ↦ by
      have hv_m := TauCeti.PDE.isClassicalParabolicNeumannSolution_mul_timeCutoff hr₁_pos hr₁₂
        (hu_seq_sol m)
      have hbd := TauCeti.PDE.abs_le_of_isClassicalParabolicNeumannSolution hD (hW_sol.sub hv_m)
        hMb_nn le_rfl (M₀ := 0) (M_f := (KR + L₁ * (r₂ - r₁)⁻¹) * C_lip_exp * ((m : ℝ) + 1)⁻¹)
        le_rfl (by positivity) hb_bd (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun x hx t ht ↦ by
          have hxt := ofCoords_mem_closure_parabolicCylinder hT₁ (subset_closure hx) ⟨ht.1.le, ht.2⟩
          have hreg := hF_reg_bd x (subset_closure hx) x (subset_closure hx)
            (u_lim (ofCoords x t)) (abs_le.mp (hu_lim_sup _ hxt))
            (u_seq m (ofCoords x t)) (abs_le.mp (hu_seq_sup m _ hxt))
          rw [sub_self, norm_zero, Real.zero_rpow hδ₀.ne', zero_add] at hreg
          have herr := hu_lim_err m _ hxt; rw [abs_sub_comm] at herr
          rw [time_ofCoords, show g_cut (ofCoords x t) - (η t * F (ofCoords x t).space
              (u_seq m (ofCoords x t)) + deriv η t * u_seq m (ofCoords x t)) =
              η t * (F x (u_lim (ofCoords x t)) - F x (u_seq m (ofCoords x t))) +
                deriv η t * (u_lim (ofCoords x t) - u_seq m (ofCoords x t)) by
            simp only [g_cut, f_lim, space_ofCoords, time_ofCoords]; ring]
          have h1 := mul_le_mul (TauCeti.PDE.abs_timeCutoff_le_one r₁ r₂ t)
            (hreg.trans (mul_le_mul_of_nonneg_left herr hKR_nn)) (abs_nonneg _) zero_le_one
          have h2 := mul_le_mul (hd1 t) herr (abs_nonneg _)
            (mul_nonneg (by linarith) (inv_nonneg.mpr (sub_pos.mpr hr₁₂).le))
          have htri := (abs_add_le (η t * (F x (u_lim (ofCoords x t)) -
            F x (u_seq m (ofCoords x t))))
            (deriv η t * (u_lim (ofCoords x t) - u_seq m (ofCoords x t)))).trans
            (by rw [abs_mul, abs_mul])
          linarith) p hp
      simpa only [C_diff, zero_add, one_mul, mul_assoc] using hbd
    have ht_rhs : Tendsto (fun m : ℕ ↦ C_diff * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, one_div] using
        Tendsto.const_mul C_diff (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub ((hu_lim_tendsto p hp).const_mul (η p.time))).abs ht_rhs
      (Eventually.of_forall hm_diff)))
  let r_dyad : ℕ → ℝ := fun k ↦ T / (2 : ℝ) ^ (k + 3)
  let d_dyad : ℕ → ℝ := fun k ↦ min 1 (r_dyad k / 2)
  have hr_dyad_pos : ∀ k : ℕ, 0 < r_dyad k := fun k ↦ div_pos hT (by positivity)
  have hW_dyad_ex : ∀ k : ℕ, ∃ W_k : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      TauCeti.PDE.MemParabolicC21Holder δ' Ω T₁ W_k ∧
        TauCeti.PDE.IsClassicalParabolicNeumannSolution D T₁ (fun p ↦ b p.space) (fun _ ↦ 0)
          (fun p ↦ TauCeti.PDE.timeCutoff (r_dyad k - d_dyad k) (r_dyad k) p.time * f_lim p +
            deriv (TauCeti.PDE.timeCutoff (r_dyad k - d_dyad k) (r_dyad k)) p.time * u_lim p)
          (fun _ ↦ 0) W_k ∧
        (∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T₁),
          W_k p = TauCeti.PDE.timeCutoff (r_dyad k - d_dyad k) (r_dyad k) p.time * u_lim p) :=
    fun k ↦ by
      have : d_dyad k ≤ r_dyad k / 2 := min_le_right _ _
      have : 0 < d_dyad k := lt_min zero_lt_one (half_pos (hr_dyad_pos k))
      exact hcutoff_upgrade _ _ (by linarith [hr_dyad_pos k]) (by linarith)
        ((div_le_self hT.le (one_le_pow₀ (by norm_num))).trans_lt (by dsimp [T₁]; linarith))
        (by rw [sub_sub_cancel]; exact min_le_left 1 _)
  choose W_dyad hW_dyad_c21 _ hW_dyad_id using hW_dyad_ex
  let ψ_part : ℕ → ℝ → ℝ :=
    fun k ↦ TauCeti.PDE.timeCutoff (T / (2 : ℝ) ^ (k + 2)) (T / (2 : ℝ) ^ (k + 1))
  let φ_part : ℕ → ℝ → ℝ := fun k t ↦
    if k = 0 then ψ_part 0 t else ψ_part k t - ψ_part (k - 1) t
  have hψ_lt : ∀ k : ℕ, T / (2 : ℝ) ^ (k + 2) < T / (2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ, ← div_div]
    exact half_lt_self (div_pos hT (by positivity))
  have hφ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (φ_part k) := fun k ↦ by
    rcases k with _ | m
    · simpa [φ_part, ψ_part] using TauCeti.PDE.contDiff_timeCutoff _ _
    · simpa [φ_part, ψ_part] using
        (TauCeti.PDE.contDiff_timeCutoff _ _).sub (TauCeti.PDE.contDiff_timeCutoff _ _)
  have hφ_zero_near0 : ∀ k : ℕ, ∀ t ≤ T / (2 : ℝ) ^ (k + 2), φ_part k t = 0 := fun k t ht ↦ by
    rcases k with _ | m
    · simp only [φ_part, ↓reduceIte, ψ_part]; exact TauCeti.PDE.timeCutoff_of_le (hψ_lt 0) ht
    · simp only [φ_part, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ψ_part]
      rw [TauCeti.PDE.timeCutoff_of_le (hψ_lt (m + 1)) ht,
        TauCeti.PDE.timeCutoff_of_le (hψ_lt m) (ht.trans (hψ_lt (m + 1)).le), sub_self]
  have hφ_zero_large_k : ∀ {k : ℕ} {t : ℝ}, k ≠ 0 → T / (2 : ℝ) ^ k ≤ t → φ_part k t = 0 :=
    fun {k t} hk0 ht ↦ by
      rcases k with _ | m
      · exact (hk0 rfl).elim
      · simp only [φ_part, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, ψ_part]
        rw [TauCeti.PDE.timeCutoff_of_ge (hψ_lt (m + 1)) ((hψ_lt m).le.trans ht),
          TauCeti.PDE.timeCutoff_of_ge (hψ_lt m) ht, sub_self]
  have hφ_sum_range : ∀ (K : ℕ) (t : ℝ), ∑ k ∈ Finset.range (K + 1), φ_part k t = ψ_part K t := by
    intro K t; induction K with | zero => simp [φ_part] | succ m ih =>
      rw [Finset.sum_range_succ, ih]; simp [φ_part]
  let u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦
    if p.time ≤ 0 then u₀ p.space else ∑' k : ℕ, φ_part k p.time * W_dyad k p
  have hu_eq_fin_sum : ∀ (K : ℕ) (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))),
      T / (2 : ℝ) ^ (K + 1) ≤ p.time →
      u p = ∑ k ∈ Finset.range (K + 1), φ_part k p.time * W_dyad k p := fun K p hp_ge ↦ by
    have hp_pos : 0 < p.time := lt_of_lt_of_le (div_pos hT (by positivity)) hp_ge
    simp only [u, not_le.mpr hp_pos, ↓reduceIte]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [hφ_zero_large_k (by omega) ((div_le_div_of_nonneg_left hT.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hk)).trans hp_ge), zero_mul]
  have hu_eq_ulim : EqOn u u_lim (closure (TauCeti.PDE.parabolicCylinder Ω T₁)) := fun p hp ↦ by
    obtain ⟨hpx, hpt⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT₁).mp hp
    rcases eq_or_lt_of_le hpt.1 with ht0 | ht_pos
    · have hp_eq : p = ofCoords p.space 0 := by ext <;> simp [ht0]
      rw [hp_eq, hu_lim_ic p.space hpx]; simp [u]
    · obtain ⟨K, hK_pow⟩ := pow_unbounded_of_one_lt (T / p.time) (by norm_num : (1 : ℝ) < 2)
      have h_ge : T / (2 : ℝ) ^ (K + 1) ≤ p.time := le_of_lt ((div_lt_iff₀' (by positivity)).mpr
        ((div_lt_iff₀ ht_pos).mp
          (hK_pow.trans (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self K)))))
      rw [hu_eq_fin_sum K p h_ge]
      have hterm_eq : ∀ k ∈ Finset.range (K + 1),
          φ_part k p.time * W_dyad k p = φ_part k p.time * u_lim p := fun k _ ↦ by
        by_cases hle : p.time ≤ T / (2 : ℝ) ^ (k + 2)
        · rw [hφ_zero_near0 k p.time hle, zero_mul, zero_mul]
        · push Not at hle
          have hr_lt_pt : r_dyad k ≤ p.time := le_of_lt (by
            dsimp only [r_dyad]; rw [show k + 3 = (k + 2) + 1 from rfl, pow_succ, ← div_div]
            exact (half_lt_self (div_pos hT (by positivity))).trans hle)
          rw [hW_dyad_id k p hp, TauCeti.PDE.timeCutoff_of_ge
            (sub_lt_self _ (lt_min zero_lt_one (half_pos (hr_dyad_pos k)))) hr_lt_pt, one_mul]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, hφ_sum_range K p.time]
      dsimp only [ψ_part]; rw [TauCeti.PDE.timeCutoff_of_ge (hψ_lt K) h_ge, one_mul]
  have hu_shift_c21 : ∀ τ ∈ Ioo (0 : ℝ) T,
      TauCeti.PDE.MemParabolicC21Holder δ' Ω (T - τ) (fun p ↦ u (timeShift τ p)) := fun τ hτ ↦ by
    obtain ⟨K, hK_pow⟩ := pow_unbounded_of_one_lt (T / (τ / 2)) (by norm_num : (1 : ℝ) < 2)
    have hpow_lt_half : T / (2 : ℝ) ^ (K + 1) < τ / 2 := (div_lt_iff₀' (by positivity)).mpr
      ((div_lt_iff₀ (half_pos hτ.1)).mp (hK_pow.trans (pow_lt_pow_right₀ (by norm_num)
        (Nat.lt_succ_self K))))
    have hUK_c21 := TauCeti.PDE.memParabolicC21Holder_finset_sum_smooth_time hδ'₀ hδ'₁ hT₁ φ_part
      hφ_smooth (fun k ↦ ⟨T / (2 : ℝ) ^ (k + 2), div_pos hT (by positivity), hφ_zero_near0 k⟩)
      W_dyad hW_dyad_c21 (K + 1)
    exact TauCeti.PDE.memParabolicC21Holder_congr_of_eq_on_slab_nhd (half_pos hτ.1)
      (half_lt_self hτ.1) hτ.2 hUK_c21
      (fun p hp_gt _ ↦ hu_eq_fin_sum K p (hpow_lt_half.trans hp_gt).le)
  have hu_int : TauCeti.PDE.MemParabolicInteriorC21Holder δ' Ω T u :=
    TauCeti.PDE.memParabolicInteriorC21Holder_iff.mpr ⟨hδ'₀, hδ'₁, hT, hu_shift_c21⟩
  have hu_sol : TauCeti.PDE.IsClassicalParabolicNeumannSolution D T (fun p ↦ b p.space)
      (fun _ ↦ 0) (fun p ↦ F p.space (u p)) u₀ u := by
    have hsub_QT : closure (TauCeti.PDE.parabolicCylinder Ω T) ⊆
        closure (TauCeti.PDE.parabolicCylinder Ω T₁) := fun p hp ↦ by
      obtain ⟨hpx, hpt⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp
      exact (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT₁).mpr ⟨hpx, ⟨hpt.1, hpt.2.trans hTT₁⟩⟩
    have hWt_local : ∀ t ∈ Ioc (0 : ℝ) T,
        ∃ W_t : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          TauCeti.PDE.MemParabolicC21Holder δ' Ω T₁ W_t ∧
            TauCeti.PDE.IsClassicalParabolicNeumannSolution D T₁ (fun p ↦ b p.space) (fun _ ↦ 0)
              (fun p ↦ TauCeti.PDE.timeCutoff (t / 2 - min 1 (t / 4)) (t / 2) p.time * f_lim p +
                deriv (TauCeti.PDE.timeCutoff (t / 2 - min 1 (t / 4)) (t / 2)) p.time * u_lim p)
              (fun _ ↦ 0) W_t ∧
            TauCeti.PDE.timeCutoff (t / 2 - min 1 (t / 4)) (t / 2) t = 1 ∧
            deriv (TauCeti.PDE.timeCutoff (t / 2 - min 1 (t / 4)) (t / 2)) t = 0 ∧
            (∀ y ∈ closure Ω, ∀ s ∈ Ioo (t / 2) T₁, u (ofCoords y s) = W_t (ofCoords y s)) :=
      fun t ht ↦ by
        have hr₁_lt : t / 2 - min 1 (t / 4) < t / 2 :=
          sub_lt_self _ (lt_min zero_lt_one (by linarith [ht.1]))
        have hr₁_pos : 0 < t / 2 - min 1 (t / 4) := by
          have : min 1 (t / 4) ≤ t / 4 := min_le_right _ _; linarith [ht.1]
        obtain ⟨W_t, hWt_c21, hWt_sol, hWt_id⟩ := hcutoff_upgrade (t / 2 - min 1 (t / 4)) (t / 2)
          hr₁_pos hr₁_lt (by linarith [ht.2, hTT₁])
          (by rw [sub_sub_cancel]; exact min_le_left 1 _)
        refine ⟨W_t, hWt_c21, hWt_sol, TauCeti.PDE.timeCutoff_of_ge hr₁_lt (by linarith [ht.1]),
          TauCeti.PDE.deriv_timeCutoff_of_gt hr₁_lt (by linarith [ht.1]), fun y hy s hs ↦ ?_⟩
        have hys := ofCoords_mem_closure_parabolicCylinder hT₁ hy ⟨by linarith [ht.1, hs.1],
          hs.2.le⟩
        rw [hu_eq_ulim hys, hWt_id _ hys, time_ofCoords,
          TauCeti.PDE.timeCutoff_of_ge hr₁_lt hs.1.le, one_mul]
    have hu_c2_slice : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (fun y ↦ u (ofCoords y t)) := fun t ht ↦ by
      have hc2_sh := (TauCeti.PDE.memParabolicC21Holder_iff.mp
        (hu_shift_c21 (t / 2) ⟨half_pos ht.1, (half_lt_self ht.1).trans_le ht.2⟩)).2.2.2.1
        (t / 2) ⟨(half_pos ht.1).le, by linarith [ht.2]⟩
      rwa [show (fun y ↦ u (ofCoords y t)) = fun y ↦ u (timeShift (t / 2) (ofCoords y (t / 2))) from
        funext fun y ↦ by rw [timeShift_ofCoords, add_halves]]
    rw [TauCeti.PDE.isClassicalParabolicNeumannSolution_iff]
    refine ⟨hT, (hu_lim_cont.mono hsub_QT).congr fun p hp ↦ hu_eq_ulim (hsub_QT hp),
      hu_c2_slice, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
      fun x _ ↦ by simp [u]⟩
    · obtain ⟨W_t, _, hWt_sol, _, _, hW_eq⟩ := hWt_local t ht
      have hev : (fun s ↦ u (ofCoords x s)) =ᶠ[𝓝 t] fun s ↦ W_t (ofCoords x s) := by
        filter_upwards [Ioo_mem_nhds (a := t / 2) (b := T₁) (by linarith [ht.1])
          (by linarith [ht.2, show T < T₁ by dsimp [T₁]; linarith])] with s hs
        exact hW_eq x (subset_closure hx) s hs
      exact ((TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp hWt_sol).2.2.2.1
        x hx t ⟨ht.1, ht.2.trans hTT₁⟩).congr_of_eventuallyEq hev
    · obtain ⟨W_t, _, hWt_sol, hη1, hη'0, hW_eq⟩ := hWt_local t ht
      have ht_Ioo : t ∈ Ioo (t / 2) T₁ := ⟨by linarith [ht.1], by linarith [ht.2, hTT₁]⟩
      have hev_sp : (fun y ↦ u (ofCoords y t)) =ᶠ[𝓝 x] fun y ↦ W_t (ofCoords y t) := by
        filter_upwards [hD.isOpen.mem_nhds hx] with y hy; exact hW_eq y (subset_closure hy) t ht_Ioo
      have hev_tm : (fun s ↦ u (ofCoords x s)) =ᶠ[𝓝 t] fun s ↦ W_t (ofCoords x s) := by
        filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
        exact hW_eq x (subset_closure hx) s hs
      have hdt_eq : TauCeti.PDE.parabolicTimeDeriv u (ofCoords x t) =
          TauCeti.PDE.parabolicTimeDeriv W_t (ofCoords x t) := by
        simp only [TauCeti.PDE.parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
        exact hev_tm.deriv_eq
      have hgrad_eq : TauCeti.PDE.parabolicSpatialGrad u (ofCoords x t) =
          TauCeti.PDE.parabolicSpatialGrad W_t (ofCoords x t) := by
        ext i; simp only [TauCeti.PDE.parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
          TauCeti.PDE.gradient_apply_eq_fderiv, hev_sp.fderiv_eq]
      have hlap_eq : Δ (fun y ↦ u (ofCoords y t)) x = Δ (fun y ↦ W_t (ofCoords y t)) x :=
        (InnerProductSpace.laplacian_congr_nhds hev_sp).eq_of_nhds
      have hxt_mem := ofCoords_mem_closure_parabolicCylinder hT₁ (subset_closure hx)
        ⟨ht.1.le, ht.2.trans hTT₁⟩
      have hpde_W := (TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp
        hWt_sol).2.2.2.2.1 x hx t ⟨ht.1, ht.2.trans hTT₁⟩
      rw [TauCeti.PDE.parabolicNeumannOp_apply, space_ofCoords, time_ofCoords] at hpde_W ⊢
      rw [hdt_eq, hlap_eq, hgrad_eq, hu_eq_ulim hxt_mem]
      simpa only [f_lim, space_ofCoords, time_ofCoords, hη1, hη'0, one_mul, zero_mul,
        add_zero] using hpde_W
    · obtain ⟨W_t, hWt_c21, hWt_sol, _, _, hW_eq⟩ := hWt_local t ht
      have hgrad_eqOn_Ω : EqOn (gradient (fun y ↦ u (ofCoords y t)))
          (gradient (fun y ↦ W_t (ofCoords y t))) Ω := fun z hz ↦ by
        have hev_z : (fun y ↦ u (ofCoords y t)) =ᶠ[𝓝 z] fun y ↦ W_t (ofCoords y t) := by
          filter_upwards [hD.isOpen.mem_nhds hz] with y hy
          exact hW_eq y (subset_closure hy) t ⟨by linarith [ht.1], by linarith [ht.2, hTT₁]⟩
        ext i; simp only [TauCeti.PDE.gradient_apply_eq_fderiv, hev_z.fderiv_eq]
      have hWt_c2_t := (TauCeti.PDE.memParabolicC21Holder_iff.mp hWt_c21).2.2.2.1 t
        ⟨ht.1.le, ht.2.trans hTT₁⟩
      have hgrad_eqOn_cl := hgrad_eqOn_Ω.closure
        (TauCeti.PDE.contDiff_gradient (k := 1) (hu_c2_slice t ht)).continuous
        (TauCeti.PDE.contDiff_gradient (k := 1) hWt_c2_t).continuous
      rw [hgrad_eqOn_cl (hD.boundarySet_eq ▸ hx).1]
      exact (TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp hWt_sol).2.2.2.2.2.1
        x hx t ⟨ht.1, ht.2.trans hTT₁⟩
  exact ⟨u, hu_int, hu_sol⟩

/-- Global semilinear parabolic homogeneous Neumann existence with interior parabolic Schauder
regularity (`MemParabolicInteriorC21Holder δ'`) lifted directly onto any bounded `C^{2,\theta}`
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 < \delta ≤ \theta < 1`) with arbitrary continuous initial datum
`u₀ ∈ C⁰(closure Ω)`. -/
theorem semilinearParabolicNeumann_exists_ckHolder {n : ℕ} {θ δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 θ Ω)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ₀ : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb : ∃ Mb : ℝ, (∀ x ∈ closure Ω, ‖b x‖ ≤ Mb) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ δ))
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ r₁ ∈ Icc (-R) R, ∀ r₂ ∈ Icc (-R) R,
        |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ δ + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω)) :
    let δ' := min (δ / 2) (1 / 4)
    ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      TauCeti.PDE.MemParabolicInteriorC21Holder δ' Ω T u ∧
        TauCeti.PDE.IsClassicalParabolicNeumannSolution (ckHolderGaussGreenBundle hΩ) T
          (fun p ↦ b p.space) (fun _ ↦ 0) (fun p ↦ F p.space (u p)) u₀ u := by
  have hD := isSmoothNeumannDomain_ckHolderGaussGreenBundle hθ₀ hθ₁ hΩ
  obtain ⟨u, hu_int, hu_sol⟩ := semilinearParabolicNeumann_exists_of_isSmoothNeumannDomain hD hδ₀
    hδθ hT (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hb)
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hF_lin)
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hF_reg)
    (by simpa only [ckHolderGaussGreenBundle_interiorSet] using hu₀)
  exact ⟨u, by simpa only [ckHolderGaussGreenBundle_interiorSet] using hu_int, hu_sol⟩

/- Non-degenerate three-dimensional unit-ball witness for
`PaperLib.Analysis.PDE.SchauderLayerFoundation.semilinearParabolicNeumann_exists_ckHolder` with
bounded smooth
nonlinear reaction `F(x, r) = -r + Real.sin r` and non-Neumann-compatible initial datum
`u₀(x) = x 0` (`⟪∇u₀(e₀), ν(e₀)⟫ = 1 ≠ 0`). -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ r ↦ -r + Real.sin r
    let u₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
    ∃ hB : TauCeti.PDE.IsBoundedCkHolderDomain 2 (1 / 2 : ℝ) B,
      ⟪gradient u₀ (EuclideanSpace.single 0 1),
          (ckHolderGaussGreenBundle hB).outwardNormal (EuclideanSpace.single 0 1)⟫_ℝ ≠ 0 ∧
        ∀ T : ℝ, 0 < T →
          ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 3)) → ℝ,
            TauCeti.PDE.MemParabolicInteriorC21Holder (1 / 4) B T u ∧
              TauCeti.PDE.IsClassicalParabolicNeumannSolution (ckHolderGaussGreenBundle hB) T
                (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ F p.space (u p)) u₀ u := by
  intro B F u₀
  have hB := TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 3) (k := 2) (γ := 1 / 2)
    (by omega) (by omega) (by norm_num) (by norm_num) one_pos (0 : EuclideanSpace ℝ (Fin 3))
  refine ⟨hB, ?_, fun T hT ↦ ?_⟩
  · set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₀_fr : e₀ ∈ frontier B := by
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; simp [e₀]
    have hgrad : gradient u₀ e₀ = e₀ := by
      ext j; rw [TauCeti.PDE.gradient_apply_eq_fderiv,
        show fderiv ℝ u₀ e₀ = fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) e₀ from rfl,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.fderiv]
      simp [e₀, PiLp.single_apply, eq_comm]
    have hν : (ckHolderGaussGreenBundle hB).outwardNormal e₀ = e₀ := by
      rw [ckHolderGaussGreenBundle_outwardNormal,
        TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 one_pos he₀_fr]
      simp [e₀]
    rw [hgrad, hν, real_inner_self_eq_norm_sq]; simp [e₀]
  · have hlin : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x ∈ closure B, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|) :=
      ⟨1, zero_le_one, fun _ _ r ↦ by
        dsimp [F]; rw [one_mul]; linarith [abs_add_le (-r) (Real.sin r), abs_neg r,
          Real.abs_sin_le_one r]⟩
    have hreg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
        ∀ x ∈ closure B, ∀ y ∈ closure B, ∀ r₁ ∈ Icc (-R) R, ∀ r₂ ∈ Icc (-R) R,
          |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ (1 / 2 : ℝ) + |r₁ - r₂|) := fun _ _ ↦
      ⟨2, by positivity, fun x _ y _ r₁ _ r₂ _ ↦ by
        have hsin : |Real.sin r₁ - Real.sin r₂| ≤ |r₁ - r₂| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul r₁ r₂
        have hsub : |F x r₁ - F y r₂| ≤ |r₁ - r₂| + |Real.sin r₁ - Real.sin r₂| := by
          dsimp [F]; rw [show -r₁ + Real.sin r₁ - (-r₂ + Real.sin r₂) =
            -(r₁ - r₂) + (Real.sin r₁ - Real.sin r₂) by ring]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
        have hsp : 0 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
        linarith⟩
    obtain ⟨u, hu_int, hu_sol⟩ := semilinearParabolicNeumann_exists_ckHolder (b := fun _ ↦ 0) hB
      (by norm_num) (by norm_num) (by norm_num) le_rfl hT
      ⟨0, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩ hlin hreg
      (show ContinuousOn u₀ (closure B) from
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn)
    refine ⟨u, ?_, hu_sol⟩
    simpa only [show min ((1 / 2 : ℝ) / 2) (1 / 4) = 1 / 4 by norm_num] using hu_int

end GeneralInitialDataAndBootstrap

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
