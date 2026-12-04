/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.WinklerCao.Defs
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeIntertwining
import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannInitialTrace
import PaperLib.Analysis.NonlinearParabolicRegularity.WinklerHeatProof
import PaperLib.Analysis.PDE.Chemotaxis.DriftComparison
import PaperLib.Analysis.PDE.HestenesExtension
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Slicewise Green Identities and Compact-Subinterval Neumann Heat Pairing

This module establishes global ambient `C^k` extensions from domain closures (both from pointwise
`ContDiffAt` and via three-point Hestenes `C²` reflection from `ContDiffWithinAt` on smooth bounded
domains), slicewise Green and divergence integration-by-parts identities under homogeneous Neumann
/ zero-normal-flux boundary conditions, assembly of the homogeneous Neumann heat dispersive family
on smooth connected domains, and compact-subinterval scalar-duality Duhamel pairing identities and
`L^p`–`L^{q'}` kernel bounds.

## Main results

* `PaperLib.Analysis.PDE.exists_ambient_contDiff_eq_on_closure`,
  `PaperLib.Analysis.PDE.divVec_congr_nhds`: global `C^k(ℝⁿ)` extension from pointwise `ContDiffAt`
  on `closure Ω` and local germ congruence for `TauCeti.PDE.divVec`.
* `PaperLib.Analysis.PDE.exists_ambient_contDiff_two_of_contDiffWithinAt_closure`: global
  `C²(ℝⁿ)` extension from intrinsic `ContDiffWithinAt ℝ 2 · (closure Ω)` on a smooth bounded domain.
* `PaperLib.Analysis.PDE.greenSecond_slices_zeroNeumann`,
  `PaperLib.Analysis.PDE.integral_divVec_mul_zeroNormal`,
  `PaperLib.Analysis.PDE.integral_mul_neg_divVec_testFunction`: slicewise Green's second identity
  and divergence integration by parts on `closure Ω`.
* `PaperLib.Analysis.PDE.exists_neumannDispersiveFamily_connected`: assembly of
  `IsNeumannDispersiveFamily` on `IsSmoothConnectedDomain Ω` (`n ≥ 2`).
* `PaperLib.Analysis.PDE.classicalHeat_regularity`,
  `PaperLib.Analysis.PDE.continuousOn_setIntegral_compact`,
  `PaperLib.Analysis.PDE.duhamel_subinterval_identity`,
  `PaperLib.Analysis.PDE.neumannHeat_nonneg`,
  `PaperLib.Analysis.PDE.neumannHeat_symm_pairing`,
  `PaperLib.Analysis.PDE.neumannHeat_mass_conservation`: classical Neumann heat regularity,
  compact-interval parameter-integral continuity, subinterval Duhamel pairing, nonnegativity,
  `L²(Ω)` symmetry, and mass conservation.
* `PaperLib.Analysis.PDE.abs_integral_inner_le_lp`,
  `PaperLib.Analysis.PDE.norm_continuousOnClosureToLp_one_nonneg`,
  `PaperLib.Analysis.PDE.norm_rpow_continuousOnClosureVecToLp`,
  `PaperLib.Analysis.PDE.exists_testFunction_approx_vecLp_open`,
  `PaperLib.Analysis.PDE.subinterval_kernel_integral_le`: `L^p`–`L^q` inner-product Hölder
  bounds, `C⁰(closure Ω)` `L^p`-norm identities, test-function density in `L^q(Ω, ℝⁿ)`, and
  unified Winkler–Cao Duhamel kernel integral bounds.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107.
* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. 8 (1941),
  183–192.
* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller–Segel
  model*, J. Differential Equations 248 (2010), 2889–2905.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped BigOperators ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian
  Manifold NNReal

/-! ### Section 1: Ambient `C^k` Extension and Slicewise Green Identities -/

section AmbientExtensionAndGreen

/-- Every function `h : ℝⁿ → E` that is `ContDiffAt ℝ k` at every point of `closure Ω` admits a
global `C^k(ℝⁿ)` extension `h_ext` agreeing with `h` on an open neighborhood `W ⊇ closure Ω`. -/
theorem exists_ambient_contDiff_eq_on_closure {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ)
    {h : EuclideanSpace ℝ (Fin n) → E}
    (hh : ∀ x ∈ closure Ω, ContDiffAt ℝ k h x) :
    ∃ (h_ext : EuclideanSpace ℝ (Fin n) → E) (W : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ k h_ext ∧ IsOpen W ∧ closure Ω ⊆ W ∧ EqOn h_ext h W := by
  classical
  have hloc : ∀ x : closure Ω, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ x.1 ∈ V ∧ ContDiffOn ℝ k h V := fun x ↦ by
    obtain ⟨u, hu_nhds, hu_cd⟩ := (hh x.1 x.2).contDiffOn (m := k) le_rfl (by simp)
    obtain ⟨V, hVu, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hu_nhds
    exact ⟨V, hV_open, hxV, hu_cd.mono hVu⟩
  choose V hV_open hxV hV_cd using hloc
  let U_all : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x : closure Ω, V x
  have hU_open : IsOpen U_all := isOpen_iUnion hV_open
  have hcl_sub : closure Ω ⊆ U_all := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  have hU_cd : ContDiffOn ℝ k h U_all := contDiffOn_of_locally_contDiffOn fun x hx ↦ by
    obtain ⟨y, hxVy⟩ := mem_iUnion.mp hx
    exact ⟨V y, hV_open y, hxVy, (hV_cd y).mono inter_subset_right⟩
  let c : Bool → Set (EuclideanSpace ℝ (Fin n)) := fun b ↦ if b then U_all else (closure Ω)ᶜ
  have hc_open : ∀ b, IsOpen (c b) := fun b ↦ by
    cases b
    · exact isClosed_closure.isOpen_compl
    · exact hU_open
  have hc_cov : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ b : Bool, c b := fun x _ ↦ by
    by_cases hx : x ∈ closure Ω
    · exact mem_iUnion.mpr ⟨true, hcl_sub hx⟩
    · exact mem_iUnion.mpr ⟨false, hx⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_univ c hc_open hc_cov
  let W : Set (EuclideanSpace ℝ (Fin n)) := (tsupport (χ false))ᶜ
  have hW_open : IsOpen W := (isClosed_tsupport _).isOpen_compl
  have hcl_W : closure Ω ⊆ W := fun x hx hmem ↦ (hχ false hmem) hx
  let h_ext : EuclideanSpace ℝ (Fin n) → E := fun y ↦ χ true y • h y
  have hχ_cd : ContDiff ℝ k (χ true) := (χ true).contMDiff.contDiff.of_le (by simp)
  have hext_cd : ContDiff ℝ k h_ext := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : y ∈ U_all
    · exact (hχ_cd.contDiffOn.smul hU_cd).contDiffAt (hU_open.mem_nhds hy)
    · have hy_not : y ∉ tsupport (χ true) := fun hmem ↦ hy (hχ true hmem)
      have hev : h_ext =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_not] with z hz
        dsimp only [h_ext]
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have heq_W : EqOn h_ext h W := fun y hy ↦ by
    have hsum : ∑ b : Bool, χ b y = 1 := by
      simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ y)
    have hfalse : χ false y = 0 := image_eq_zero_of_notMem_tsupport hy
    have htrue : χ true y = 1 := by
      rw [Fintype.sum_bool, hfalse, add_zero] at hsum
      exact hsum
    dsimp only [h_ext]
    rw [htrue, one_smul]
  exact ⟨h_ext, W, hext_cd, hW_open, hcl_W, heq_W⟩

/-- Local germ congruence of `TauCeti.PDE.divVec` at `x`. -/
theorem divVec_congr_nhds {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : F =ᶠ[𝓝 x] G) :
    TauCeti.PDE.divVec F x = TauCeti.PDE.divVec G x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
    h.fderiv_eq]

private lemma eq_grad_and_lap_of_eqOn_open {n : ℕ}
    {u_ext u : EuclideanSpace ℝ (Fin n) → ℝ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hu_ext : ContDiff ℝ 2 u_ext)
    (heq : EqOn u_ext u W) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W)
    (hux : ContDiffAt ℝ 2 u x) :
    gradient u_ext x = gradient u x ∧ Δ u_ext x = Δ u x := by
  have hev : u_ext =ᶠ[𝓝 x] u := Filter.eventuallyEq_of_mem (hW.mem_nhds hx) heq
  have hgr : gradient u_ext x = gradient u x := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u_ext x) = _
    rw [hev.fderiv_eq]; rfl
  have hlap : Δ u_ext x = Δ u x := by
    rw [← TauCeti.PDE.divVec_gradient_eq_laplacian hu_ext.contDiffAt,
      ← TauCeti.PDE.divVec_gradient_eq_laplacian hux]
    refine divVec_congr_nhds ?_
    filter_upwards [hW.mem_nhds hx] with z hz
    have hev_z : u_ext =ᶠ[𝓝 z] u := Filter.eventuallyEq_of_mem (hW.mem_nhds hz) heq
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u_ext z) = _
    rw [hev_z.fderiv_eq]; rfl
  exact ⟨hgr, hlap⟩

private lemma reflect0_maps_nonpos_nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    MapsTo (PaperLib.PDE.reflect0 hn c)
      {w : EuclideanSpace ℝ (Fin n) | TauCeti.PDE.coord0 hn w ≤ 0}
      {w : EuclideanSpace ℝ (Fin n) | 0 ≤ TauCeti.PDE.coord0 hn w} := fun w hw ↦ by
  change 0 ≤ TauCeti.PDE.coord0 hn (PaperLib.PDE.reflect0 hn c w)
  rw [PaperLib.PDE.coord0_reflect0]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc) hw

private lemma six_smul_reflect0_sub_eight_add_three {n : ℕ} (hn : 2 ≤ n) :
    (6 : ℝ) • PaperLib.PDE.reflect0 hn 1 - (8 : ℝ) • PaperLib.PDE.reflect0 hn 2 +
      (3 : ℝ) • PaperLib.PDE.reflect0 hn 3 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext w j
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_id',
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, id_eq, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, PaperLib.PDE.reflect0_apply_coord]
  split_ifs <;> ring

private lemma six_smul_bilin_reflect0_sub_eight_add_three {n : ℕ} (hn : 2 ≤ n)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (u v : EuclideanSpace ℝ (Fin n)) :
    6 * B (PaperLib.PDE.reflect0 hn 1 u) (PaperLib.PDE.reflect0 hn 1 v) -
      8 * B (PaperLib.PDE.reflect0 hn 2 u) (PaperLib.PDE.reflect0 hn 2 v) +
      3 * B (PaperLib.PDE.reflect0 hn 3 u) (PaperLib.PDE.reflect0 hn 3 v) = B u v := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hR : ∀ c : ℝ, ∀ w : EuclideanSpace ℝ (Fin n),
      PaperLib.PDE.reflect0 hn c w = w - ((1 + c) * TauCeti.PDE.coord0 hn w) • e₀ := by
    intro c w
    ext j
    simp only [PaperLib.PDE.reflect0_apply_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      e₀, PiLp.single_apply, TauCeti.PDE.coord0_apply]
    split_ifs with hj
    · subst hj; ring
    · ring
  simp only [hR, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma uniqueDiffOn_coord0_nonneg {n : ℕ} (hn : 2 ≤ n) :
    UniqueDiffOn ℝ {w : EuclideanSpace ℝ (Fin n) | 0 ≤ TauCeti.PDE.coord0 hn w} := by
  have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin n) | 0 ≤ TauCeti.PDE.coord0 hn w} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ TauCeti.PDE.coord0 hn (a • x + b • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hne : (interior {w : EuclideanSpace ℝ (Fin n) | 0 ≤ TauCeti.PDE.coord0 hn w}).Nonempty := by
    refine ⟨e₀, mem_interior.mpr ⟨{w | 0 < TauCeti.PDE.coord0 hn w},
      fun _ (hw : 0 < TauCeti.PDE.coord0 hn _) ↦ le_of_lt hw,
      isOpen_lt continuous_const (TauCeti.PDE.coord0 hn).continuous, ?_⟩⟩
    change 0 < TauCeti.PDE.coord0 hn e₀
    simp [TauCeti.PDE.coord0_apply, e₀]
  exact uniqueDiffOn_convex hconv hne

private def hestenesC2HalfSpace {n : ℕ} (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ TauCeti.PDE.coord0 hn w then f w
  else 6 * f (PaperLib.PDE.reflect0 hn 1 w) - 8 * f (PaperLib.PDE.reflect0 hn 2 w) +
    3 * f (PaperLib.PDE.reflect0 hn 3 w)

private def hestenesC2HalfSpaceDeriv {n : ℕ} (hn : 2 ≤ n)
    (D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if 0 ≤ TauCeti.PDE.coord0 hn w then D w
  else (6 : ℝ) • (D (PaperLib.PDE.reflect0 hn 1 w)).comp (PaperLib.PDE.reflect0 hn 1) -
    (8 : ℝ) • (D (PaperLib.PDE.reflect0 hn 2 w)).comp (PaperLib.PDE.reflect0 hn 2) +
    (3 : ℝ) • (D (PaperLib.PDE.reflect0 hn 3 w)).comp (PaperLib.PDE.reflect0 hn 3)

private def hestenesC2HalfSpaceDeriv2 {n : ℕ} (hn : 2 ≤ n)
    (H : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  let pre (c : ℝ) : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).flip (PaperLib.PDE.reflect0 hn c)
  if 0 ≤ TauCeti.PDE.coord0 hn w then H w
  else
    (6 : ℝ) • (pre 1).comp ((H (PaperLib.PDE.reflect0 hn 1 w)).comp (PaperLib.PDE.reflect0 hn 1)) -
    (8 : ℝ) • (pre 2).comp ((H (PaperLib.PDE.reflect0 hn 2 w)).comp (PaperLib.PDE.reflect0 hn 2)) +
    (3 : ℝ) • (pre 3).comp ((H (PaperLib.PDE.reflect0 hn 3 w)).comp (PaperLib.PDE.reflect0 hn 3))

private theorem contDiff_two_hestenesC2HalfSpace {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 f {w : EuclideanSpace ℝ (Fin n) | 0 ≤ TauCeti.PDE.coord0 hn w}) :
    ContDiff ℝ 2 (hestenesC2HalfSpace hn f) := by
  let Hplus : Set (EuclideanSpace ℝ (Fin n)) := {w | 0 ≤ TauCeti.PDE.coord0 hn w}
  have hU : UniqueDiffOn ℝ Hplus := uniqueDiffOn_coord0_nonneg hn
  let f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fderivWithin ℝ f Hplus
  let f₂ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
    fderivWithin ℝ f₁ Hplus
  have hf1_cd : ContDiffOn ℝ 1 f₁ Hplus := hf.fderivWithin hU (by norm_num)
  have hf2_cont : ContinuousOn f₂ Hplus := hf1_cd.continuousOn_fderivWithin hU le_rfl
  have hpos_open : IsOpen {w : EuclideanSpace ℝ (Fin n) | 0 < TauCeti.PDE.coord0 hn w} :=
    isOpen_lt continuous_const (TauCeti.PDE.coord0 hn).continuous
  have hneg_open : IsOpen {w : EuclideanSpace ℝ (Fin n) | TauCeti.PDE.coord0 hn w < 0} :=
    isOpen_lt (TauCeti.PDE.coord0 hn).continuous continuous_const
  have hHplus_nhds : ∀ w : EuclideanSpace ℝ (Fin n), 0 < TauCeti.PDE.coord0 hn w →
      Hplus ∈ 𝓝 w := fun w hw ↦
    mem_of_superset (hpos_open.mem_nhds hw) fun _ (hz : 0 < TauCeti.PDE.coord0 hn _) ↦ le_of_lt hz
  have hf_diff : ∀ w, 0 < TauCeti.PDE.coord0 hn w → HasFDerivAt f (f₁ w) w := fun w hw ↦
    (hf.differentiableOn (by norm_num) w (le_of_lt hw)).hasFDerivWithinAt.hasFDerivAt
      (hHplus_nhds w hw)
  have hf1_diff : ∀ w, 0 < TauCeti.PDE.coord0 hn w → HasFDerivAt f₁ (f₂ w) w := fun w hw ↦
    (hf1_cd.differentiableOn one_ne_zero w (le_of_lt hw)).hasFDerivWithinAt.hasFDerivAt
      (hHplus_nhds w hw)
  have hE0_cont : Continuous (hestenesC2HalfSpace hn f) := by
    have hc : ∀ c : ℝ, 0 ≤ c →
        ContinuousOn (fun w ↦ f (PaperLib.PDE.reflect0 hn c w))
          {w | TauCeti.PDE.coord0 hn w ≤ 0} := fun c hc ↦
      hf.continuousOn.comp (PaperLib.PDE.reflect0 hn c).continuous.continuousOn
        (reflect0_maps_nonpos_nonneg hn hc)
    refine continuous_if_le continuous_const (TauCeti.PDE.coord0 hn).continuous hf.continuousOn
      (((continuousOn_const.mul (hc 1 zero_le_one)).sub
        (continuousOn_const.mul (hc 2 (by norm_num)))).add
        (continuousOn_const.mul (hc 3 (by norm_num)))) fun w hw ↦ ?_
    rw [PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 1 hw.symm,
      PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 2 hw.symm,
      PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 3 hw.symm]
    ring
  let pre (c : ℝ) : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).flip (PaperLib.PDE.reflect0 hn c)
  have hE1_cont : Continuous (hestenesC2HalfSpaceDeriv hn f₁) := by
    have hc : ∀ c : ℝ, 0 ≤ c →
        ContinuousOn (fun w ↦ pre c (f₁ (PaperLib.PDE.reflect0 hn c w)))
          {w | TauCeti.PDE.coord0 hn w ≤ 0} := fun c hc ↦
      (pre c).continuous.comp_continuousOn
        (hf1_cd.continuousOn.comp (PaperLib.PDE.reflect0 hn c).continuous.continuousOn
          (reflect0_maps_nonpos_nonneg hn hc))
    refine continuous_if_le continuous_const (TauCeti.PDE.coord0 hn).continuous hf1_cd.continuousOn
      ((((hc 1 zero_le_one).const_smul (6 : ℝ)).sub
        ((hc 2 (by norm_num)).const_smul (8 : ℝ))).add
        ((hc 3 (by norm_num)).const_smul (3 : ℝ))) fun w hw ↦ ?_
    rw [PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 1 hw.symm,
      PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 2 hw.symm,
      PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 3 hw.symm]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h6 := congrArg (fun M ↦ f₁ w (M v)) (six_smul_reflect0_sub_eight_add_three hn)
    simpa only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_add,
      map_sub, map_smul, smul_eq_mul] using h6.symm
  let post2 (c : ℝ) :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
    ((pre c).postcomp (EuclideanSpace ℝ (Fin n))).comp
      ((PaperLib.PDE.reflect0 hn c).precomp (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hE2_cont : Continuous (hestenesC2HalfSpaceDeriv2 hn f₂) := by
    have hc : ∀ c : ℝ, 0 ≤ c →
        ContinuousOn (fun w ↦ post2 c (f₂ (PaperLib.PDE.reflect0 hn c w)))
          {w | TauCeti.PDE.coord0 hn w ≤ 0} := fun c hc ↦
      (post2 c).continuous.comp_continuousOn
        (hf2_cont.comp (PaperLib.PDE.reflect0 hn c).continuous.continuousOn
          (reflect0_maps_nonpos_nonneg hn hc))
    have : ContinuousAdd
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
    have hneg_cont : ContinuousOn (fun w ↦
        (6 : ℝ) • post2 1 (f₂ (PaperLib.PDE.reflect0 hn 1 w)) -
        (8 : ℝ) • post2 2 (f₂ (PaperLib.PDE.reflect0 hn 2 w)) +
        (3 : ℝ) • post2 3 (f₂ (PaperLib.PDE.reflect0 hn 3 w)))
        {w | TauCeti.PDE.coord0 hn w ≤ 0} := by
      have hsum : ContinuousOn (fun w ↦
          (6 : ℝ) • post2 1 (f₂ (PaperLib.PDE.reflect0 hn 1 w)) +
          (-8 : ℝ) • post2 2 (f₂ (PaperLib.PDE.reflect0 hn 2 w)) +
          (3 : ℝ) • post2 3 (f₂ (PaperLib.PDE.reflect0 hn 3 w)))
          {w | TauCeti.PDE.coord0 hn w ≤ 0} :=
        (((hc 1 zero_le_one).const_smul (6 : ℝ)).add
          ((hc 2 (by norm_num)).const_smul (-8 : ℝ))).add
          ((hc 3 (by norm_num)).const_smul (3 : ℝ))
      exact hsum.congr fun w _ ↦ by
        ext u v
        simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    refine continuous_if_le continuous_const (TauCeti.PDE.coord0 hn).continuous hf2_cont
      hneg_cont fun w hw ↦ ?_
    rw [PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 1 hw.symm,
      PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 2 hw.symm,
      PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero hn 3 hw.symm]
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simpa only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, smul_eq_mul, pre, post2] using
      (six_smul_bilin_reflect0_sub_eight_add_three hn (f₂ w) u v).symm
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have he₀ : TauCeti.PDE.coord0 hn e₀ = 1 := by simp [TauCeti.PDE.coord0_apply, e₀]
  have hfd1 : ∀ w, HasFDerivAt (hestenesC2HalfSpace hn f) (hestenesC2HalfSpaceDeriv hn f₁ w) w := by
    refine fun w ↦ PaperLib.PDE.hasFDerivAt_of_continuousOn_of_ker_ne_zero (TauCeti.PDE.coord0 hn)
      e₀ he₀ isOpen_univ hE0_cont.continuousOn hE1_cont.continuousOn (fun y _ hy ↦ ?_) w trivial
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : hestenesC2HalfSpace hn f =ᶠ[𝓝 y] fun z ↦
          6 * f (PaperLib.PDE.reflect0 hn 1 z) - 8 * f (PaperLib.PDE.reflect0 hn 2 z) +
            3 * f (PaperLib.PDE.reflect0 hn 3 z) := by
        filter_upwards [hneg_open.mem_nhds hneg] with z hz
        simp only [hestenesC2HalfSpace, not_le.mpr hz, ↓reduceIte]
      have hd1 := (hf_diff (PaperLib.PDE.reflect0 hn 1 y)
        (by rw [PaperLib.PDE.coord0_reflect0]; linarith)).comp y
        (PaperLib.PDE.reflect0 hn 1).hasFDerivAt
      have hd2 := (hf_diff (PaperLib.PDE.reflect0 hn 2 y)
        (by rw [PaperLib.PDE.coord0_reflect0]; linarith)).comp y
        (PaperLib.PDE.reflect0 hn 2).hasFDerivAt
      have hd3 := (hf_diff (PaperLib.PDE.reflect0 hn 3 y)
        (by rw [PaperLib.PDE.coord0_reflect0]; linarith)).comp y
        (PaperLib.PDE.reflect0 hn 3).hasFDerivAt
      simp only [hestenesC2HalfSpaceDeriv, not_le.mpr hneg, ↓reduceIte]
      exact (((hd1.const_mul 6).sub (hd2.const_mul 8)).add
        (hd3.const_mul 3)).congr_of_eventuallyEq hev
    · have hev : hestenesC2HalfSpace hn f =ᶠ[𝓝 y] f := by
        filter_upwards [hpos_open.mem_nhds hpos] with z hz
        simp only [hestenesC2HalfSpace, le_of_lt hz, ↓reduceIte]
      simp only [hestenesC2HalfSpaceDeriv, hpos.le, ↓reduceIte]
      exact (hf_diff y hpos).congr_of_eventuallyEq hev
  have hfd2 : ∀ w,
      HasFDerivAt (hestenesC2HalfSpaceDeriv hn f₁) (hestenesC2HalfSpaceDeriv2 hn f₂ w) w := by
    refine fun w ↦ PaperLib.PDE.hasFDerivAt_of_continuousOn_of_ker_ne_zero (TauCeti.PDE.coord0 hn)
      e₀ he₀ isOpen_univ hE1_cont.continuousOn hE2_cont.continuousOn (fun y _ hy ↦ ?_) w trivial
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : hestenesC2HalfSpaceDeriv hn f₁ =ᶠ[𝓝 y] fun z ↦
          (6 : ℝ) • pre 1 (f₁ (PaperLib.PDE.reflect0 hn 1 z)) -
            (8 : ℝ) • pre 2 (f₁ (PaperLib.PDE.reflect0 hn 2 z)) +
            (3 : ℝ) • pre 3 (f₁ (PaperLib.PDE.reflect0 hn 3 z)) := by
        filter_upwards [hneg_open.mem_nhds hneg] with z hz
        simp only [hestenesC2HalfSpaceDeriv, not_le.mpr hz, ↓reduceIte, pre,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
      have hd1 := (pre 1).hasFDerivAt.comp y
        ((hf1_diff (PaperLib.PDE.reflect0 hn 1 y)
          (by rw [PaperLib.PDE.coord0_reflect0]; linarith)).comp y
          (PaperLib.PDE.reflect0 hn 1).hasFDerivAt)
      have hd2 := (pre 2).hasFDerivAt.comp y
        ((hf1_diff (PaperLib.PDE.reflect0 hn 2 y)
          (by rw [PaperLib.PDE.coord0_reflect0]; linarith)).comp y
          (PaperLib.PDE.reflect0 hn 2).hasFDerivAt)
      have hd3 := (pre 3).hasFDerivAt.comp y
        ((hf1_diff (PaperLib.PDE.reflect0 hn 3 y)
          (by rw [PaperLib.PDE.coord0_reflect0]; linarith)).comp y
          (PaperLib.PDE.reflect0 hn 3).hasFDerivAt)
      simp only [hestenesC2HalfSpaceDeriv2, not_le.mpr hneg, ↓reduceIte]
      exact (((hd1.const_smul (6 : ℝ)).sub (hd2.const_smul (8 : ℝ))).add
        (hd3.const_smul (3 : ℝ))).congr_of_eventuallyEq hev
    · have hev : hestenesC2HalfSpaceDeriv hn f₁ =ᶠ[𝓝 y] f₁ := by
        filter_upwards [hpos_open.mem_nhds hpos] with z hz
        simp only [hestenesC2HalfSpaceDeriv, le_of_lt hz, ↓reduceIte]
      simp only [hestenesC2HalfSpaceDeriv2, hpos.le, ↓reduceIte]
      exact (hf1_diff y hpos).congr_of_eventuallyEq hev
  have hcd1_E1 : ContDiff ℝ 1 (hestenesC2HalfSpaceDeriv hn f₁) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w ↦ (hfd2 w).differentiableAt, ?_⟩
    rw [show fderiv ℝ (hestenesC2HalfSpaceDeriv hn f₁) = hestenesC2HalfSpaceDeriv2 hn f₂ from
      funext fun w ↦ (hfd2 w).fderiv]
    exact hE2_cont
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun w ↦ (hfd1 w).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (hestenesC2HalfSpace hn f) = hestenesC2HalfSpaceDeriv hn f₁ from
    funext fun w ↦ (hfd1 w).fderiv]
  exact hcd1_E1

/-- Every function `h : ℝⁿ → ℝ` satisfying `ContDiffWithinAt ℝ 2 h (closure Ω)` at every point of
the closure of a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) admits a global `C²(ℝⁿ)` extension
`h_ext` agreeing with `h` on `closure Ω`. -/
theorem exists_ambient_contDiff_two_of_contDiffWithinAt_closure {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ x ∈ closure Ω, ContDiffWithinAt ℝ 2 h (closure Ω) x) :
    ∃ h_ext : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 h_ext ∧ EqOn h_ext h (closure Ω) := by
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨A⟩ := TauCeti.PDE.exists_smoothBoundaryAtlas hn (Ω := Ωo) hΩ
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ A.ζ₀ x * h x
  have hg₀_cd : ContDiff ℝ 2 g₀ := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ Ω
    · have hh_at : ContDiffAt ℝ 2 h x :=
        (hh x (subset_closure hx)).contDiffAt
          (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)
      exact ((A.ζ₀_contDiff.of_le (by simp)).contDiffAt).mul hh_at
    · have hx_not : x ∉ tsupport A.ζ₀ := fun hmem ↦ hx (A.ζ₀_tsupport hmem)
      have hev : g₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport A.ζ₀).isOpen_compl.mem_nhds hx_not] with y hy
        simp [g₀, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let chartExt (i : Fin A.numCharts) : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    A.χ i x * hestenesC2HalfSpace hn
      (fun w ↦ A.ζ i (TauCeti.PDE.flattenFwd hn (A.coord i) (A.graph i) w) *
        h (TauCeti.PDE.flattenFwd hn (A.coord i) (A.graph i) w))
      (TauCeti.PDE.flattenInv hn (A.coord i) (A.graph i) x)
  have hchart_cd : ∀ i : Fin A.numCharts, ContDiff ℝ 2 (chartExt i) := fun i ↦ by
    let Φ := TauCeti.PDE.flattenFwd hn (A.coord i) (A.graph i)
    let Ψ := TauCeti.PDE.flattenInv hn (A.coord i) (A.graph i)
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      TauCeti.PDE.contDiff_flattenFwd hn (A.coord i) (A.graph_contDiff i)
        (A.graph_compactSupport i)
    have hΨ_cd : ContDiff ℝ ∞ Ψ :=
      TauCeti.PDE.contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i)
        (A.graph_compactSupport i)
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      (A.coord i).symm '' TauCeti.normalCylinder (A.a i) (A.b i)
    have hU_open : IsOpen U :=
      (A.coord i).symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder (A.a i) (A.b i))
    have hW_open : IsOpen (Φ ⁻¹' U) := hU_open.preimage hΦ_cd.continuous
    have hC_open : IsOpen (Φ ⁻¹' (tsupport (A.ζ i))ᶜ) :=
      (isClosed_tsupport (A.ζ i)).isOpen_compl.preimage hΦ_cd.continuous
    have hΦ_maps : MapsTo Φ (Φ ⁻¹' U ∩ {w | 0 ≤ TauCeti.PDE.coord0 hn w}) (closure Ω) :=
      fun w ⟨hwU, hwnn⟩ ↦
        (PaperLib.PDE.chart_mem_closure_iff_coord0_nonneg hn A i hwU).mpr
          (by rwa [TauCeti.PDE.flattenInv_flattenFwd])
    have hf_cd : ContDiffOn ℝ 2 (fun w ↦ A.ζ i (Φ w) * h (Φ w))
        {w | 0 ≤ TauCeti.PDE.coord0 hn w} := fun w hw ↦ by
      by_cases hwU : Φ w ∈ U
      · have hcomp : ContDiffWithinAt ℝ 2 (fun y ↦ h (Φ y))
            (Φ ⁻¹' U ∩ {y | 0 ≤ TauCeti.PDE.coord0 hn y}) w :=
          (hh (Φ w) (hΦ_maps ⟨hwU, hw⟩)).comp w
            (hΦ_cd.of_le (by simp)).contDiffWithinAt hΦ_maps
        have hζΦ : ContDiffWithinAt ℝ 2 (fun y ↦ A.ζ i (Φ y))
            (Φ ⁻¹' U ∩ {y | 0 ≤ TauCeti.PDE.coord0 hn y}) w :=
          (((A.ζ_contDiff i).of_le (by simp)).comp (hΦ_cd.of_le (by simp))).contDiffWithinAt
        exact (hζΦ.mul hcomp).mono_of_mem_nhdsWithin
          (inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hwU)) self_mem_nhdsWithin)
      · have hwC : w ∈ Φ ⁻¹' (tsupport (A.ζ i))ᶜ := fun hmem ↦ hwU (A.ζ_tsupport i hmem)
        have hev : (fun y ↦ A.ζ i (Φ y) * h (Φ y)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hC_open.mem_nhds hwC] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    exact ((A.χ_contDiff i).of_le (by simp)).mul
      ((contDiff_two_hestenesC2HalfSpace hn hf_cd).comp (hΨ_cd.of_le (by simp)))
  refine ⟨fun x ↦ g₀ x + ∑ i : Fin A.numCharts, chartExt i x, ?_, ?_⟩
  · exact hg₀_cd.add (ContDiff.sum fun i _ ↦ hchart_cd i)
  · intro x hx
    have hterm : ∀ i : Fin A.numCharts, chartExt i x = A.ζ i x * h x := fun i ↦ by
      dsimp only [chartExt]
      by_cases hxχ : x ∈ tsupport (A.χ i)
      · have hnn : 0 ≤ TauCeti.PDE.coord0 hn
            (TauCeti.PDE.flattenInv hn (A.coord i) (A.graph i) x) :=
          (PaperLib.PDE.chart_mem_closure_iff_coord0_nonneg hn A i (A.χ_tsupport i hxχ)).mp hx
        simp only [hestenesC2HalfSpace, hnn, ↓reduceIte, TauCeti.PDE.flattenFwd_flattenInv]
        by_cases hxζ : x ∈ tsupport (A.ζ i)
        · rw [A.χ_eq_one i x hxζ, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hxζ, zero_mul, mul_zero]
      · have hχ0 : A.χ i x = 0 := image_eq_zero_of_notMem_tsupport hxχ
        have hζ0 : A.ζ i x = 0 := by
          by_contra hne
          linarith [A.χ_eq_one i x (subset_tsupport _ hne)]
        rw [hχ0, hζ0, zero_mul, zero_mul]
    simp_rw [hterm]
    dsimp only [g₀]
    rw [← Finset.sum_mul, ← add_mul, A.sum_eq_one x hx, one_mul]

private lemma eq_grad_and_lap_of_eqOn_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {h_ext h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_ext : ContDiff ℝ 2 h_ext)
    (heq : EqOn h_ext h (closure Ω)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    gradient h_ext x = gradient h x ∧ Δ h_ext x = Δ h x := by
  have hev : h_ext =ᶠ[𝓝 x] h :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) (heq.mono subset_closure)
  exact eq_grad_and_lap_of_eqOn_open hΩ hh_ext (heq.mono subset_closure) hx
    (hh_ext.contDiffAt.congr_of_eventuallyEq hev.symm)

private lemma hasDerivAt_ray_of_differentiableAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x ν : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun r : ℝ ↦ f (x + r • ν)) ⟪gradient f x, ν⟫_ℝ 0 := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f x)) (x + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf'.comp_hasDerivAt 0 hline

private lemma inner_gradient_eq_zero_of_eqOn_closure_hasDerivWithinAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {h_ext h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_ext : ContDiff ℝ 2 h_ext)
    (heq : EqOn h_ext h (closure Ω)) {x ν : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hν : TauCeti.PDE.HasInwardUnitNormalAt Ω ν x)
    (hbc : HasDerivWithinAt (fun r : ℝ ↦ h (x + r • ν)) 0 (Ici (0 : ℝ)) 0) :
    ⟪gradient h_ext x, ν⟫_ℝ = 0 := by
  obtain ⟨_, _, ⟨ε, hε, hray⟩, _⟩ := TauCeti.PDE.hasInwardUnitNormalAt_iff.mp hν
  have hev : (fun r : ℝ ↦ h_ext (x + r • ν)) =ᶠ[𝓝[Ici (0 : ℝ)] 0]
      (fun r : ℝ ↦ h (x + r • ν)) := by
    filter_upwards [Ico_mem_nhdsGE hε] with r hr
    rcases hr.1.eq_or_lt with rfl | hr_pos
    · simpa using heq (frontier_subset_closure hx)
    · exact heq (subset_closure (hray r ⟨hr_pos, hr.2⟩))
  have hd_ext : HasDerivWithinAt (fun r : ℝ ↦ h_ext (x + r • ν))
      ⟪gradient h_ext x, ν⟫_ℝ (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_ray_of_differentiableAt (hh_ext.differentiable (by norm_num) x)).hasDerivWithinAt
  have hd_zero : HasDerivWithinAt (fun r : ℝ ↦ h_ext (x + r • ν)) 0 (Ici (0 : ℝ)) 0 :=
    hbc.congr_of_eventuallyEq hev (by simpa using heq (frontier_subset_closure hx))
  exact UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici (0 : ℝ)) hd_ext hd_zero

private lemma hasDerivWithinAt_ray_zero_of_inner_gradient_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x ν : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hbc : ⟪gradient f x, ν⟫_ℝ = 0) :
    HasDerivWithinAt (fun r : ℝ ↦ f (x + r • ν)) 0 (Ici (0 : ℝ)) 0 := by
  have hd := (hasDerivAt_ray_of_differentiableAt (ν := ν) hf).hasDerivWithinAt (s := Ici (0 : ℝ))
  rwa [hbc] at hd

/-- **Green's Second Identity on `closure Ω`** for `C²` functions satisfying homogeneous Neumann
boundary conditions on `frontier Ω`. -/
theorem greenSecond_slices_zeroNeumann {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 v x)
    (hu_bc : ∀ x ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
      ⟪gradient u x, ν⟫_ℝ = 0)
    (hv_bc : ∀ x ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
      ⟪gradient v x, ν⟫_ℝ = 0) :
    ∫ x in Ω, Δ u x * v x = ∫ x in Ω, u x * Δ v x := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_fr⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_fr x hx).1
  have hρ_inw : ∀ x ∈ frontier Ω, TauCeti.PDE.HasInwardUnitNormalAt Ω (gradient ρ x) x :=
    fun x hx ↦ ((hρ_fr x hx).2 (gradient ρ x)).mpr rfl
  obtain ⟨u_ext, Wu, hu_ext_cd, hWu_open, hcl_Wu, heq_u⟩ :=
    exists_ambient_contDiff_eq_on_closure 2 hu
  obtain ⟨v_ext, Wv, hv_ext_cd, hWv_open, hcl_Wv, heq_v⟩ :=
    exists_ambient_contDiff_eq_on_closure 2 hv
  have hu_eq : ∀ x ∈ closure Ω,
      u_ext x = u x ∧ gradient u_ext x = gradient u x ∧ Δ u_ext x = Δ u x := fun x hx ↦
    ⟨heq_u (hcl_Wu hx), eq_grad_and_lap_of_eqOn_open hWu_open hu_ext_cd heq_u (hcl_Wu hx) (hu x hx)⟩
  have hv_eq : ∀ x ∈ closure Ω,
      v_ext x = v x ∧ gradient v_ext x = gradient v x ∧ Δ v_ext x = Δ v x := fun x hx ↦
    ⟨heq_v (hcl_Wv hx), eq_grad_and_lap_of_eqOn_open hWv_open hv_ext_cd heq_v (hcl_Wv hx) (hv x hx)⟩
  have hg1 := TauCeti.PDE.greenFirstIdentity_zeroNeumann hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hu_ext_cd (hv_ext_cd.of_le one_le_two) fun x hx ↦ by
      rw [(hu_eq x (frontier_subset_closure hx)).2.1]
      exact hu_bc x hx _ (hρ_inw x hx)
  have hg2 := TauCeti.PDE.greenFirstIdentity_zeroNeumann hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hv_ext_cd (hu_ext_cd.of_le one_le_two) fun x hx ↦ by
      rw [(hv_eq x (frontier_subset_closure hx)).2.1]
      exact hv_bc x hx _ (hρ_inw x hx)
  have hlhs : ∫ x in Ω, Δ u x * v x = ∫ x in Ω, Δ u_ext x * v_ext x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [(hu_eq x (subset_closure hx)).2.2, (hv_eq x (subset_closure hx)).1]
  have hrhs : ∫ x in Ω, u x * Δ v x = ∫ x in Ω, Δ v_ext x * u_ext x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [(hu_eq x (subset_closure hx)).1, (hv_eq x (subset_closure hx)).2.2, mul_comm]
  have hsym : ∫ x in Ω, ⟪gradient u_ext x, gradient v_ext x⟫_ℝ =
      ∫ x in Ω, ⟪gradient v_ext x, gradient u_ext x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  rw [hlhs, hrhs, hg1, hg2, hsym]

/-- **Divergence Integration by Parts on `closure Ω`** for a `C¹` vector field `W_f` with vanishing
normal trace on `frontier Ω` and a `C¹` test function `ψ_f`. -/
theorem integral_divVec_mul_zeroNormal {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {W_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ψ_f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 W_f x)
    (hψ : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 ψ_f x)
    (hW_bc : ∀ x ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
      ⟪W_f x, ν⟫_ℝ = 0) :
    ∫ x in Ω, (-TauCeti.PDE.divVec W_f x) * ψ_f x =
      ∫ x in Ω, ⟪W_f x, gradient ψ_f x⟫_ℝ := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_fr⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_fr x hx).1
  have hρ_inw : ∀ x ∈ frontier Ω, TauCeti.PDE.HasInwardUnitNormalAt Ω (gradient ρ x) x :=
    fun x hx ↦ ((hρ_fr x hx).2 (gradient ρ x)).mpr rfl
  obtain ⟨W_ext, WW, hW_ext_cd, hWW_open, hcl_WW, heq_W⟩ :=
    exists_ambient_contDiff_eq_on_closure 1 hW
  obtain ⟨ψ_ext, Wψ, hψ_ext_cd, hWψ_open, hcl_Wψ, heq_ψ⟩ :=
    exists_ambient_contDiff_eq_on_closure 1 hψ
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ψ_ext x • W_ext x
  have hF_cd : ContDiff ℝ 1 F := hψ_ext_cd.smul hW_ext_cd
  have hgg := TauCeti.PDE.gaussGreen_smoothDomain hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hsurf0 : ∫ x, ⟪F x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    have hx_cl : x ∈ closure Ω := frontier_subset_closure hx
    change ⟪ψ_ext x • W_ext x, gradient ρ x⟫_ℝ = 0
    rw [heq_W (hcl_WW hx_cl), real_inner_smul_left, hW_bc x hx _ (hρ_inw x hx), mul_zero]
  rw [hsurf0, neg_zero] at hgg
  have hdiv_pt : ∀ x, TauCeti.PDE.divVec F x =
      ⟪W_ext x, gradient ψ_ext x⟫_ℝ + TauCeti.PDE.divVec W_ext x * ψ_ext x := fun x ↦ by
    dsimp only [F]
    rw [TauCeti.PDE.divVec_smul_fun (hψ_ext_cd.differentiable one_ne_zero x)
      (hW_ext_cd.differentiable one_ne_zero x), real_inner_comm, mul_comm]
  have hgrad_ψ_cont : Continuous (gradient ψ_ext) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hψ_ext_cd.continuous_fderiv one_ne_zero)
  have hint1 : IntegrableOn (fun x ↦ ⟪W_ext x, gradient ψ_ext x⟫_ℝ) Ω :=
    ((hW_ext_cd.continuous.inner hgrad_ψ_cont).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ TauCeti.PDE.divVec W_ext x * ψ_ext x) Ω :=
    (((TauCeti.PDE.continuous_divVec hW_ext_cd).mul hψ_ext_cd.continuous).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  simp_rw [hdiv_pt] at hgg
  rw [integral_add hint1 hint2] at hgg
  have h1_eq : ∫ x in Ω, ⟪W_ext x, gradient ψ_ext x⟫_ℝ = ∫ x in Ω, ⟪W_f x, gradient ψ_f x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      have hx_cl := subset_closure hx
      have hev_ψ : ψ_ext =ᶠ[𝓝 x] ψ_f :=
        Filter.eventuallyEq_of_mem (hWψ_open.mem_nhds (hcl_Wψ hx_cl)) heq_ψ
      have hgr : gradient ψ_ext x = gradient ψ_f x := by
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ψ_ext x) = _
        rw [hev_ψ.fderiv_eq]; rfl
      rw [heq_W (hcl_WW hx_cl), hgr]
  have h2_eq : ∫ x in Ω, (-TauCeti.PDE.divVec W_f x) * ψ_f x =
      -(∫ x in Ω, TauCeti.PDE.divVec W_ext x * ψ_ext x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hx_cl := subset_closure hx
    have hev_W : W_ext =ᶠ[𝓝 x] W_f :=
      Filter.eventuallyEq_of_mem (hWW_open.mem_nhds (hcl_WW hx_cl)) heq_W
    rw [divVec_congr_nhds hev_W.symm, heq_ψ (hcl_Wψ hx_cl), neg_mul]
  rw [h2_eq, ← h1_eq]
  linarith

/-- Integration by parts of `u_f * (-divVec Ξ)` against a compactly supported test vector field
`Ξ ∈ 𝓓(⟨Ω, hΩ.isOpen⟩, ℝⁿ)`. -/
theorem integral_mul_neg_divVec_testFunction {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {u_f : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 u_f x)
    (Ξ : 𝓓(⟨Ω, hΩ.isOpen⟩, EuclideanSpace ℝ (Fin n))) :
    ∫ x in Ω, u_f x * (-TauCeti.PDE.divVec Ξ x) =
      ∫ x in Ω, ⟪gradient u_f x, Ξ x⟫_ℝ := by
  have hlhs : (∫ x in Ω, u_f x * (-TauCeti.PDE.divVec Ξ x)) =
      ∫ x in Ω, (-TauCeti.PDE.divVec Ξ x) * u_f x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  have hrhs : (∫ x in Ω, ⟪gradient u_f x, Ξ x⟫_ℝ) =
      ∫ x in Ω, ⟪(Ξ : _ → _) x, gradient u_f x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  rw [hlhs, hrhs]
  exact integral_divVec_mul_zeroNormal hn hΩ
    (fun x _ ↦ (Ξ.contDiff.of_le (by simp)).contDiffAt) hu
    fun x hx ν _ ↦ by
      have hnot : x ∉ tsupport (Ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
        fun hmem ↦ hx.2 (hΩ.isOpen.interior_eq.symm ▸ Ξ.tsupport_subset hmem)
      rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left]

end AmbientExtensionAndGreen

/-! ### Section 2: Neumann Heat Semigroup Assembly and Compact-Subinterval Duhamel Pairing -/

section NeumannHeatAndPairing

/-- Assemble the homogeneous Neumann heat dispersive operator family on any smooth bounded
connected Euclidean domain `Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem exists_neumannDispersiveFamily_connected {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    ∃ (lam₁ k₁ k₂ k₃ k₄ : ℝ)
      (heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω))
      (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp ℝ p (volume.restrict Ω)),
      IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄
        heatOp gradHeatOp gradPropOp divHeatOp := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_neg, hρ_fr⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ.isSmoothBoundedDomain
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  have hρ_norm : ∀ x ∈ frontier (Ωo : Set (EuclideanSpace ℝ (Fin n))), ‖gradient ρ x‖ = 1 :=
    fun x hx ↦ (hρ_fr x hx).1
  obtain ⟨S⟩ := TauCeti.PDE.exists_neumannEigenbasis hn (Ω := Ωo) hΩ hρ_cd hρ_pos hρ_zero hρ_norm
  obtain ⟨H⟩ := TauCeti.PDE.exists_hodgeEigenbasis hn (Ω := Ωo) hΩ.isSmoothBoundedDomain
    hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨lam₁, k₁, k₂, k₃, k₄, hlam₁, hk₁, hk₂, hk₃, hk₄,
    hc1, hc2, hc3, hc4, hc5a, hc5b, hc6⟩ :=
    exists_winklerCao_norm_bounds S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  refine ⟨lam₁, k₁, k₂, k₃, k₄, neumannHeatOp S,
    TauCeti.PDE.neumannGradHeatOp S, TauCeti.PDE.hodgeGradPropOp H,
    TauCeti.PDE.neumannDivHeatOp S, ?_⟩
  exact
    { measurableSet := hΩ.isOpen.measurableSet
      isBounded := hΩ.isBounded
      scalar :=
        { lam₁_pos := hlam₁
          k₁_pos := hk₁
          semigroup :=
            { zero_self := fun p _ _ ↦ (hc2 p).1
              comp_add := fun p q r _ _ _ _ _ _ {_ _} ht hs ↦
                neumannHeatOp_comp_add S p q r ht hs }
          norm_le := hc1
          norm_self_le := fun p _ {_} ht w hw ↦ (hc2 p).2 ht w hw }
      gradHeat :=
        { k₂_pos := hk₂
          norm_le := hc3 }
      gradProp :=
        { k₃_pos := hk₃
          semigroup :=
            { zero_self := fun p _ hp ↦ hc5a p hp.1 hp.2
              comp_add := fun p q r _ _ _ _ _ _ {_ _} ht hs ↦
                hodgeGradPropOp_comp_add H p q r ht hs }
          norm_le := hc4
          norm_self_le := hc5b
          intertwine := fun p _ _ _ {_} ht u₀ hu₀ hu₀_diff hu₀_grad ↦
            TauCeti.PDE.hodgeGradPropOp_gradient_eq_neumannGradHeatOp S H
              hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm p ht hu₀ hu₀_diff hu₀_grad
              (coeFn_continuousOnClosureToLp hΩ.isOpen.measurableSet hΩ.isBounded p hu₀)
              (coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded p
                hu₀_grad) }
      divHeat :=
        { k₄_pos := hk₄
          norm_le := hc6
          duality := fun q p q' p' _ _ _ _ _ _ _ _ {_} ht W φ ↦
            TauCeti.PDE.integral_neumannDivHeatOp_mul_eq_neg_inner_gradHeatOp S q p q' p'
              ht W φ }
      compat :=
        { continuousOn_compat := fun u₀ hu₀ ↦ by
            obtain ⟨u, h1, h2, h3, h4, h5, hcompat⟩ :=
              TauCeti.PDE.exists_classical_neumannHeat_of_continuousOn S
                hρ_cd hρ_pos hρ_zero hρ_neg hρ_fr hu₀
            refine ⟨u, isClassicalNeumannHeatSolution_iff.mpr
                ⟨h1, fun z hz ↦ (h2 z hz).contDiffWithinAt, h3, fun x hx t ht ν hν ↦ ?_, h5⟩,
              fun q p _ _ hqp {_} ht ↦ hcompat q p hqp ht _
                (coeFn_continuousOnClosureToLp hΩ.isOpen.measurableSet hΩ.isBounded q hu₀)⟩
            have hdiff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
              (((h2 (x, t) ⟨frontier_subset_closure hx, ht⟩).of_le (m := 1) (by simp)).comp x
                (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt one_ne_zero
            exact hasDerivWithinAt_ray_zero_of_inner_gradient_eq_zero hdiff (h4 x hx t ht ν hν)
          c1_compat := fun u₀ hu₀ hu₀_diff hu₀_grad hu₀_nc ↦ by
            obtain ⟨u, h1, h2, h3, h4, h5, hgrad_cont, hcompat⟩ :=
              TauCeti.PDE.exists_classical_neumannHeat_gradContinuousOn S H
                hρ_cd hρ_pos hρ_zero hρ_neg hρ_fr hu₀ hu₀_diff hu₀_grad hu₀_nc
            refine ⟨u, isClassicalNeumannHeatSolution_iff.mpr
                ⟨h1, fun z hz ↦ (h2 z hz).contDiffWithinAt, h3, fun x hx t ht ν hν ↦ ?_, h5⟩,
              hgrad_cont, fun q p _ _ hqp {_} ht ↦ hcompat q p hqp ht _
                (coeFn_continuousOnClosureToLp hΩ.isOpen.measurableSet hΩ.isBounded q hu₀)⟩
            have hdiff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
              (((h2 (x, t) ⟨frontier_subset_closure hx, ht⟩).of_le (m := 1) (by simp)).comp x
                (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt one_ne_zero
            exact hasDerivWithinAt_ray_zero_of_inner_gradient_eq_zero hdiff
              (h4 x hx t ht ν hν) } }

/-- Positive-time spatial `C²` regularity and continuous time-differentiability of a classical
homogeneous Neumann heat solution on `closure Ω × (0, ∞)`. -/
theorem classicalHeat_regularity {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hψ : IsClassicalNeumannHeatSolution Ω φ₀ ψ) :
    (∀ τ : ℝ, 0 < τ → ∀ x ∈ closure Ω,
      ContDiffWithinAt ℝ 2 (fun y ↦ ψ y τ) (closure Ω) x) ∧
    (∀ x ∈ closure Ω, ∀ τ : ℝ, 0 < τ →
      HasDerivAt (ψ x) (deriv (ψ x) τ) τ) ∧
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (ψ z.1) z.2)
      (closure Ω ×ˢ Ioi (0 : ℝ)) := by
  obtain ⟨-, hcd, -, -, -⟩ := isClassicalNeumannHeatSolution_iff.mp hψ
  have hloc : ∀ z ∈ closure Ω ×ˢ Ioi (0 : ℝ),
      HasDerivAt (ψ z.1) (deriv (ψ z.1) z.2) z.2 ∧
      ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (ψ w.1) w.2)
        (closure Ω ×ˢ Ioi (0 : ℝ)) z := fun z hz ↦ by
    have hcd1 : ContDiffWithinAt ℝ 1 (Function.uncurry ψ) (closure Ω ×ˢ Ioi (0 : ℝ)) z :=
      (hcd z hz).of_le (by simp)
    obtain ⟨u, hu_nhds, p, hp⟩ := hcd1 1 le_rfl
    rw [insert_eq_of_mem hz, mem_nhdsWithin] at hu_nhds
    obtain ⟨V, hV_open, hzV, hVu⟩ := hu_nhds
    let s : Set (EuclideanSpace ℝ (Fin n) × ℝ) := (closure Ω ×ˢ Ioi (0 : ℝ)) ∩ V
    have hps : HasFTaylorSeriesUpToOn 1 (Function.uncurry ψ) p s :=
      hp.mono fun w hw ↦ hVu ⟨hw.2, hw.1⟩
    let dval : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun w ↦
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ (p w 1))
        ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
    have hderiv_s : ∀ w ∈ s, HasDerivAt (ψ w.1) (dval w) w.2 := fun w hw ↦ by
      have hfd := hps.hasFDerivWithinAt one_ne_zero hw
      let γ : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun t ↦ (w.1, t)
      let T : Set ℝ := Ioi (0 : ℝ) ∩ γ ⁻¹' V
      have hT_open : IsOpen T :=
        isOpen_Ioi.inter (hV_open.preimage (continuous_const.prodMk continuous_id))
      have hwT : w.2 ∈ T := ⟨hw.1.2, hw.2⟩
      have hmaps : MapsTo γ T s := fun t ht ↦ ⟨⟨hw.1.1, ht.1⟩, ht.2⟩
      have hγ_d : HasDerivAt γ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) w.2 :=
        (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
      exact (hfd.comp_hasDerivWithinAt w.2 hγ_d.hasDerivWithinAt hmaps).hasDerivAt
        (hT_open.mem_nhds hwT)
    have hz_s : z ∈ s := ⟨hz, hzV⟩
    refine ⟨?_, ?_⟩
    · have hdz := hderiv_s z hz_s
      rw [hdz.deriv]
      exact hdz
    · have hp1_cont : ContinuousOn dval s :=
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).continuous.comp
          (continuousMultilinearCurryFin1 ℝ
            (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).continuous).comp_continuousOn
          (hps.cont 1 (by norm_num))
      have hcont_s : ContinuousWithinAt
          (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (ψ w.1) w.2) s z :=
        (hp1_cont z hz_s).congr (fun w hw ↦ (hderiv_s w hw).deriv) (hderiv_s z hz_s).deriv
      exact hcont_s.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hzV)))
  refine ⟨fun τ hτ x hx ↦ ?_, fun x hx τ hτ ↦ (hloc (x, τ) ⟨hx, hτ⟩).1,
    fun z hz ↦ (hloc z hz).2⟩
  have hpair : ContDiffWithinAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, τ)) (closure Ω) x :=
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt
  exact ((hcd (x, τ) ⟨hx, hτ⟩).of_le (by simp)).comp (s := closure Ω)
    (t := closure Ω ×ˢ Ioi (0 : ℝ)) x hpair (fun y hy ↦ ⟨hy, hτ⟩)

/-- Continuity of `s ↦ ∫ x in Ω, F s x` on `[a, b]` for jointly continuous `F` on
`[a, b] × closure Ω`. -/
theorem continuousOn_setIntegral_compact {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {a b : ℝ} {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ closure Ω)) :
    ContinuousOn (fun s ↦ ∫ x in Ω, F s x) (Icc a b) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hΩ.isBounded.measure_lt_top (μ := volume)⟩
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  let V : ℝ := volume.real Ω
  have hV_nn : 0 ≤ V := measureReal_nonneg
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hΩ.isCompact_closure).uniformContinuousOn_of_continuous hF)
    (ε / (2 * (V + 1))) (by positivity)
  obtain ⟨δ, hδ, hδ_uc⟩ := huc
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hint : ∀ r ∈ Icc a b, IntegrableOn (F r) Ω := fun r hr ↦
    ((hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨hr, hx⟩).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  rw [Real.dist_eq, ← integral_sub (hint s hs) (hint s₀ hs₀)]
  have hbd : ∀ x ∈ Ω, ‖F s x - F s₀ x‖ ≤ ε / (2 * (V + 1)) := fun x hx ↦ by
    rw [← dist_eq_norm]
    refine (hδ_uc (s, x) ⟨hs, subset_closure hx⟩ (s₀, x) ⟨hs₀, subset_closure hx⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hdist
  calc |∫ x in Ω, (F s x - F s₀ x)|
      ≤ (ε / (2 * (V + 1))) * V := by
        simpa [V, Real.norm_eq_abs, mul_comm] using
          norm_setIntegral_le_of_norm_le_const (hΩ.isBounded.measure_lt_top (μ := volume)) hbd
    _ ≤ (ε / (2 * (V + 1))) * (V + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε / 2 := by field_simp [show (0 : ℝ) < V + 1 by linarith]
    _ < ε := half_lt_self hε

/-- **Compact-subinterval scalar-duality Duhamel identity**: differentiating
`I(s) = exp(-α(t - s)) ∫_Ω w(x, s) ψ(x, d(t - s)) dx` on `[ε, t - ε]` against a classical
homogeneous Neumann heat solution `ψ` cancels the spatial Laplacian via Green's second identity. -/
theorem duhamel_subinterval_identity {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d α t : ℝ} (hd : 0 < d) (_ht : 0 < t)
    {w w_dt R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc 0 t))
    (hw_cd2 : ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, ContDiffAt ℝ 2 (fun y ↦ w y s) x)
    (hw_bc : ∀ x ∈ frontier Ω, ∀ s ∈ Ioo 0 t, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
      ⟪gradient (fun y ↦ w y s) x, ν⟫_ℝ = 0)
    (hw_dt_cont : ContinuousOn (Function.uncurry w_dt) (closure Ω ×ˢ Ioo 0 t))
    (hw_dt : ∀ x ∈ Ω, ∀ s ∈ Ioo 0 t, HasDerivAt (w x) (w_dt x s) s)
    (hR_cont : ContinuousOn (Function.uncurry R) (closure Ω ×ˢ Ioo 0 t))
    (hw_pde : ∀ x ∈ Ω, ∀ s ∈ Ioo 0 t,
      w_dt x s = d * Δ (fun y ↦ w y s) x - α * w x s + R x s)
    {φ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hψ : IsClassicalNeumannHeatSolution Ω φ₀ ψ) :
    let I : ℝ → ℝ := fun s ↦
      Real.exp (-α * (t - s)) * ∫ x in Ω, w x s * ψ x (d * (t - s))
    ContinuousOn I (Icc 0 t) ∧
    ∀ ε : ℝ, 0 < ε → ε < t / 2 →
      I (t - ε) - I ε =
        ∫ s in ε..(t - ε),
          Real.exp (-α * (t - s)) * ∫ x in Ω, R x s * ψ x (d * (t - s)) := by
  intro I
  obtain ⟨hψ_cont, -, hψ_pde, hψ_bc, -⟩ := isClassicalNeumannHeatSolution_iff.mp hψ
  obtain ⟨hψ_cd2, hψ_dt, hψ_dt_cont⟩ := classicalHeat_regularity hψ
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hΩ.isBounded.measure_lt_top (μ := volume)⟩
  let J : ℝ → ℝ := fun s ↦ ∫ x in Ω, w x s * ψ x (d * (t - s))
  have hF_cont : ContinuousOn
      (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦ w x s * ψ x (d * (t - s)))
      (Icc 0 t ×ˢ closure Ω) := by
    have hw_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w p.2 p.1)
        (Icc 0 t ×ˢ closure Ω) :=
      hw_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hψ_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ p.2 (d * (t - p.1)))
        (Icc 0 t ×ˢ closure Ω) :=
      hψ_cont.comp (continuousOn_snd.prodMk
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)))
        fun p hp ↦ ⟨hp.2, mul_nonneg hd.le (sub_nonneg.mpr hp.1.2)⟩
    exact hw_c.mul hψ_c
  have hJ_cont : ContinuousOn J (Icc 0 t) := continuousOn_setIntegral_compact hΩ hF_cont
  have hI_cont : ContinuousOn I (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      |>.continuousOn).mul hJ_cont
  refine ⟨hI_cont, fun ε hε hε_lt ↦ ?_⟩
  set a₁ : ℝ := ε / 2
  set b₁ : ℝ := t - ε / 2
  have ha₁_pos : 0 < a₁ := half_pos hε
  have hb₁_lt : b₁ < t := by dsimp [b₁]; linarith
  have hab₁ : Icc a₁ b₁ ⊆ Ioo 0 t := fun s hs ↦ ⟨ha₁_pos.trans_le hs.1, hs.2.trans_lt hb₁_lt⟩
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ w x s * ψ x (d * (t - s))
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    w_dt x s * ψ x (d * (t - s)) + w x s * (-d * deriv (ψ x) (d * (t - s)))
  have hF'_cont : ContinuousOn (Function.uncurry F') (Icc a₁ b₁ ×ˢ closure Ω) := by
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w_dt p.2 p.1)
        (Icc a₁ b₁ ×ˢ closure Ω) :=
      hw_dt_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hab₁ hp.1⟩
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ p.2 (d * (t - p.1)))
        (Icc a₁ b₁ ×ˢ closure Ω) :=
      hψ_cont.comp (continuousOn_snd.prodMk
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)))
        fun p hp ↦ ⟨hp.2, mul_nonneg hd.le (sub_nonneg.mpr (hab₁ hp.1).2.le)⟩
    have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w p.2 p.1)
        (Icc a₁ b₁ ×ˢ closure Ω) :=
      hw_cont.comp continuous_swap.continuousOn
        fun p hp ↦ ⟨hp.2, Ioo_subset_Icc_self (hab₁ hp.1)⟩
    have h4 : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (ψ p.2) (d * (t - p.1)))
        (Icc a₁ b₁ ×ˢ closure Ω) :=
      hψ_dt_cont.comp (continuousOn_snd.prodMk
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)))
        fun p hp ↦ ⟨hp.2, mul_pos hd (sub_pos.mpr (hab₁ hp.1).2)⟩
    exact (h1.mul h2).add (h3.mul (continuousOn_const.mul h4))
  obtain ⟨C_bd, hC_bd⟩ :=
    (isCompact_Icc.prod hΩ.isCompact_closure).exists_bound_of_continuousOn hF'_cont
  let g_R : ℝ → ℝ := fun s ↦
    Real.exp (-α * (t - s)) * ∫ x in Ω, R x s * ψ x (d * (t - s))
  have hgR_cont : ContinuousOn g_R (Icc ε (t - ε)) := by
    have hsub : Icc ε (t - ε) ⊆ Ioo 0 t := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hRc : ContinuousOn
        (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦ R x s * ψ x (d * (t - s)))
        (Icc ε (t - ε) ×ˢ closure Ω) := by
      have hR1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ R p.2 p.1)
          (Icc ε (t - ε) ×ˢ closure Ω) :=
        hR_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hsub hp.1⟩
      have hψ1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ p.2 (d * (t - p.1)))
          (Icc ε (t - ε) ×ˢ closure Ω) :=
        hψ_cont.comp (continuousOn_snd.prodMk
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)))
          fun p hp ↦ ⟨hp.2, mul_nonneg hd.le (sub_nonneg.mpr (hsub hp.1).2.le)⟩
      exact hR1.mul hψ1
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      |>.continuousOn).mul (continuousOn_setIntegral_compact hΩ hRc)
  have hI_deriv : ∀ s₀ ∈ Icc ε (t - ε), HasDerivAt I (g_R s₀) s₀ := fun s₀ hs₀ ↦ by
    have hs₀_ab : s₀ ∈ Ioo a₁ b₁ :=
      ⟨by dsimp [a₁]; linarith [hs₀.1], by dsimp [b₁]; linarith [hs₀.2]⟩
    have hs₀_0t : s₀ ∈ Ioo 0 t := hab₁ (Ioo_subset_Icc_self hs₀_ab)
    have hnhds : Icc a₁ b₁ ∈ 𝓝 s₀ := Icc_mem_nhds hs₀_ab.1 hs₀_ab.2
    have hJ_d : HasDerivAt J (∫ x in Ω, F' s₀ x) s₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
        (F := F) (F' := F') (bound := fun _ ↦ C_bd) hnhds ?_ ?_ ?_ ?_
        (integrable_const C_bd) ?_).2
      · filter_upwards [hnhds] with s hs
        exact ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨Ioo_subset_Icc_self (hab₁ hs), hx⟩).integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure |>.aestronglyMeasurable
      · exact ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨Ioo_subset_Icc_self hs₀_0t, hx⟩).integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure
      · exact ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨Ioo_subset_Icc_self hs₀_ab, hx⟩).integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure |>.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx s hs
        exact hC_bd (s, x) ⟨hs, subset_closure hx⟩
      · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx s hs
        have hs_0t : s ∈ Ioo 0 t := hab₁ hs
        have hlin : HasDerivAt (fun r : ℝ ↦ d * (t - r)) (-d) s :=
          (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul d).congr_deriv (by ring)
        have hψ_s : HasDerivAt (fun r ↦ ψ x (d * (t - r)))
            (-d * deriv (ψ x) (d * (t - s))) s :=
          (((hψ_dt x (subset_closure hx) (d * (t - s))
            (mul_pos hd (sub_pos.mpr hs_0t.2))).comp s hlin)).congr_deriv (by ring)
        exact (hw_dt x hx s hs_0t).mul hψ_s
    have hτ_pos : 0 < d * (t - s₀) := mul_pos hd (sub_pos.mpr hs₀_0t.2)
    obtain ⟨ψ_ext, hψ_ext_cd, heq_ψ⟩ :=
      exists_ambient_contDiff_two_of_contDiffWithinAt_closure hn hΩ
        (hψ_cd2 (d * (t - s₀)) hτ_pos)
    have hgreen_ext := greenSecond_slices_zeroNeumann hn hΩ
      (hw_cd2 s₀ hs₀_0t) (fun _ _ ↦ hψ_ext_cd.contDiffAt)
      (fun x hx ν hν ↦ hw_bc x hx s₀ hs₀_0t ν hν)
      (fun x hx ν hν ↦ inner_gradient_eq_zero_of_eqOn_closure_hasDerivWithinAt
        hψ_ext_cd heq_ψ hx hν (hψ_bc x hx (d * (t - s₀)) hτ_pos ν hν))
    have hgreen : ∫ x in Ω, Δ (fun y ↦ w y s₀) x * ψ x (d * (t - s₀)) =
        ∫ x in Ω, w x s₀ * Δ (fun y ↦ ψ y (d * (t - s₀))) x := by
      calc ∫ x in Ω, Δ (fun y ↦ w y s₀) x * ψ x (d * (t - s₀))
          = ∫ x in Ω, Δ (fun y ↦ w y s₀) x * ψ_ext x :=
            setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
              rw [heq_ψ (subset_closure hx)]
        _ = ∫ x in Ω, w x s₀ * Δ ψ_ext x := hgreen_ext
        _ = ∫ x in Ω, w x s₀ * Δ (fun y ↦ ψ y (d * (t - s₀))) x :=
            setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
              rw [(eq_grad_and_lap_of_eqOn_closure hΩ.isOpen hψ_ext_cd heq_ψ hx).2]
    have hF'_eq : ∫ x in Ω, F' s₀ x =
        -α * J s₀ + ∫ x in Ω, R x s₀ * ψ x (d * (t - s₀)) := by
      let f₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ d * (Δ (fun y ↦ w y s₀) x * ψ x (d * (t - s₀)))
      let f₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ d * (w x s₀ * Δ (fun y ↦ ψ y (d * (t - s₀))) x)
      let f₃ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ -α * (w x s₀ * ψ x (d * (t - s₀)))
      let f₄ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ R x s₀ * ψ x (d * (t - s₀))
      have hcongr : EqOn (F' s₀) (fun x ↦ (f₁ - f₂) x + (f₃ + f₄) x) Ω :=
        fun x hx ↦ by
          dsimp only [F', f₁, f₂, f₃, f₄, Pi.sub_apply, Pi.add_apply]
          rw [hw_pde x hx s₀ hs₀_0t, hψ_pde x hx (d * (t - s₀)) hτ_pos]
          ring
      obtain ⟨w_ext, Ww, hw_ext_cd, hWw_open, hcl_Ww, heq_w⟩ :=
        exists_ambient_contDiff_eq_on_closure 2 (hw_cd2 s₀ hs₀_0t)
      have hint_lap1 : IntegrableOn f₁ Ω := by
        have hc : Continuous fun x ↦ d * (Δ w_ext x * ψ_ext x) :=
          continuous_const.mul (hw_ext_cd.continuous_laplacian.mul hψ_ext_cd.continuous)
        refine (hc.continuousOn.integrableOn_compact hΩ.isCompact_closure |>.mono_set
          subset_closure).congr_fun (fun x hx ↦ ?_) hΩ.isOpen.measurableSet
        have h1 := (eq_grad_and_lap_of_eqOn_open hWw_open hw_ext_cd
          heq_w (hcl_Ww (subset_closure hx)) (hw_cd2 s₀ hs₀_0t x (subset_closure hx))).2
        dsimp only [f₁]
        rw [h1, heq_ψ (subset_closure hx)]
      have hint_lap2 : IntegrableOn f₂ Ω := by
        have hc : Continuous fun x ↦ d * (w_ext x * Δ ψ_ext x) :=
          continuous_const.mul (hw_ext_cd.continuous.mul hψ_ext_cd.continuous_laplacian)
        refine (hc.continuousOn.integrableOn_compact hΩ.isCompact_closure |>.mono_set
          subset_closure).congr_fun (fun x hx ↦ ?_) hΩ.isOpen.measurableSet
        have h2 := (eq_grad_and_lap_of_eqOn_closure hΩ.isOpen hψ_ext_cd heq_ψ hx).2
        dsimp only [f₂]
        rw [heq_w (hcl_Ww (subset_closure hx)), h2]
      have hint_wψ : IntegrableOn f₃ Ω :=
        (((continuousOn_const.mul ((hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, Ioo_subset_Icc_self hs₀_0t⟩).mul
          (hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hτ_pos.le⟩)))).integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure
      have hint_Rψ : IntegrableOn f₄ Ω :=
        ((((hR_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, hs₀_0t⟩).mul
          (hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hτ_pos.le⟩))).integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hcongr,
        integral_add (hint_lap1.sub hint_lap2) (hint_wψ.add hint_Rψ)]
      change (∫ a in Ω, f₁ a - f₂ a) + ∫ a in Ω, f₃ a + f₄ a = _
      rw [integral_sub hint_lap1 hint_lap2, integral_add hint_wψ hint_Rψ]
      dsimp only [f₁, f₂, f₃, f₄, J]
      rw [integral_const_mul, integral_const_mul, integral_const_mul, hgreen, sub_self, zero_add]
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-α * (t - s)))
        (α * Real.exp (-α * (t - s₀))) s₀ := by
      have hl : HasDerivAt (fun s : ℝ ↦ -α * (t - s)) α s₀ :=
        (((hasDerivAt_const s₀ t).sub (hasDerivAt_id s₀)).const_mul (-α)).congr_deriv (by ring)
      exact hl.exp.congr_deriv (by ring)
    refine (hexp_d.mul hJ_d).congr_deriv ?_
    rw [hF'_eq]
    dsimp only [g_R, J]
    ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hI_deriv s (by rwa [Set.uIcc_of_le (by linarith)] at hs))
    (hgR_cont.intervalIntegrable_of_Icc (μ := volume) (by linarith))).symm

/-- Nonnegativity preservation of classical homogeneous Neumann heat solutions. -/
theorem neumannHeat_nonneg {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {φ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hψ : IsClassicalNeumannHeatSolution Ω φ₀ ψ)
    (hφ₀_nn : ∀ x ∈ closure Ω, 0 ≤ φ₀ x) :
    ∀ x ∈ closure Ω, ∀ τ : ℝ, 0 ≤ τ → 0 ≤ ψ x τ := by
  obtain ⟨hψ_cont, -, hψ_pde, hψ_bc, hψ_init⟩ := isClassicalNeumannHeatSolution_iff.mp hψ
  obtain ⟨hψ_cd2, hψ_dt, -⟩ := classicalHeat_regularity hψ
  intro x hx τ hτ
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · rw [hψ_init x hx]; exact hφ₀_nn x hx
  · have hex : ∀ s ∈ Ioc (0 : ℝ) τ, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 2 f ∧ EqOn f (fun y ↦ ψ y s) (closure Ω) := fun s hs ↦
      exists_ambient_contDiff_two_of_contDiffWithinAt_closure hn hΩ (hψ_cd2 s hs.1)
    let ψ_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      if hs : s ∈ Ioc (0 : ℝ) τ then Classical.choose (hex s hs) y else ψ y s
    have hψ_ext_slice : ∀ s (hs : s ∈ Ioc (0 : ℝ) τ),
        (fun y ↦ ψ_ext y s) = Classical.choose (hex s hs) := fun s hs ↦ by
      ext y; simp only [ψ_ext, dite_eq_left hs]
    have hψ_ext_eq : ∀ y ∈ closure Ω, ∀ s : ℝ, ψ_ext y s = ψ y s := fun y hy s ↦ by
      by_cases hs : s ∈ Ioc (0 : ℝ) τ
      · simp only [ψ_ext, dite_eq_left hs]; exact (Classical.choose_spec (hex s hs)).2 hy
      · simp only [ψ_ext, dite_eq_right hs]
    have hψ_ext_fun : ∀ y ∈ closure Ω, ψ_ext y = ψ y := fun y hy ↦
      funext fun s ↦ hψ_ext_eq y hy s
    have hnn := parabolic_neumann_drift_min_nonneg hn hΩ
      (t₀ := 0) (T := τ) (A := 1) (B := 0) (L := 0)
      (α := fun _ _ ↦ 1) (b := 0) (v := ψ_ext)
      (fun _ _ _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp)
      ((hψ_cont.mono (prod_mono_right Icc_subset_Ici_self)).congr fun p hp ↦
        hψ_ext_eq p.1 hp.1 p.2)
      (fun y hy s hs ↦ by
        rw [hψ_ext_fun y (subset_closure hy)]
        exact (hψ_dt y (subset_closure hy) s hs.1).differentiableAt)
      (fun s hs y _ ↦ by
        rw [hψ_ext_slice s hs]
        exact (Classical.choose_spec (hex s hs)).1.contDiffAt)
      (fun s hs y _ ↦ by
        rw [hψ_ext_slice s hs]
        exact (Classical.choose_spec (hex s hs)).1.differentiable (by norm_num) y)
      (fun y hy s hs _ ↦ by
        rw [hψ_ext_fun y (subset_closure hy), hψ_ext_slice s hs,
          (eq_grad_and_lap_of_eqOn_closure hΩ.isOpen (Classical.choose_spec (hex s hs)).1
            (Classical.choose_spec (hex s hs)).2 hy).2]
        simpa using (hψ_pde y hy s hs.1).ge)
      (fun y hy s hs _ ν hν ↦ by
        rw [hψ_ext_slice s hs]
        exact (inner_gradient_eq_zero_of_eqOn_closure_hasDerivWithinAt
          (Classical.choose_spec (hex s hs)).1 (Classical.choose_spec (hex s hs)).2 hy hν
          (hψ_bc y hy s hs.1 ν hν)).le)
      (fun y hy ↦ by rw [hψ_ext_eq y hy 0, hψ_init y hy]; exact hφ₀_nn y hy)
      x hx τ ⟨hτ_pos.le, le_rfl⟩
    rwa [hψ_ext_eq x hx τ] at hnn

/-- Self-adjoint `L²(Ω)` pairing symmetry between classical homogeneous Neumann heat solutions. -/
theorem neumannHeat_symm_pairing {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {u₀ φ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalNeumannHeatSolution Ω u₀ u)
    (hψ : IsClassicalNeumannHeatSolution Ω φ₀ ψ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in Ω, u x τ * φ₀ x = ∫ x in Ω, u₀ x * ψ x τ := by
  obtain ⟨hu_cont, -, hu_pde, hu_bc, hu_init⟩ := isClassicalNeumannHeatSolution_iff.mp hu
  obtain ⟨-, -, -, -, hψ_init⟩ := isClassicalNeumannHeatSolution_iff.mp hψ
  obtain ⟨hu_cd2, hu_dt, hu_dt_cont⟩ := classicalHeat_regularity hu
  have hex : ∀ s ∈ Ioo (0 : ℝ) τ, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 f ∧ EqOn f (fun y ↦ u y s) (closure Ω) := fun s hs ↦
    exists_ambient_contDiff_two_of_contDiffWithinAt_closure hn hΩ (hu_cd2 s hs.1)
  let u_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    if hs : s ∈ Ioo (0 : ℝ) τ then Classical.choose (hex s hs) y else u y s
  have hu_ext_slice : ∀ s (hs : s ∈ Ioo (0 : ℝ) τ),
      (fun y ↦ u_ext y s) = Classical.choose (hex s hs) := fun s hs ↦ by
    ext y; simp only [u_ext, dite_eq_left hs]
  have hu_ext_eq : ∀ y ∈ closure Ω, ∀ s : ℝ, u_ext y s = u y s := fun y hy s ↦ by
    by_cases hs : s ∈ Ioo (0 : ℝ) τ
    · simp only [u_ext, dite_eq_left hs]; exact (Classical.choose_spec (hex s hs)).2 hy
    · simp only [u_ext, dite_eq_right hs]
  have hu_ext_fun : ∀ y ∈ closure Ω, u_ext y = u y := fun y hy ↦
    funext fun s ↦ hu_ext_eq y hy s
  obtain ⟨hI_cont, hI_ftc⟩ := duhamel_subinterval_identity hn hΩ zero_lt_one hτ
    (α := 0) (w := u_ext) (w_dt := fun x s ↦ deriv (u x) s) (R := fun _ _ ↦ 0)
    ((hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).congr fun p hp ↦
      hu_ext_eq p.1 hp.1 p.2)
    (fun s hs _ _ ↦ by
      rw [hu_ext_slice s hs]
      exact (Classical.choose_spec (hex s hs)).1.contDiffAt)
    (fun x hx s hs ν hν ↦ by
      rw [hu_ext_slice s hs]
      exact inner_gradient_eq_zero_of_eqOn_closure_hasDerivWithinAt
        (Classical.choose_spec (hex s hs)).1 (Classical.choose_spec (hex s hs)).2 hx hν
        (hu_bc x hx s hs.1 ν hν))
    (hu_dt_cont.mono (prod_mono_right Ioo_subset_Ioi_self))
    (fun x hx s hs ↦ by
      rw [hu_ext_fun x (subset_closure hx)]
      exact hu_dt x (subset_closure hx) s hs.1)
    continuousOn_const
    (fun x hx s hs ↦ by
      rw [hu_ext_slice s hs,
        (eq_grad_and_lap_of_eqOn_closure hΩ.isOpen (Classical.choose_spec (hex s hs)).1
          (Classical.choose_spec (hex s hs)).2 hx).2]
      simp [hu_pde x hx s hs.1]) hψ
  let I : ℝ → ℝ := fun s ↦
    Real.exp (-(0 : ℝ) * (τ - s)) * ∫ x in Ω, u_ext x s * ψ x (1 * (τ - s))
  have hdiff_zero : ∀ᶠ ε : ℝ in 𝓝[>] 0, I (τ - ε) - I ε = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hτ)] with ε hε
    simpa [I] using hI_ftc ε hε.1 hε.2
  have ht_left : Tendsto (fun ε ↦ I (τ - ε)) (𝓝[>] 0) (𝓝 (I τ)) := by
    have hcomp : ContinuousOn (fun ε ↦ I (τ - ε)) (Icc 0 τ) :=
      hI_cont.comp (continuousOn_const.sub continuousOn_id)
        fun ε hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩
    simpa only [sub_zero] using ((hcomp 0 ⟨le_rfl, hτ.le⟩).mono Ioo_subset_Icc_self
      |>.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hτ)).tendsto
  have ht_right : Tendsto I (𝓝[>] 0) (𝓝 (I 0)) :=
    (hI_cont 0 ⟨le_rfl, hτ.le⟩).mono Ioo_subset_Icc_self |>.mono_of_mem_nhdsWithin
      (Ioo_mem_nhdsGT hτ)
  have heq : I τ - I 0 = 0 :=
    tendsto_nhds_unique ((ht_left.sub ht_right).congr' hdiff_zero) tendsto_const_nhds
  have hIτ : I τ = ∫ x in Ω, u x τ * φ₀ x := by
    dsimp only [I]
    simp only [neg_zero, Real.exp_zero, one_mul, sub_self, mul_zero]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [hu_ext_eq x (subset_closure hx) τ, hψ_init x (subset_closure hx)]
  have hI0 : I 0 = ∫ x in Ω, u₀ x * ψ x τ := by
    dsimp only [I]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sub_zero]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [hu_ext_eq x (subset_closure hx) 0, hu_init x (subset_closure hx)]
  linarith

/-- Spatial mass conservation `∫_Ω ψ(x, τ) dx = ∫_Ω φ₀(x) dx` for classical homogeneous Neumann
heat solutions. -/
theorem neumannHeat_mass_conservation {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {φ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hψ : IsClassicalNeumannHeatSolution Ω φ₀ ψ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in Ω, ψ x τ = ∫ x in Ω, φ₀ x := by
  have hone : IsClassicalNeumannHeatSolution Ω (fun _ ↦ 1) (fun _ _ ↦ 1) :=
    isClassicalNeumannHeatSolution_iff.mpr
      ⟨continuousOn_const, fun _ _ ↦ contDiffWithinAt_const,
       fun _ _ _ _ ↦ by simp [InnerProductSpace.laplacian_const],
       fun _ _ _ _ _ _ ↦ hasDerivWithinAt_const _ _ _, fun _ _ ↦ rfl⟩
  have hsym := neumannHeat_symm_pairing hn hΩ hone hψ hτ
  simpa only [one_mul] using hsym.symm

end NeumannHeatAndPairing

/-! ### Section 3: `L^p`–`L^{q'}` Hölder Bounds, Power Norms, and Duhamel Kernel Integrals -/

section LpAndKernelHelpers

/-- Vector-valued `L^p`–`L^q` Hölder inequality for Euclidean inner-product integrals on `Ω`. -/
theorem abs_integral_inner_le_lp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (W : Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
    (G : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω)) :
    |∫ x in Ω, ⟪W x, G x⟫_ℝ| ≤ ‖W‖ * ‖G‖ := by
  let μ := volume.restrict Ω
  have h1 : ‖∫ x, ⟪W x, G x⟫_ℝ ∂μ‖ₑ ≤ eLpNorm (fun x ↦ ⟪W x, G x⟫_ℝ) 1 μ :=
    (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
  have h2 : eLpNorm (fun x ↦ ⟪W x, G x⟫_ℝ) 1 μ ≤ 1 * eLpNorm W p μ * eLpNorm G q μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b ↦ ⟪a, b⟫_ℝ) 1
      continuous_inner (Lp.memLp W).aestronglyMeasurable (Lp.memLp G).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simpa [one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm (W x) (G x))
  rw [one_mul] at h2
  have hfin : eLpNorm W p μ * eLpNorm G q μ ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp W).eLpNorm_lt_top.ne (Lp.memLp G).eLpNorm_lt_top.ne
  have h3 := ENNReal.toReal_mono hfin (h1.trans h2)
  rwa [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] at h3

/-- For nonnegative `φ ∈ C⁰(closure Ω)`, `‖continuousOnClosureToLp Ω 1 φ‖ = ∫ x in Ω, φ x`. -/
theorem norm_continuousOnClosureToLp_one_nonneg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (closure Ω))
    (hφ_nn : ∀ x ∈ Ω, 0 ≤ φ x) :
    ‖continuousOnClosureToLp Ω 1 φ‖ = ∫ x in Ω, φ x := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hΩb.measure_lt_top (μ := volume)⟩
  let μ := volume.restrict Ω
  let f := continuousOnClosureToLp Ω 1 φ
  have hae := coeFn_continuousOnClosureToLp hΩm hΩb 1 hφ
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.memLp f).aestronglyMeasurable]
  have hlint : ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (φ x) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae, ae_restrict_mem hΩm] with x hx hxΩ
    rw [hx, Real.eNorm_eq_ofReal (hφ_nn x hxΩ)]
  have hint : Integrable φ μ :=
    (memLp_of_continuousOn_closure hΩm hΩb 1 hφ).integrable le_rfl
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem hΩm).mono fun x hx ↦ hφ_nn x hx),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae
      ((ae_restrict_mem hΩm).mono fun x hx ↦ hφ_nn x hx))]

/-- For `1 ≤ r` and `V ∈ C⁰(closure Ω, ℝⁿ)`,
`‖continuousOnClosureVecToLp Ω (ENNReal.ofReal r) V‖ ^ r = ∫ x in Ω, ‖V x‖ ^ r`. -/
theorem norm_rpow_continuousOnClosureVecToLp {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {r : ℝ} (hr : 1 ≤ r) {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContinuousOn V (closure Ω)) :
    ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal r) V‖ ^ r =
      ∫ x in Ω, ‖V x‖ ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set rnn : ℝ≥0∞ := ENNReal.ofReal r
  have hr_ne0 : rnn ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_net : rnn ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_tr : rnn.toReal = r := ENNReal.toReal_ofReal hr_pos.le
  let μ := volume.restrict Ω
  let f := continuousOnClosureVecToLp Ω rnn V
  have hae := coeFn_continuousOnClosureVecToLp hΩm hΩb rnn hV
  have hcont_pow : ContinuousOn (fun x ↦ ‖V x‖ ^ r) (closure Ω) :=
    (hV.norm).rpow_const fun _ _ ↦ Or.inr hr_pos.le
  have hint_pow : IntegrableOn (fun x ↦ ‖V x‖ ^ r) Ω :=
    (hcont_pow.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ x in Ω, ‖V x‖ ^ r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_pow
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  rw [Lp.norm_def, ENNReal.toReal_rpow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_net (Lp.memLp f).aestronglyMeasurable,
    ← ENNReal.rpow_mul, hr_tr, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, hlint,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private lemma exists_testFunction_approx_of_regular {n : ℕ}
    {Ωo : Opens (EuclideanSpace ℝ (Fin n))} (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqt : q ≠ ⊤)
    (μΩ : Measure Ωo) [μΩ.Regular]
    (w : Lp (EuclideanSpace ℝ (Fin n)) q μΩ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(Ωo, EuclideanSpace ℝ (Fin n)), dist w (TestFunction.toLp q μΩ φ) < ε := by
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    (TestFunction.denseRange_toLp (n := (⊤ : ℕ∞))
      (F := EuclideanSpace ℝ (Fin n)) (p := q) (μ := μΩ) hqt w) ε hε
  exact ⟨φ, hdist⟩

/-- Density of `𝓓(⟨Ω, hΩo⟩, ℝⁿ)` in `Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω)` for
`1 ≤ q < ⊤`. -/
theorem exists_testFunction_approx_vecLp_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqt : q < ⊤)
    (V : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(⟨Ω, hΩo⟩, EuclideanSpace ℝ (Fin n)),
      ‖V - TestFunction.ambientToLp q (volume.restrict Ω) φ‖ < ε := by
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  let μΩ : Measure Ωo := volume.comap (Subtype.val : Ωo → EuclideanSpace ℝ (Fin n))
  have hmp : MeasurePreserving (Subtype.val : Ωo → EuclideanSpace ℝ (Fin n)) μΩ μ :=
    ⟨continuous_subtype_val.measurable, map_comap_subtype_coe hΩo.measurableSet volume⟩
  have hreg : μΩ.Regular := Measure.Regular.comap' volume hΩo.isOpenEmbedding_subtypeVal
  let L : Lp (EuclideanSpace ℝ (Fin n)) q μ →ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin n)) q μΩ :=
    Lp.compMeasurePreservingₗᵢ ℝ Subtype.val hmp
  obtain ⟨φ, hdist⟩ :=
    @exists_testFunction_approx_of_regular n Ωo q ‹_› hqt.ne μΩ hreg (L V) ε hε
  refine ⟨φ, ?_⟩
  have hLφ : L (TestFunction.ambientToLp q μ φ) = TestFunction.toLp q μΩ φ := by
    rw [Lp.ext_iff]
    have h1 : (L (TestFunction.ambientToLp q μ φ) : Ωo → EuclideanSpace ℝ (Fin n))
        =ᵐ[μΩ] (TestFunction.ambientToLp q μ φ : _ → _) ∘ Subtype.val :=
      Lp.coeFn_compMeasurePreserving _ hmp
    have h2 : ((TestFunction.ambientToLp q μ φ : _ → _) ∘ Subtype.val)
        =ᵐ[μΩ] fun x : Ωo ↦ φ x :=
      hmp.quasiMeasurePreserving.ae_eq_comp (TestFunction.coeFn_ambientToLp φ)
    exact (h1.trans h2).trans (TestFunction.coeFn_toLp φ).symm
  rwa [← dist_eq_norm, ← L.dist_map, hLφ]

/-- Unified short-time and horizon-independent bound on the Winkler–Cao Duhamel kernel integral
over `[ε, t - ε]` for `0 < d`, `β < 1`, `0 < lam₁`, and `0 ≤ α`. -/
theorem subinterval_kernel_integral_le {d β lam₁ α t ε : ℝ}
    (hd : 0 < d) (hβ : β < 1) (hlam₁ : 0 < lam₁) (hα : 0 ≤ α)
    (hε : 0 < ε) (hε_lt : ε < t / 2) :
    ∫ s in ε..(t - ε),
        Real.exp (-α * (t - s)) *
          ((1 + (d * (t - s)) ^ (-β)) * Real.exp (-lam₁ * (d * (t - s)))) ≤
      min (t + d ^ (-β) * (t ^ (1 - β) / (1 - β)))
        (d⁻¹ * duhamelKernelIntegral β lam₁) := by
  have hle_ab : ε ≤ t - ε := by linarith
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ
  let K_full : ℝ → ℝ := fun s ↦
    Real.exp (-α * (t - s)) *
      ((1 + (d * (t - s)) ^ (-β)) * Real.exp (-lam₁ * (d * (t - s))))
  have hsub_pos : ∀ s ∈ Icc ε (t - ε), d * (t - s) ≠ 0 :=
    fun s hs ↦ (mul_pos hd (by linarith [hs.2])).ne'
  have hK_cont : ContinuousOn K_full (Icc ε (t - ε)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      |>.continuousOn).mul
      ((continuousOn_const.add ((continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id)).rpow_const fun s hs ↦ Or.inl (hsub_pos s hs))).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn)
  refine le_min ?_ ?_
  · let K_short : ℝ → ℝ := fun s ↦ 1 + d ^ (-β) * (t - s) ^ (-β)
    have hts_ne : ∀ s ∈ Icc ε (t - ε), t - s ≠ 0 := fun s hs ↦ by linarith [hs.2]
    have hKs_cont : ContinuousOn K_short (Icc ε (t - ε)) :=
      continuousOn_const.add (continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ Or.inl (hts_ne s hs)))
    have hmono : ∀ s ∈ Icc ε (t - ε), K_full s ≤ K_short s := fun s hs ↦ by
      have hts_pos : 0 < t - s := by linarith [hs.2]
      have he1 : Real.exp (-α * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he2 : Real.exp (-lam₁ * (d * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hd hts_pos])
      dsimp only [K_full, K_short]
      rw [Real.mul_rpow hd.le hts_pos.le]
      have hpos_fac : 0 ≤ 1 + d ^ (-β) * (t - s) ^ (-β) := by positivity
      calc Real.exp (-α * (t - s)) *
              ((1 + d ^ (-β) * (t - s) ^ (-β)) * Real.exp (-lam₁ * (d * (t - s))))
          ≤ 1 * ((1 + d ^ (-β) * (t - s) ^ (-β)) * 1) :=
            mul_le_mul he1 (mul_le_mul_of_nonneg_left he2 hpos_fac) (by positivity) zero_le_one
        _ = 1 + d ^ (-β) * (t - s) ^ (-β) := by ring
    have hint1 := intervalIntegral.integral_mono_on hle_ab
      (hK_cont.intervalIntegrable_of_Icc (μ := volume) hle_ab)
      (hKs_cont.intervalIntegrable_of_Icc (μ := volume) hle_ab) hmono
    let P : ℝ → ℝ := fun s ↦ s - d ^ (-β) * ((t - s) ^ (1 - β) / (1 - β))
    have hP_deriv : ∀ s ∈ Icc ε (t - ε), HasDerivAt P (K_short s) s := fun s hs ↦ by
      have hts_pos : 0 < t - s := by linarith [hs.2]
      have hd_sub : HasDerivAt (fun r ↦ t - r) (-1) s :=
        ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hd_pow : HasDerivAt (fun r ↦ (t - r) ^ (1 - β))
          ((1 - β) * (t - s) ^ (1 - β - 1) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hts_pos.ne')).comp s hd_sub
      have hd_div : HasDerivAt (fun r ↦ d ^ (-β) * ((t - r) ^ (1 - β) / (1 - β)))
          (-(d ^ (-β) * (t - s) ^ (-β))) s := by
        refine ((hd_pow.div_const (1 - β)).const_mul (d ^ (-β))).congr_deriv ?_
        rw [show 1 - β - 1 = -β by ring]
        field_simp [h1mβ.ne']
      exact ((hasDerivAt_id s).sub hd_div).congr_deriv (by dsimp only [K_short]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hP_deriv s (by rwa [Set.uIcc_of_le hle_ab] at hs))
      (hKs_cont.intervalIntegrable_of_Icc (μ := volume) hle_ab)
    rw [hftc] at hint1
    dsimp only [P] at hint1
    have hrem1 : 0 ≤ d ^ (-β) * (ε ^ (1 - β) / (1 - β)) := by positivity
    have hrem2 : (t - ε) ^ (1 - β) ≤ t ^ (1 - β) :=
      Real.rpow_le_rpow (by linarith) (by linarith) h1mβ.le
    have hrem3 : d ^ (-β) * ((t - ε) ^ (1 - β) / (1 - β)) ≤
        d ^ (-β) * (t ^ (1 - β) / (1 - β)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrem2 h1mβ.le) (by positivity)
    have hts : t - (t - ε) = ε := by ring
    rw [hts] at hint1
    linarith
  · let g_wc : ℝ → ℝ := fun u ↦ (1 + u ^ (-β)) * Real.exp (-lam₁ * u)
    have hK_le : ∀ s ∈ Icc ε (t - ε), K_full s ≤ g_wc (d * (t - s)) := fun s hs ↦ by
      have hts_pos : 0 < t - s := by linarith [hs.2]
      have he1 : Real.exp (-α * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      dsimp only [K_full, g_wc]
      exact mul_le_of_le_one_left (by positivity) he1
    have hg_cont : ContinuousOn (fun s ↦ g_wc (d * (t - s))) (Icc ε (t - ε)) :=
      ((continuousOn_const.add ((continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id)).rpow_const fun s hs ↦
          Or.inl (hsub_pos s hs))).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn)
    have hint1 := intervalIntegral.integral_mono_on hle_ab
      (hK_cont.intervalIntegrable_of_Icc (μ := volume) hle_ab)
      (hg_cont.intervalIntegrable_of_Icc (μ := volume) hle_ab) hK_le
    have hsub1 := intervalIntegral.integral_comp_sub_left (fun r ↦ g_wc (d * r)) t
      (a := ε) (b := t - ε)
    have hts1 : t - (t - ε) = ε := by ring
    rw [hts1] at hsub1
    have hsub2 := intervalIntegral.integral_comp_mul_left g_wc hd.ne' (a := ε) (b := t - ε)
    rw [smul_eq_mul] at hsub2
    rw [hsub1, hsub2, intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hle_ab hd.le)]
      at hint1
    have hset_le : ∫ u in Ioc (d * ε) (d * (t - ε)), g_wc u ≤
        duhamelKernelIntegral β lam₁ := by
      rw [← integral_Ioi_one_add_rpow_neg_mul_exp_neg hβ hlam₁]
      exact setIntegral_mono_set
        (integrableOn_one_add_rpow_neg_mul_exp_neg hβ hlam₁)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by dsimp [g_wc]; positivity)
        (Eventually.of_forall fun u hu ↦ lt_of_lt_of_le (mul_pos hd hε) hu.1.le)
    exact hint1.trans (mul_le_mul_of_nonneg_left hset_le (inv_nonneg.mpr hd.le))

end LpAndKernelHelpers

end PaperLib.Analysis.PDE

end
