/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BoccardoGallouet

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import PaperLib.MeasureTheory.Function.VitaliConvergence

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

/-!
# Capacity Cutoffs and Regular Decomposition of Singular Measures

Smooth Urysohn cutoffs, inner-regular compact supports for mutually singular $p$-capacity
concentrated measures, and small-energy $C_c^\infty$ cutoffs around compact sets of zero relative
Sobolev $p$-capacity, used in the localized singular-support estimates of the
Dal Maso–Murat–Orsina–Prignet renormalized stability proof.

## Main declarations

* `TauCeti.PDE.deriv_smoothTransition_nonneg`: nonnegativity of `deriv Real.smoothTransition`.
* `TauCeti.PDE.exists_deriv_smTrans_bound`: uniform global bound on
  `‖deriv Real.smoothTransition t‖`.
* `TauCeti.PDE.exists_smoothUrysohn_of_isCompact_subset_isOpen`: smooth Urysohn cutoff in
  `C_c^∞(U)` taking values in `[0, 1]` and equal to `1` on a compact subset `K ⊆ U`.
* `TauCeti.PDE.exists_disjoint_compact_cap_zero_of_signedCapacityDecomp`: disjoint zero-capacity
  compact subsets capturing almost all mass of the singular parts `μsPos` and `μsNeg`.
* `TauCeti.PDE.exists_smoothCutoff_of_compact_cap_zero`: small-energy smooth cutoff around a
  zero-capacity compact set controlling `∫_Ω ‖∇ψ‖^p`, `∫_Ω |f| ψ`, and `∫_Ω ‖g‖^{p'} ψ`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.MeasureTheory

/-! ### 1. Smooth Transition Derivative Properties and Smooth Urysohn Cutoffs -/

section SmoothUrysohn

variable {N : ℕ}

/-- The derivative of `Real.smoothTransition` is everywhere nonnegative. -/
theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    (hcd.differentiable (by simp) t).hasDerivAt
  have hlim := hasDerivAt_iff_tendsto_slope.mp hd
  have hpos : Tendsto (slope Real.smoothTransition t) (𝓝[>] t)
      (𝓝 (deriv Real.smoothTransition t)) :=
    hlim.mono_left (nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy)
  refine ge_of_tendsto hpos (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (Real.smoothTransition.monotone hy.le))
    (sub_pos.mpr hy).le

/-- Uniform global bound on `‖deriv Real.smoothTransition t‖`. -/
theorem exists_deriv_smTrans_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 1, by positivity, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM₀ t ht).trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      rcases lt_or_ge t 0 with hlt | hge
      · refine (Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
            Real.smoothTransition.zero_of_nonpos (le_of_lt hs))).trans (deriv_const t (0 : ℝ))
      · have hgt : 1 < t := lt_of_not_ge fun hle ↦ ht ⟨hge, hle⟩
        refine (Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
            Real.smoothTransition.one_of_one_le (le_of_lt hs))).trans (deriv_const t (1 : ℝ))
    rw [hzero, norm_zero]
    positivity

/-- Smooth Urysohn cutoff: given a compact set `K` contained in an open set `U ⊆ ℝ^N`, there
exists `χ ∈ C_c^∞(U)` taking values in `[0, 1]` and identically `1` on `K`. -/
theorem exists_smoothUrysohn_of_isCompact_subset_isOpen
    {K U : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ K, χ x = 1) := by
  have hloc : ∀ x : K, ∃ f : EuclideanSpace ℝ (Fin N) → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ f x.1 = 1 := fun x ↦ by
    obtain ⟨f, hts, hcs, hcd, hrng, hfx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds (hKU x.2))
    exact ⟨f, hts, hcs, hcd, fun y ↦ hrng ⟨y, rfl⟩, hfx⟩
  choose f hts hcs hcd hbdd hfx using hloc
  let V : K → Set (EuclideanSpace ℝ (Fin N)) := fun x ↦ {y | (1 / 2 : ℝ) < f x y}
  have hV_open : ∀ x : K, IsOpen (V x) := fun x ↦
    isOpen_lt continuous_const (hcd x).continuous
  have hK_cov : K ⊆ ⋃ x : K, V x := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, by
      change (1 / 2 : ℝ) < f ⟨y, hy⟩ y; rw [hfx ⟨y, hy⟩]; norm_num⟩
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover V hV_open hK_cov
  let g : K → EuclideanSpace ℝ (Fin N) → ℝ := fun x y ↦ 2 * f x y
  let S : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ∑ x ∈ s, g x y
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S :=
    ContDiff.sum fun x _ ↦ contDiff_const.mul (hcd x)
  have hS_cs : HasCompactSupport S := by
    have hEq : S = ∑ x ∈ s, g x := by ext y; simp [S]
    rw [hEq]
    exact HasCompactSupport.finset_sum fun x _ ↦ (hcs x).mul_left
  have hS_ts : tsupport S ⊆ U := by
    let C : Set (EuclideanSpace ℝ (Fin N)) := ⋃ x ∈ s, tsupport (f x)
    have hC_closed : IsClosed C := s.finite_toSet.isClosed_biUnion fun x _ ↦ isClosed_closure
    have hC_sub : C ⊆ U := iUnion₂_subset fun x _ ↦ hts x
    have hsupp_sub : Function.support S ⊆ C := fun y hy ↦ by
      by_contra hnot
      refine hy ?_
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have h0 : f x y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (mem_biUnion hx hmem)
      simp only [g, h0, mul_zero]
    exact (hC_closed.closure_subset_iff.mpr hsupp_sub).trans hC_sub
  let χ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.smoothTransition (S y)
  have hsupp : Function.support χ ⊆ Function.support S := fun y hy ↦ by
    simp only [Function.mem_support, ne_eq, χ] at hy ⊢
    exact fun h0 ↦ hy (by rw [h0, Real.smoothTransition.zero])
  have hcd_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨χ, hcd_st.comp hS_cd,
    hS_cs.mono' (hsupp.trans subset_closure), (closure_mono hsupp).trans hS_ts,
    fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun y hyK ↦ ?_⟩
  obtain ⟨x, hxs, hyV⟩ := mem_iUnion₂.mp (hs_cov hyK)
  have hy_gt : (1 / 2 : ℝ) < f x y := hyV
  have h1 : 1 ≤ S y := by
    have hsingle : g x y ≤ S y :=
      Finset.single_le_sum (f := fun z ↦ g z y)
        (fun z _ ↦ by dsimp only [g]; linarith [(hbdd z y).1]) hxs
    dsimp only [g] at hsingle
    linarith
  exact Real.smoothTransition.one_of_one_le h1

end SmoothUrysohn

/-! ### 2. Disjoint Compact Supports for Signed Singular Measures -/

section SingularCompacts

variable {N : ℕ}

/-- Given a signed capacity decomposition on an open set `Ω` and `δ > 0`, extracts disjoint
compact subsets `KPos, KNeg ⊆ Ω` of zero relative Sobolev `p`-capacity capturing all but `< δ`
of the total mass of `μsPos` and `μsNeg` respectively, with `μsNeg KPos = 0` and
`μsPos KNeg = 0`. -/
theorem exists_disjoint_compact_cap_zero_of_signedCapacityDecomp {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hd : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ KPos KNeg : Set (EuclideanSpace ℝ (Fin N)),
      IsCompact KPos ∧ IsCompact KNeg ∧ KPos ⊆ Ω ∧ KNeg ⊆ Ω ∧ Disjoint KPos KNeg ∧
      MeasureTheory.relSobolevCapacity volume p KPos ⟨Ω, hΩ⟩ = 0 ∧
      MeasureTheory.relSobolevCapacity volume p KNeg ⟨Ω, hΩ⟩ = 0 ∧
      (μsPos (Ω \ KPos)).toReal < δ ∧ (μsNeg (Ω \ KNeg)).toReal < δ ∧
      μsNeg KPos = 0 ∧ μsPos KNeg = 0 := by
  rcases isSignedCapacityDecomp_iff.mp hd with
    ⟨_, _, hfinP, hfinN, _, _, hconcP, hconcN, hmut, _, _, _⟩
  rcases isPCapConcentratedOn_iff.mp hconcP with ⟨EP, hEP_m, hEP_sub, hEP_cap, hEP_zero⟩
  rcases isPCapConcentratedOn_iff.mp hconcN with ⟨EN, hEN_m, hEN_sub, hEN_cap, hEN_zero⟩
  rcases hmut with ⟨S, hS_m, hSP, hSN⟩
  let AP : Set (EuclideanSpace ℝ (Fin N)) := EP ∩ Sᶜ
  let AN : Set (EuclideanSpace ℝ (Fin N)) := EN ∩ S
  have hAP_m : MeasurableSet AP := hEP_m.inter hS_m.compl
  have hAN_m : MeasurableSet AN := hEN_m.inter hS_m
  have hAP_sub : AP ⊆ Ω := inter_subset_left.trans hEP_sub
  have hAN_sub : AN ⊆ Ω := inter_subset_left.trans hEN_sub
  have hAP_diff : μsPos (Ω \ AP) = 0 := by
    have hsub : Ω \ AP ⊆ (Ω \ EP) ∪ (Ω ∩ S) := fun x ⟨hxΩ, hxAP⟩ ↦ by
      by_cases hxEP : x ∈ EP
      · right; exact ⟨hxΩ, by_contra fun hnotS ↦ hxAP ⟨hxEP, hnotS⟩⟩
      · left; exact ⟨hxΩ, hxEP⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    have hOS : μsPos (Ω ∩ S) = 0 := by
      have : (μsPos.restrict Ω) S = μsPos (S ∩ Ω) := Measure.restrict_apply hS_m
      rwa [inter_comm, ← this]
    rw [hEP_zero, hOS, add_zero]
  have hAN_diff : μsNeg (Ω \ AN) = 0 := by
    have hsub : Ω \ AN ⊆ (Ω \ EN) ∪ (Ω ∩ Sᶜ) := fun x ⟨hxΩ, hxAN⟩ ↦ by
      by_cases hxEN : x ∈ EN
      · right; exact ⟨hxΩ, fun hxS ↦ hxAN ⟨hxEN, hxS⟩⟩
      · left; exact ⟨hxΩ, hxEN⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    have hOSc : μsNeg (Ω ∩ Sᶜ) = 0 := by
      have : (μsNeg.restrict Ω) Sᶜ = μsNeg (Sᶜ ∩ Ω) := Measure.restrict_apply hS_m.compl
      rwa [inter_comm, ← this]
    rw [hEN_zero, hOSc, add_zero]
  have hε_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨KPos, hKP_sub, hKP_comp, hKP_lt⟩ :=
    hAP_m.exists_isCompact_sdiff_lt (μ := μsPos.restrict Ω)
      (measure_ne_top (μsPos.restrict Ω) AP) hε_ne
  obtain ⟨KNeg, hKN_sub, hKN_comp, hKN_lt⟩ :=
    hAN_m.exists_isCompact_sdiff_lt (μ := μsNeg.restrict Ω)
      (measure_ne_top (μsNeg.restrict Ω) AN) hε_ne
  have hKP_Ω : KPos ⊆ Ω := hKP_sub.trans hAP_sub
  have hKN_Ω : KNeg ⊆ Ω := hKN_sub.trans hAN_sub
  have hdisj : Disjoint KPos KNeg :=
    Set.disjoint_left.mpr fun x hxP hxN ↦ (hKP_sub hxP).2 (hKN_sub hxN).2
  have hKP_cap : MeasureTheory.relSobolevCapacity volume p KPos ⟨Ω, hΩ⟩ = 0 := by
    rw [← opens_interior_eq_mk hΩ,
      ← MeasureTheory.relSobolevOuterCapacity_eq_relSobolevCapacity_of_isCompact volume p hKP_comp]
    exact nonpos_iff_eq_zero.mp ((MeasureTheory.relSobolevOuterCapacity_mono_set volume p
      (hKP_sub.trans inter_subset_left) _).trans_eq hEP_cap)
  have hKN_cap : MeasureTheory.relSobolevCapacity volume p KNeg ⟨Ω, hΩ⟩ = 0 := by
    rw [← opens_interior_eq_mk hΩ,
      ← MeasureTheory.relSobolevOuterCapacity_eq_relSobolevCapacity_of_isCompact volume p hKN_comp]
    exact nonpos_iff_eq_zero.mp ((MeasureTheory.relSobolevOuterCapacity_mono_set volume p
      (hKN_sub.trans inter_subset_left) _).trans_eq hEN_cap)
  have hKP_mass : (μsPos (Ω \ KPos)).toReal < δ := by
    have hle : μsPos (Ω \ KPos) ≤ μsPos (Ω \ AP) + μsPos (AP \ KPos) :=
      (measure_mono (show Ω \ KPos ⊆ (Ω \ AP) ∪ (AP \ KPos) from fun x ⟨hxΩ, hxKP⟩ ↦ by
        by_cases hxAP : x ∈ AP
        · exact Or.inr ⟨hxAP, hxKP⟩
        · exact Or.inl ⟨hxΩ, hxAP⟩)).trans (measure_union_le _ _)
    have heq : (μsPos.restrict Ω) (AP \ KPos) = μsPos (AP \ KPos) := by
      rw [Measure.restrict_apply (hAP_m.diff hKP_comp.measurableSet),
        inter_eq_left.mpr (sdiff_subset.trans hAP_sub)]
    rw [hAP_diff, zero_add, ← heq] at hle
    have hlt : μsPos (Ω \ KPos) < ENNReal.ofReal δ := hle.trans_lt hKP_lt
    calc (μsPos (Ω \ KPos)).toReal
        < (ENNReal.ofReal δ).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have hKN_mass : (μsNeg (Ω \ KNeg)).toReal < δ := by
    have hle : μsNeg (Ω \ KNeg) ≤ μsNeg (Ω \ AN) + μsNeg (AN \ KNeg) :=
      (measure_mono (show Ω \ KNeg ⊆ (Ω \ AN) ∪ (AN \ KNeg) from fun x ⟨hxΩ, hxKN⟩ ↦ by
        by_cases hxAN : x ∈ AN
        · exact Or.inr ⟨hxAN, hxKN⟩
        · exact Or.inl ⟨hxΩ, hxAN⟩)).trans (measure_union_le _ _)
    have heq : (μsNeg.restrict Ω) (AN \ KNeg) = μsNeg (AN \ KNeg) := by
      rw [Measure.restrict_apply (hAN_m.diff hKN_comp.measurableSet),
        inter_eq_left.mpr (sdiff_subset.trans hAN_sub)]
    rw [hAN_diff, zero_add, ← heq] at hle
    have hlt : μsNeg (Ω \ KNeg) < ENNReal.ofReal δ := hle.trans_lt hKN_lt
    calc (μsNeg (Ω \ KNeg)).toReal
        < (ENNReal.ofReal δ).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have hμN_KP : μsNeg KPos = 0 := by
    have h1 : μsNeg KPos = (μsNeg.restrict Ω) KPos := by
      rw [Measure.restrict_apply hKP_comp.measurableSet, inter_eq_left.mpr hKP_Ω]
    rw [h1]
    exact nonpos_iff_eq_zero.mp ((measure_mono (hKP_sub.trans inter_subset_right)).trans_eq hSN)
  have hμP_KN : μsPos KNeg = 0 := by
    have h1 : μsPos KNeg = (μsPos.restrict Ω) KNeg := by
      rw [Measure.restrict_apply hKN_comp.measurableSet, inter_eq_left.mpr hKN_Ω]
    rw [h1]
    exact nonpos_iff_eq_zero.mp ((measure_mono (hKN_sub.trans inter_subset_right)).trans_eq hSP)
  exact ⟨KPos, KNeg, hKP_comp, hKN_comp, hKP_Ω, hKN_Ω, hdisj, hKP_cap, hKN_cap,
    hKP_mass, hKN_mass, hμN_KP, hμP_KN⟩

end SingularCompacts

/-! ### 3. Small-Energy Smooth Cutoffs Around Compact Sets of Zero Capacity -/

section SmallEnergyCutoff

variable {N : ℕ}

/-- A compact set `K ⊆ Ω` with zero relative Sobolev `p`-capacity has Lebesgue measure zero. -/
private theorem volume_eq_zero_of_compact_cap_zero [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hK_cap : MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ = 0) :
    volume K = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨C_P, hCP_nn, hCP⟩ := exists_sobolev_const_of_hasWeakDirichletGrad hp1 hΩ hΩb
    le_rfl (by simp [NeZero.pos N])
  have hK_fin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  suffices h0 : (volume K).toReal ≤ 0 by
    have htr : (volume K).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right hK_fin
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set M_cap : ℝ := ε / ((C_P + 1) ^ p)
  have hM_pos : 0 < M_cap := by positivity
  rw [MeasureTheory.relSobolevCapacity_def] at hK_cap
  rcases sInf_lt_iff.mp (hK_cap.trans_lt (ENNReal.ofReal_pos.mpr hM_pos)) with
    ⟨_, ⟨φ, hφK, rfl⟩, hφ_lt⟩
  have hφ_hw : HasWeakDirichletGrad p Ω (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    hasWeakDirichletGrad_of_contDiff_one hp1 (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport φ.tsupport_subset
  have hφ_lp : MemLp (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp hφ_hw).2.1
  have hg_lp : MemLp (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp hφ_hw).2.2.1
  have hpoinc := hCP hφ_hw
  have hg_en : (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p ≤ M_cap := by
    rw [eLpNorm_toReal_rpow_eq_integral hp0 hg_lp]
    have hl := lintegral_enorm_rpow_eq_ofReal_integral hp0 hg_lp
    have hlt_of : ENNReal.ofReal
        (∫ x in Ω, ‖gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p ∂volume) <
          ENNReal.ofReal M_cap := by
      rwa [← hl]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hlt_of |>.le
  have hφ_pow :
      ∫ x in Ω, ‖(φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p ∂volume ≤ ε := by
    rw [← eLpNorm_toReal_rpow_eq_integral hp0 hφ_lp]
    calc (eLpNorm (φ : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal ^ p
        ≤ (C_P * (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal) ^ p :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hpoinc hp0.le
      _ = C_P ^ p * (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal ^ p :=
          Real.mul_rpow hCP_nn ENNReal.toReal_nonneg
      _ ≤ (C_P + 1) ^ p * M_cap :=
          mul_le_mul (Real.rpow_le_rpow hCP_nn (by linarith) hp0.le) hg_en (by positivity)
            (by positivity)
      _ = ε := by
          dsimp only [M_cap]
          have hpos : (C_P + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
          field_simp
  have hK_le : (volume K).toReal ≤
      ∫ x in Ω, ‖(φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p ∂volume := by
    have h1 : (volume K).toReal = ∫ _ in K, (1 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rw [h1]
    have hΩ_int :
        IntegrableOn (fun x ↦ ‖(φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p) Ω volume :=
      (memLp_one_iff_integrable.mp
        (hφ_lp.norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top)).congr
        (Eventually.of_forall fun _ ↦ by simp [ENNReal.toReal_ofReal hp0.le])
    have hK_int :
        IntegrableOn (fun x ↦ ‖(φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p) K volume :=
      hΩ_int.mono_set hKΩ
    have hle1 : ∫ _ in K, (1 : ℝ) ∂volume ≤
        ∫ x in K, ‖(φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p ∂volume := by
      refine setIntegral_mono_on (integrableOn_const hK_fin) hK_int hK.measurableSet fun x hx ↦ ?_
      have hge1 : 1 ≤ ‖(φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ := by
        rw [Real.norm_eq_abs]
        exact (hφK x hx).trans (le_abs_self _)
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hge1 hp0.le
    exact hle1.trans (setIntegral_mono_set hΩ_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall hKΩ))
  exact hK_le.trans hφ_pow

/-- **Small-energy smooth capacity cutoff**: given a compact set `K ⊆ U ⊆ Ω` (`U, Ω` open,
`Ω` bounded) of zero relative Sobolev `p`-capacity, data `f ∈ L^1(Ω)` and `g ∈ L^{p'}(Ω)`,
and `η > 0`, constructs `ψ ∈ C_c^∞(U)` with `0 ≤ ψ ≤ 1`, `ψ = 1` on `K`, and all three
integrals `∫_Ω ‖∇ψ‖^p`, `∫_Ω |f| ψ`, `∫_Ω ‖g‖^{p'} ψ` below `η`. -/
theorem exists_smoothCutoff_of_compact_cap_zero [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω U K : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hK : IsCompact K) (hKU : K ⊆ U)
    (hK_cap : MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ = 0)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IntegrableOn f Ω volume)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    {η : ℝ} (hη : 0 < η) :
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      (∫ x in Ω, ‖gradient ψ x‖ ^ p ∂volume) < η ∧
      (∫ x in Ω, |f x| * ψ x ∂volume) < η ∧
      (∫ x in Ω, ‖g x‖ ^ (p / (p - 1)) * ψ x ∂volume) < η := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  have hKΩ : K ⊆ Ω := hKU.trans hUΩ
  have hvolK : volume K = 0 := volume_eq_zero_of_compact_cap_zero hp1 hΩ hΩb hK hKΩ hK_cap
  let μf : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.restrict Ω).withDensity fun x ↦ ‖f x‖ₑ
  let μg : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.restrict Ω).withDensity fun x ↦ ‖g x‖ₑ ^ (p / (p - 1))
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict Ω + μf + μg
  have hfin_Ω : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hfin_f : IsFiniteMeasure μf := ⟨by
    simp only [μf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hf.hasFiniteIntegral⟩
  have hfin_g : IsFiniteMeasure μg := ⟨by
    simp only [μg, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [lintegral_enorm_rpow_eq_ofReal_integral hq0 hg]
    exact ENNReal.ofReal_lt_top⟩
  have hfin_ν : IsFiniteMeasure ν := inferInstance
  have hνK : ν K = 0 := by
    have hK_zero : (volume.restrict Ω) K = 0 := by
      rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ, hvolK]
    have hfK : μf K = 0 := by
      rw [withDensity_apply _ hK.measurableSet]
      exact setLIntegral_measure_zero K _ hK_zero
    have hgK : μg K = 0 := by
      rw [withDensity_apply _ hK.measurableSet]
      exact setLIntegral_measure_zero K _ hK_zero
    simp [ν, hK_zero, hfK, hgK]
  obtain ⟨V₀, hKV₀, hV₀_open, hνV₀⟩ :=
    K.exists_isOpen_lt_of_lt (μ := ν) (ENNReal.ofReal η)
      (by rw [hνK]; exact ENNReal.ofReal_pos.mpr hη)
  let V : Set (EuclideanSpace ℝ (Fin N)) := V₀ ∩ U
  have hV_open : IsOpen V := hV₀_open.inter hU
  have hKV : K ⊆ V := subset_inter hKV₀ hKU
  have hVU : V ⊆ U := inter_subset_right
  have hVΩ : V ⊆ Ω := hVU.trans hUΩ
  have hνV : ν V < ENNReal.ofReal η := (measure_mono inter_subset_left).trans_lt hνV₀
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, hχ_rng, hχ_K⟩ :=
    exists_smoothUrysohn_of_isCompact_subset_isOpen hK hV_open hKV
  obtain ⟨L_χ, hL_bound⟩ := hχ_cs.isCompact.exists_bound_of_continuousOn
    ((hχ_cd.continuous_gradient (by simp)).continuousOn)
  set L : ℝ := max L_χ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hχ_grad_le : ∀ x, ‖gradient χ x‖ ≤ L := fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · exact (hL_bound x hx).trans (le_max_left _ _)
    · rw [TauCeti.gradient_of_notMem_tsupport hx, norm_zero]; exact hL_nn
  obtain ⟨M_st, hMst_pos, hMst⟩ := exists_deriv_smTrans_bound
  obtain ⟨C_P, hCP_nn, hCP⟩ := exists_sobolev_const_of_hasWeakDirichletGrad hp1 hΩ hΩb
    le_rfl (by simp [NeZero.pos N])
  set C_tot : ℝ := (1 + L * C_P) * M_st + 1
  have hCtot_pos : 0 < C_tot := by positivity
  set δ_cap : ℝ := η / (C_tot ^ p)
  have hδcap_pos : 0 < δ_cap := by positivity
  rw [MeasureTheory.relSobolevCapacity_def] at hK_cap
  rcases sInf_lt_iff.mp (hK_cap.trans_lt (ENNReal.ofReal_pos.mpr hδcap_pos)) with
    ⟨_, ⟨φ, hφK, rfl⟩, hφ_lt⟩
  have hcd_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  let φ₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Real.smoothTransition (φ x)
  have hφ₁_cd : ContDiff ℝ (⊤ : ℕ∞) φ₁ := hcd_st.comp φ.contDiff
  have hφ₁_supp : Function.support φ₁ ⊆
      Function.support (φ : EuclideanSpace ℝ (Fin N) → ℝ) := fun x hx ↦ by
    simp only [Function.mem_support, ne_eq, φ₁] at hx ⊢
    exact fun h0 ↦ hx (by rw [h0, Real.smoothTransition.zero])
  have hφ₁_cs : HasCompactSupport φ₁ :=
    φ.hasCompactSupport.mono' (hφ₁_supp.trans subset_closure)
  have hφ₁_ts : tsupport φ₁ ⊆ Ω := (closure_mono hφ₁_supp).trans φ.tsupport_subset
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ χ x * φ₁ x
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ_cd.mul hφ₁_cd
  have hψ_cs : HasCompactSupport ψ := hχ_cs.mul_right
  have hψ_ts_V : tsupport ψ ⊆ V := (tsupport_mul_subset_left (g := φ₁)).trans hχ_ts
  have hψ_ts_U : tsupport ψ ⊆ U := hψ_ts_V.trans hVU
  have hψ_rng : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦
    ⟨mul_nonneg (hχ_rng x).1 (Real.smoothTransition.nonneg _),
      (mul_le_mul_of_nonneg_right (hχ_rng x).2 (Real.smoothTransition.nonneg _)).trans
        (by simpa only [one_mul] using Real.smoothTransition.le_one (φ x))⟩
  have hψ_K : ∀ x ∈ K, ψ x = 1 := fun x hx ↦ by
    simp only [ψ, φ₁, hχ_K x hx, Real.smoothTransition.one_of_one_le (hφK x hx), mul_one]
  have hψ_grad_le : ∀ x,
      ‖gradient ψ x‖ ≤ ‖gradient φ₁ x‖ + L * ‖φ₁ x‖ := fun x ↦ by
    have hfd : fderiv ℝ ψ x = χ x • fderiv ℝ φ₁ x + φ₁ x • fderiv ℝ χ x := by
      have h1 := (hχ_cd.differentiable (by simp) x).hasFDerivAt
      have h2 := (hφ₁_cd.differentiable (by simp) x).hasFDerivAt
      exact (h1.mul h2).fderiv
    rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv, hfd]
    calc ‖χ x • fderiv ℝ φ₁ x + φ₁ x • fderiv ℝ χ x‖
        ≤ ‖χ x • fderiv ℝ φ₁ x‖ + ‖φ₁ x • fderiv ℝ χ x‖ := norm_add_le _ _
      _ = ‖χ x‖ * ‖fderiv ℝ φ₁ x‖ + ‖φ₁ x‖ * ‖fderiv ℝ χ x‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ 1 * ‖fderiv ℝ φ₁ x‖ + ‖φ₁ x‖ * L := by
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          · rw [Real.norm_of_nonneg (hχ_rng x).1]; exact (hχ_rng x).2
          · rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hχ_grad_le x
      _ = ‖fderiv ℝ φ₁ x‖ + L * ‖φ₁ x‖ := by ring
  have hφ₁_grad_le : ∀ x, ‖gradient φ₁ x‖ ≤
      M_st * ‖gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ := fun x ↦ by
    have hfd : fderiv ℝ φ₁ x =
        (deriv Real.smoothTransition (φ x)) •
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x :=
      ((hcd_st.differentiable (by simp) (φ x)).hasDerivAt.comp_hasFDerivAt
        x (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv, hfd, norm_smul]
    exact mul_le_mul_of_nonneg_right (hMst (φ x)) (norm_nonneg _)
  have hφ_hw : HasWeakDirichletGrad p Ω (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    hasWeakDirichletGrad_of_contDiff_one hp1 (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport φ.tsupport_subset
  have hφ₁_hw : HasWeakDirichletGrad p Ω φ₁ (gradient φ₁) :=
    hasWeakDirichletGrad_of_contDiff_one hp1 (hφ₁_cd.of_le (by simp)) hφ₁_cs hφ₁_ts
  have hψ_hw : HasWeakDirichletGrad p Ω ψ (gradient ψ) :=
    hasWeakDirichletGrad_of_contDiff_one hp1 (hψ_cd.of_le (by simp)) hψ_cs (hψ_ts_U.trans hUΩ)
  have hφ_glp := (hasWeakDirichletGrad_iff.mp hφ_hw).2.2.1
  have hφ₁_lp := (hasWeakDirichletGrad_iff.mp hφ₁_hw).2.1
  have hφ₁_glp := (hasWeakDirichletGrad_iff.mp hφ₁_hw).2.2.1
  have hψ_glp := (hasWeakDirichletGrad_iff.mp hψ_hw).2.2.1
  have hgrad_en : ∫ x in Ω, ‖gradient ψ x‖ ^ p ∂volume < η := by
    have hle1 : (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        (eLpNorm (gradient φ₁) (ENNReal.ofReal p) (volume.restrict Ω)).toReal +
          L * (eLpNorm φ₁ (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
      have hmono : eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm (fun x ↦ ‖gradient φ₁ x‖ + L * ‖φ₁ x‖)
            (ENNReal.ofReal p) (volume.restrict Ω) :=
        eLpNorm_mono hψ_glp.aestronglyMeasurable fun x ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact hψ_grad_le x
      have hadd := eLpNorm_add_le
        (f := fun x ↦ ‖gradient φ₁ x‖) (g := fun x ↦ L * ‖φ₁ x‖)
        (p := ENNReal.ofReal p) (μ := volume.restrict Ω) (ENNReal.one_le_ofReal.mpr hp1.le)
      have h1_eq :
          eLpNorm (fun x ↦ ‖gradient φ₁ x‖) (ENNReal.ofReal p) (volume.restrict Ω) =
            eLpNorm (gradient φ₁) (ENNReal.ofReal p) (volume.restrict Ω) :=
        eLpNorm_norm _ hφ₁_glp.aestronglyMeasurable
      have h2_eq : eLpNorm (fun x ↦ L * ‖φ₁ x‖) (ENNReal.ofReal p) (volume.restrict Ω) =
          ENNReal.ofReal L * eLpNorm φ₁ (ENNReal.ofReal p) (volume.restrict Ω) := by
        have hsm : (fun x ↦ L * ‖φ₁ x‖) = L • fun x ↦ ‖φ₁ x‖ := rfl
        rw [hsm, eLpNorm_const_smul, eLpNorm_norm _ hφ₁_lp.aestronglyMeasurable, ← ofReal_norm,
          Real.norm_of_nonneg hL_nn]
      rw [h1_eq, h2_eq] at hadd
      have hne1 := hφ₁_glp.eLpNorm_lt_top.ne
      have hne2 :
          ENNReal.ofReal L * eLpNorm φ₁ (ENNReal.ofReal p) (volume.restrict Ω) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ₁_lp.eLpNorm_lt_top.ne
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) (hmono.trans hadd)
      rwa [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL_nn] at htr
    have hle2 : (eLpNorm (gradient φ₁) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        M_st * (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
      have hmono : eLpNorm (gradient φ₁) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm (M_st • gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω) :=
        eLpNorm_mono hφ₁_glp.aestronglyMeasurable fun x ↦ by
          change ‖gradient φ₁ x‖ ≤
            ‖M_st • gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖
          rw [norm_smul, Real.norm_of_nonneg hMst_pos.le]; exact hφ₁_grad_le x
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hMst_pos.le] at hmono
      have hne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M_st)) hφ_glp.eLpNorm_lt_top.ne
      have htr := ENNReal.toReal_mono hne hmono
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMst_pos.le] at htr
    have hle_tot : (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        C_tot * (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
      have hpoinc := hCP hφ₁_hw
      have h3 : (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (1 + L * C_P) *
            (eLpNorm (gradient φ₁) (ENNReal.ofReal p) (volume.restrict Ω)).toReal :=
        hle1.trans (by nlinarith)
      have h4 : (1 + L * C_P) * (eLpNorm (gradient φ₁) (ENNReal.ofReal p)
          (volume.restrict Ω)).toReal ≤ ((1 + L * C_P) * M_st) *
            (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hle2 (by positivity)
      exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith)
        ENNReal.toReal_nonneg))
    have hφ_en : (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p < δ_cap := by
      rw [eLpNorm_toReal_rpow_eq_integral hp0 hφ_glp]
      have hl := lintegral_enorm_rpow_eq_ofReal_integral hp0 hφ_glp
      have hlt_of : ENNReal.ofReal
          (∫ x in Ω, ‖gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p ∂volume) <
            ENNReal.ofReal δ_cap := by
        rwa [← hl]
      exact (ENNReal.ofReal_lt_ofReal_iff hδcap_pos).mp hlt_of
    rw [← eLpNorm_toReal_rpow_eq_integral hp0 hψ_glp]
    calc (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p
        ≤ (C_tot * (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal) ^ p :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hle_tot hp0.le
      _ = C_tot ^ p * (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p :=
          Real.mul_rpow hCtot_pos.le ENNReal.toReal_nonneg
      _ < C_tot ^ p * δ_cap := mul_lt_mul_of_pos_left hφ_en (Real.rpow_pos_of_pos hCtot_pos p)
      _ = η := by
          dsimp only [δ_cap]
          have hne : C_tot ^ p ≠ 0 := (Real.rpow_pos_of_pos hCtot_pos p).ne'
          field_simp
  have hf_int_lt : ∫ x in Ω, |f x| * ψ x ∂volume < η := by
    have h_eq : ∫ x in Ω, |f x| * ψ x ∂volume = ∫ x in V, |f x| * ψ x ∂volume :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hVΩ
        (Eventually.of_forall fun x hx ↦ by
          have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hψ_ts_V h)
          rw [h0, mul_zero])
    have hfV : IntegrableOn (fun x ↦ |f x|) V volume :=
      ((hf.mono_set hVΩ).norm).congr (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
    have hle1 : ∫ x in V, |f x| * ψ x ∂volume ≤ ∫ x in V, |f x| ∂volume := by
      refine setIntegral_mono_on ?_ hfV hV_open.measurableSet fun x _ ↦
        mul_le_of_le_one_right (abs_nonneg _) (hψ_rng x).2
      exact hfV.mono' (hfV.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hψ_rng x).1)]
          exact mul_le_of_le_one_right (abs_nonneg _) (hψ_rng x).2)
    have hle2 : ENNReal.ofReal (∫ x in V, |f x| ∂volume) ≤ ν V := by
      have h1 :
          ENNReal.ofReal (∫ x in V, |f x| ∂volume) = ∫⁻ x in V, ‖f x‖ₑ ∂volume := by
        simpa only [Real.norm_eq_abs] using
          ofReal_integral_norm_eq_lintegral_eNorm (hf.mono_set hVΩ)
      have h2 : μf V = ∫⁻ x in V, ‖f x‖ₑ ∂volume := by
        rw [withDensity_apply _ hV_open.measurableSet,
          Measure.restrict_restrict hV_open.measurableSet, inter_eq_left.mpr hVΩ]
      rw [h1, ← h2]
      exact le_add_right (le_add_left le_rfl)
    rw [h_eq]
    exact hle1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mp (hle2.trans_lt hνV))
  have hg_int_lt : ∫ x in Ω, ‖g x‖ ^ (p / (p - 1)) * ψ x ∂volume < η := by
    have h_eq : ∫ x in Ω, ‖g x‖ ^ (p / (p - 1)) * ψ x ∂volume =
        ∫ x in V, ‖g x‖ ^ (p / (p - 1)) * ψ x ∂volume :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hVΩ
        (Eventually.of_forall fun x hx ↦ by
          have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hψ_ts_V h)
          rw [h0, mul_zero])
    have hgV_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict V) :=
      hg.mono_measure (Measure.restrict_mono hVΩ le_rfl)
    have hgV : IntegrableOn (fun x ↦ ‖g x‖ ^ (p / (p - 1))) V volume :=
      (memLp_one_iff_integrable.mp
        (hgV_lp.norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top)).congr
        (Eventually.of_forall fun _ ↦ by simp [ENNReal.toReal_ofReal hq0.le])
    have hle1 : ∫ x in V, ‖g x‖ ^ (p / (p - 1)) * ψ x ∂volume ≤
        ∫ x in V, ‖g x‖ ^ (p / (p - 1)) ∂volume := by
      refine setIntegral_mono_on ?_ hgV hV_open.measurableSet fun x _ ↦
        mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hψ_rng x).2
      exact hgV.mono' (hgV.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hψ_rng x).1)]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hψ_rng x).2)
    have hle2 : ENNReal.ofReal (∫ x in V, ‖g x‖ ^ (p / (p - 1)) ∂volume) ≤ ν V := by
      have h1 := lintegral_enorm_rpow_eq_ofReal_integral hq0 hgV_lp
      have h2 : μg V = ∫⁻ x in V, ‖g x‖ₑ ^ (p / (p - 1)) ∂volume := by
        rw [withDensity_apply _ hV_open.measurableSet,
          Measure.restrict_restrict hV_open.measurableSet, inter_eq_left.mpr hVΩ]
      rw [← h1, ← h2]
      exact le_add_left le_rfl
    rw [h_eq]
    exact hle1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mp (hle2.trans_lt hνV))
  exact ⟨ψ, hψ_cd, hψ_cs, hψ_ts_U, hψ_rng, hψ_K, hgrad_en, hf_int_lt, hg_int_lt⟩

end SmallEnergyCutoff

end TauCeti.PDE
