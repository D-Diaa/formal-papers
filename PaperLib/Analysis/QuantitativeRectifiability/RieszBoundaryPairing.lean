/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszCaccioppoli
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
public import TauCeti.Analysis.BoundedVariation.BlowUp
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Reduced-Boundary Pairing for Complementary Components

This module proves the measure-theoretic pairing of the reduced boundaries of the open connected
components of $E^c$ for a closed set $E \subset \mathbb{R}^{n+1}$ ($n \ge 1$) of locally finite
$\mathcal{H}^n$-measure:

1. `exists_seq_open_connected_components`: enumerates the connected components of $E^c$ as a
   countable family of pairwise disjoint open preconnected sets.
2. `volume_eq_zero_of_hausdorffMeasure_inter_ball_lt_top`: deduces $\mathcal{L}^{n+1}(E) = 0$
   from local finiteness of $\mathcal{H}^n(E)$ via the compact Eilenberg line-slicing bound.
3. `integral_trace_fderiv_eq_zero`, `ae_eq_zero_of_forall_integral_contDiff_smul_eq_zero`, and
   `not_mem_three_reducedBoundary`: test-function annihilation and the fact that no point can
   belong to three reduced boundaries of pairwise disjoint sets.
4. `ae_reducedBoundary_pairing` and `integral_piecewiseConst_fderiv_eq`: with
   $\sigma_k = |D\chi_{U_k}|$ on $\Omega = B(0, R)$ and $\sigma = \sum_k \sigma_k$, at
   $\sigma$-a.e. point $y \in \Omega$ there is a unique unordered pair $\{i, j\}$ ($i < j$) such
   that $y \in \partial^* U_i \cap \partial^* U_j$, the Radon–Nikodym weights satisfy
   $d\sigma_i/d\sigma = d\sigma_j/d\sigma = 1/2$ (and $0$ for $k \notin \{i, j\}$), and the outer
   normals are opposite: $\nu_{U_j}(y) = -\nu_{U_i}(y)$.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff Convolution

namespace MeasureTheory

section ConnectedComponents

variable {n : ℕ}

/-- Every closed set $E \subset \mathbb{R}^{n+1}$ has its complement $E^c$ partitioned into a
countable sequence of pairwise disjoint open preconnected sets, each nonempty member being a
connected component of $E^c$. -/
lemma exists_seq_open_connected_components
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E) :
    ∃ U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))),
      (∀ k, IsOpen (U k)) ∧
      (∀ k, IsPreconnected (U k)) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      ⋃ k, U k = Eᶜ ∧
      (∀ k, (U k).Nonempty → ∃ x ∈ Eᶜ, U k = connectedComponentIn Eᶜ x) := by
  classical
  let C : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    {S | ∃ x ∈ Eᶜ, S = connectedComponentIn Eᶜ x}
  have hC_open : ∀ S ∈ C, IsOpen S := by
    rintro S ⟨x, _, rfl⟩
    exact hE_closed.isOpen_compl.connectedComponentIn
  have hC_ne : ∀ S ∈ C, S.Nonempty := by
    rintro S ⟨x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hC_disj : C.PairwiseDisjoint id := by
    rintro S₁ ⟨x₁, hx₁, rfl⟩ S₂ ⟨x₂, hx₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    dsimp only [id] at hy₁ hy₂
    have heq : connectedComponentIn Eᶜ x₁ = connectedComponentIn Eᶜ x₂ :=
      (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
    exact hne heq
  have hC_count : C.Countable := hC_disj.countable_of_isOpen hC_open hC_ne
  by_cases hC_empty : C.Nonempty
  · obtain ⟨f, hf⟩ := hC_count.exists_eq_range hC_empty
    let U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
      if ∃ j < k, f j = f k then ∅ else f k
    have hf_mem : ∀ k, f k ∈ C := fun k ↦ by
      rw [hf]; exact Set.mem_range_self k
    refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [U]
      split_ifs
      · exact isOpen_empty
      · exact hC_open (f k) (hf_mem k)
    · intro k
      dsimp only [U]
      split_ifs
      · exact isPreconnected_empty
      · obtain ⟨x, _, hx⟩ := hf_mem k
        rw [hx]
        exact isPreconnected_connectedComponentIn
    · intro k₁ k₂ hne
      rw [Function.onFun]
      dsimp only [U]
      split_ifs with h1 h2 h2
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
      · exact Set.disjoint_empty _
      · have hfk_ne : f k₁ ≠ f k₂ := by
          intro heq
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact h2 ⟨k₁, hlt, heq⟩
          · exact h1 ⟨k₂, hgt, heq.symm⟩
        exact hC_disj (hf_mem k₁) (hf_mem k₂) hfk_ne
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        dsimp only [U] at hk
        split_ifs at hk with hdup
        · exact False.elim hk
        · obtain ⟨x₀, _, hx₀⟩ := hf_mem k
          rw [hx₀] at hk
          exact connectedComponentIn_subset Eᶜ x₀ hk
      · intro hx
        have hcomp_mem : connectedComponentIn Eᶜ x ∈ Set.range f := by
          rw [← hf]; exact ⟨x, hx, rfl⟩
        have hex : ∃ k, f k = connectedComponentIn Eᶜ x := hcomp_mem
        let k := Nat.find hex
        have hfk : f k = connectedComponentIn Eᶜ x := Nat.find_spec hex
        have hno_prev : ¬ ∃ j < k, f j = f k := by
          rintro ⟨j, hj, hjf⟩
          exact Nat.find_min hex hj (hjf.trans hfk)
        refine ⟨k, ?_⟩
        dsimp only [U]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hno_prev h), hfk]
        exact mem_connectedComponentIn hx
    · intro k hne
      dsimp only [U] at hne ⊢
      split_ifs with hdup
      · simp [hdup] at hne
      · exact hf_mem k
  · rw [Set.not_nonempty_iff_eq_empty] at hC_empty
    refine ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun _ ↦ isPreconnected_empty,
      fun _ _ _ ↦ Set.empty_disjoint _, ?_, fun _ hne ↦ False.elim (by simp at hne)⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, exists_false, false_iff]
    intro hx
    have : connectedComponentIn Eᶜ x ∈ C := ⟨x, hx, rfl⟩
    rw [hC_empty] at this
    exact this

/-- A closed set $E \subset \mathbb{R}^{n+1}$ with locally finite $\mathcal{H}^n$-measure has
zero $(n+1)$-dimensional Lebesgue measure. -/
lemma volume_eq_zero_of_hausdorffMeasure_inter_ball_lt_top
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ R > 0, μH[n] (E ∩ Metric.closedBall 0 R) < ⊤) :
    volume E = 0 := by
  have hE_eq : E = ⋃ m : ℕ, E ∩ Metric.closedBall 0 ((m : ℝ) + 1) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact ⟨m, hx, by linarith⟩
    · rintro ⟨_, hx, _⟩; exact hx
  rw [hE_eq, measure_iUnion_null_iff]
  intro m
  set R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by positivity
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.closedBall 0 R
  have hS_comp : IsCompact S := (isCompact_closedBall 0 R).inter_left hE_closed
  set e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨Φ, hΦ⟩ := lineSplit_homeomorph e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume := by
    rw [hΦ]; exact measurePreserving_lineSplit e he
  have hpre : volume S = (volume.prod volume) (Φ ⁻¹' S) := by
    rw [← hmp.measure_preimage hS_comp.measurableSet.nullMeasurableSet]
  rw [hpre, Measure.prod_apply_symm (Φ.continuous.measurable hS_comp.measurableSet)]
  refine lintegral_eq_zero_iff' (Measurable.aemeasurable ?_) |>.mpr ?_
  · exact measurable_measure_prodMk_right (Φ.continuous.measurable hS_comp.measurableSet)
  · filter_upwards [ae_finite_line_inter_of_hausdorffMeasure_lt_top e he hS_comp
      (hE_haus R hR)] with y hy
    have hslice : (Prod.mk · y) ⁻¹' (Φ ⁻¹' S) = {t : ℝ | lineSplit e he (t, y) ∈ S} := by
      ext t; simp [hΦ]
    change volume ((Prod.mk · y) ⁻¹' (Φ ⁻¹' S)) = 0
    rw [hslice]
    exact hy.measure_zero volume

end ConnectedComponents

section DivergenceAndDensity

variable {n : ℕ}

/-- The integral of the divergence $\mathrm{tr}(D\varphi)$ of any $C^1_c$ vector field on
$\mathbb{R}^{n+1}$ vanishes. -/
lemma integral_trace_fderiv_eq_zero
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (fderiv ℝ φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) ∂volume = 0 := by
  set ν : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  have hν_neg : ‖-ν‖ = 1 := by simpa using hν
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (fderiv ℝ φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  have hf_int : Integrable f volume := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    have htr : f = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ ⟪b i, φ y⟫) x (b i) := by
      funext x
      dsimp only [f]
      rw [LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hφ.differentiable one_ne_zero x)]
      simp
    rw [htr]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hg : ContDiff ℝ 1 fun x ↦ ⟪b i, φ x⟫ := contDiff_const.inner ℝ hφ
    have hgc : HasCompactSupport fun x ↦ ⟪b i, φ x⟫ :=
      hφc.comp_left (g := fun w ↦ ⟪b i, w⟫) (inner_zero_right _)
    exact ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (hgc.fderiv_apply (𝕜 := ℝ) (b i))
  have h1 := TauCeti.setIntegral_setOf_inner_lt_trace_fderiv hν 0 hφ hφc
  have h2 := TauCeti.setIntegral_setOf_inner_lt_trace_fderiv hν_neg 0 hφ hφc
  have hH_eq : {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, -ν⟫ = 0} =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ = 0} := by
    ext x; simp [inner_neg_right]
  have hneg_set : {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, -ν⟫ < 0} =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < ⟪x, ν⟫} := by
    ext x; simp [inner_neg_right]
  have hsum_rhs :
      (∫ x in {x | ⟪x, ν⟫ = 0}, ⟪φ x, ν⟫ ∂μHE[Module.finrank ℝ
          (EuclideanSpace ℝ (Fin (n + 1))) - 1]) +
        (∫ x in {x | ⟪x, -ν⟫ = 0}, ⟪φ x, -ν⟫ ∂μHE[Module.finrank ℝ
          (EuclideanSpace ℝ (Fin (n + 1))) - 1]) = 0 := by
    rw [hH_eq]
    simp_rw [inner_neg_right]
    rw [integral_neg, add_neg_cancel]
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ < 0}
      {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < ⟪x, ν⟫} := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    change ⟪x, ν⟫ < 0 at hx1; change 0 < ⟪x, ν⟫ at hx2; linarith
  have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ < 0} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < ⟪x, ν⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have hplane_null : volume {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ = 0} = 0 := by
    have hsub : {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ = 0} =
        ((Submodule.span ℝ ({ν} : Set _))ᗮ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      ext x
      simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [hsub]
    refine Measure.addHaar_submodule volume _ ?_
    intro htop
    have hmem : ν ∈ (Submodule.span ℝ ({ν} : Set _))ᗮ := by rw [htop]; trivial
    have h0 : ⟪ν, ν⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
    have h1' : ‖ν‖ ^ 2 = 0 := by rwa [← real_inner_self_eq_norm_sq]
    rw [hν] at h1'; norm_num at h1'
  have hunion_ae :
      ({x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ < 0} ∪
        {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < ⟪x, ν⟫}) =ᵐ[volume] Set.univ := by
    refine ae_eq_univ.mpr (measure_mono_null (fun x hx ↦ ?_) hplane_null)
    have hnot : ¬ (⟪x, ν⟫ < 0) ∧ ¬ (0 < ⟪x, ν⟫) := by simpa using hx
    exact le_antisymm (not_lt.mp hnot.2) (not_lt.mp hnot.1)
  have htot : ∫ x, f x ∂volume =
      (∫ x in {x | ⟪x, ν⟫ < 0}, f x ∂volume) + (∫ x in {x | 0 < ⟪x, ν⟫}, f x ∂volume) := by
    rw [← setIntegral_union hdisj hm2 hf_int.integrableOn hf_int.integrableOn,
      setIntegral_congr_set hunion_ae, setIntegral_univ]
  rw [htot]
  change (∫ x in {x | ⟪x, ν⟫ < 0}, f x ∂volume) + (∫ x in {x | 0 < ⟪x, ν⟫}, f x ∂volume) = 0
  rw [← hneg_set]
  dsimp only [f]
  rw [h1, h2, hsum_rhs]

/-- An integrable Banach-valued function on $B(0, R)$ that integrates to zero against every
$C^\infty_c(B(0, R))$ scalar test function vanishes almost everywhere. -/
lemma ae_eq_zero_of_forall_integral_contDiff_smul_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {R : ℝ} (hR : 0 < R)
    {ν : Measure (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1))))}
    {f : (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) → F}
    (hf : Integrable f ν)
    (h : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 R →
        ∫ y, φ y • f y ∂ν = 0) :
    f =ᵐ[ν] 0 := by
  classical
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  refine hf.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
  let rIn_m : ℕ → ℝ := fun m ↦ R * ((m : ℝ) + 1) / ((m : ℝ) + 3)
  let rOut_m : ℕ → ℝ := fun m ↦ R * ((m : ℝ) + 2) / ((m : ℝ) + 3)
  have hχ_exists : ∀ m : ℕ, ∃ χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))),
      χ.rIn = rIn_m m ∧ χ.rOut = rOut_m m := fun m ↦
    ⟨{ rIn := rIn_m m
       rOut := rOut_m m
       rIn_pos := by dsimp only [rIn_m]; positivity
       rIn_lt_rOut := by
         dsimp only [rIn_m, rOut_m]
         exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hR) (by positivity) },
      rfl, rfl⟩
  let χ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) := fun m ↦ (hχ_exists m).choose
  have hχ_in : ∀ m, (χ m).rIn = rIn_m m := fun m ↦ (hχ_exists m).choose_spec.1
  have hχ_out : ∀ m, (χ m).rOut = rOut_m m := fun m ↦ (hχ_exists m).choose_spec.2
  have hstep_m : ∀ m : ℕ, ∫ y : Ω, (χ m y * φ y) • f y ∂ν = 0 := fun m ↦ by
    let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
      if hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R then
        χ m x * φ ⟨x, hx⟩
      else 0
    have hrOut_lt : (χ m).rOut < R := by
      rw [hχ_out m]; dsimp only [rOut_m]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 3)]
      nlinarith
    have hg_zero_out : ∀ x, x ∉ Metric.closedBall 0 (χ m).rOut → g x = 0 := fun x hx ↦ by
      dsimp only [g]
      split_ifs with hxR
      · have hnot : x ∉ Metric.ball 0 (χ m).rOut := fun hb ↦ hx (Metric.ball_subset_closedBall hb)
        rw [(χ m).zero_of_le_dist (by simpa [Metric.mem_ball] using hnot), zero_mul]
      · rfl
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (χ m).rOut) fun x hx ↦
        by_contra fun hnot ↦ hx (hg_zero_out x hnot)
    have hg_tsupp : tsupport g ⊆ Metric.closedBall 0 (χ m).rOut :=
      closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx (hg_zero_out x hnot)) isClosed_closedBall
    have hg_cont : Continuous g := by
      have hg_on : ContinuousOn g (Metric.ball 0 R) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).domRestrict g =
            fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ↦
              χ m z.1 * φ ⟨z.1, z.2⟩ := by
          funext z
          change g z.1 = _
          dsimp only [g]
          exact dite_eq_left z.2
        rw [heq]
        exact ((χ m).continuous.comp continuous_subtype_val).mul
          (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val fun z ↦ z.2))
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxR : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
      · exact hg_on.continuousAt (Metric.isOpen_ball.mem_nhds hxR)
      · have hmem : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (χ m).rOut)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
          have hxge : R ≤ dist x 0 := by simpa [Metric.mem_ball] using hxR
          linarith
        have hev : g =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hmem)
            (fun z hz ↦ hg_zero_out z hz)
        exact continuousAt_const.congr hev.symm
    have hg_Icc : ∀ x, g x ∈ Set.Icc (-‖φ‖) ‖φ‖ := fun x ↦ by
      dsimp only [g]
      split_ifs with hxR
      · have hχ0 : 0 ≤ χ m x := (χ m).nonneg
        have hχ1 : χ m x ≤ 1 := (χ m).le_one
        have hφb : |φ ⟨x, hxR⟩| ≤ ‖φ‖ := by
          simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm ⟨x, hxR⟩
        have hgb : |χ m x * φ ⟨x, hxR⟩| ≤ ‖φ‖ := by
          rw [abs_mul, abs_of_nonneg hχ0]
          calc χ m x * |φ ⟨x, hxR⟩| ≤ 1 * ‖φ‖ :=
                mul_le_mul hχ1 hφb (abs_nonneg _) zero_le_one
            _ = ‖φ‖ := one_mul _
        exact abs_le.mp hgb
      · exact ⟨neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩
    set δ : ℝ := (R - (χ m).rOut) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
      ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin (n + 1)))) hδ
    let ψ : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    have hψ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (ψ k) := fun k ↦
      ((ρ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).contDiff_normed hg_cont.locallyIntegrable
    have hψ_int_zero : ∀ k : ℕ, ∫ y : Ω, ψ k y • f y ∂ν = 0 := fun k ↦ by
      have hrOut_le : (ρ k).rOut ≤ δ := by
        dsimp only [ρ]
        rw [ContDiffBump.rOut_shrinking]
        exact div_le_self hδ.le (by linarith)
      have htsupp_cb : tsupport (ψ k) ⊆ Metric.closedBall 0 ((χ m).rOut + δ) := by
        refine (ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (ρ k)).trans ?_
        rintro z ⟨a, ha, b, hb, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at ha ⊢
        have hb' : ‖b‖ ≤ (χ m).rOut := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_tsupp hb
        calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
          _ ≤ (ρ k).rOut + (χ m).rOut := add_le_add ha hb'
          _ ≤ δ + (χ m).rOut := add_le_add hrOut_le le_rfl
          _ = (χ m).rOut + δ := add_comm _ _
      have hψ_supp : HasCompactSupport (ψ k) :=
        HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall 0 ((χ m).rOut + δ))
          (subset_closure.trans htsupp_cb)
      have hψ_sub : tsupport (ψ k) ⊆ Metric.ball 0 R :=
        htsupp_cb.trans (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith))
      exact h (ψ k) (hψ_smooth k) hψ_supp hψ_sub
    have hψ_bound : ∀ k : ℕ, ∀ y : Ω, ‖ψ k y • f y‖ ≤ ‖φ‖ * ‖f y‖ := fun k y ↦ by
      have hmem := ContDiffBump.normed_convolution_mem_Icc (μ := volume) (ρ k)
        hg_cont.locallyIntegrable hg_Icc (y : EuclideanSpace ℝ (Fin (n + 1)))
      have hψ_le : ‖ψ k y‖ ≤ ‖φ‖ := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr hmem
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _)
    have hψ_unif : TendstoUniformly ψ g atTop :=
      ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
        (ContDiffBump.tendsto_rOut_shrinking hδ)
        (hg_supp.uniformContinuous_of_continuous hg_cont)
    have hψ_tendsto : ∀ y : Ω, Tendsto (fun k ↦ ψ k y • f y) atTop (𝓝 (g y • f y)) := fun y ↦
      (hψ_unif.tendsto_at (y : EuclideanSpace ℝ (Fin (n + 1)))).smul tendsto_const_nhds
    have hψ_meas : ∀ k : ℕ, AEStronglyMeasurable (fun y : Ω ↦ ψ k y • f y) ν := fun k ↦
      continuous_smul.comp_aestronglyMeasurable
        (((hψ_smooth k).continuous.comp continuous_subtype_val).aestronglyMeasurable.prodMk
          hf.aestronglyMeasurable)
    have hlim := tendsto_integral_of_dominated_convergence (fun y : Ω ↦ ‖φ‖ * ‖f y‖) hψ_meas
      (hf.norm.const_mul ‖φ‖) (fun k ↦ Filter.Eventually.of_forall (hψ_bound k))
      (Filter.Eventually.of_forall hψ_tendsto)
    have hlim0 : ∫ y : Ω, g y • f y ∂ν = 0 :=
      tendsto_nhds_unique hlim (by simp [hψ_int_zero])
    have hg_eq : (fun y : Ω ↦ g y • f y) = (fun y : Ω ↦ (χ m y * φ y) • f y) := by
      funext y
      have hyR : (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ Metric.ball 0 R := y.2
      dsimp only [g]
      rw [dite_eq_left hyR]
    rwa [← hg_eq]
  have hrIn_tendsto : Tendsto rIn_m atTop (𝓝 R) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 3)) atTop (𝓝 1) := by
      have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 3)) =
          fun m : ℕ ↦ 1 - 2 / ((m : ℝ) + 3) := by
        funext m
        have hne : ((m : ℝ) + 3) ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [heq]
      have h0 : Tendsto (fun m : ℕ ↦ 2 / ((m : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hmul : (fun m : ℕ ↦ R * (((m : ℝ) + 1) / ((m : ℝ) + 3))) = rIn_m := by
      funext m; dsimp only [rIn_m]; ring
    rw [← hmul]
    simpa using tendsto_const_nhds.mul h1
  have hχ_tendsto : ∀ y : Ω,
      Tendsto (fun m ↦ (χ m y * φ y) • f y) atTop (𝓝 (φ y • f y)) := fun y ↦ by
    have hyR : (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ Metric.ball 0 R := y.2
    have hy_lt : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ < R := by
      rwa [Metric.mem_ball, dist_zero_right] at hyR
    have hev : ∀ᶠ m in atTop, (χ m y * φ y) • f y = φ y • f y := by
      filter_upwards [hrIn_tendsto.eventually (Ioi_mem_nhds hy_lt)] with m hm
      have hmem : (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ Metric.closedBall 0 (χ m).rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, hχ_in m]
        exact hm.le
      rw [(χ m).one_of_mem_closedBall hmem, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hχ_meas : ∀ m : ℕ, AEStronglyMeasurable (fun y : Ω ↦ (χ m y * φ y) • f y) ν := fun m ↦
    ((((χ m).continuous.comp continuous_subtype_val).mul φ.continuous).aestronglyMeasurable).smul
      hf.aestronglyMeasurable
  have hχ_bound : ∀ m : ℕ, ∀ y : Ω, ‖(χ m y * φ y) • f y‖ ≤ ‖φ‖ * ‖f y‖ := fun m y ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (χ m).nonneg]
    have hφb : |φ y| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm y
    have h1 : χ m y * |φ y| ≤ ‖φ‖ := by
      calc χ m y * |φ y| ≤ 1 * ‖φ‖ := mul_le_mul (χ m).le_one hφb (abs_nonneg _) zero_le_one
        _ = ‖φ‖ := one_mul _
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hlim_final := tendsto_integral_of_dominated_convergence (fun y : Ω ↦ ‖φ‖ * ‖f y‖) hχ_meas
    (hf.norm.const_mul ‖φ‖) (fun m ↦ Filter.Eventually.of_forall (hχ_bound m))
    (Filter.Eventually.of_forall hχ_tendsto)
  exact tendsto_nhds_unique hlim_final (by simp [hstep_m])

/-- An integrable vector field on $B(0, R)$ orthogonal in $L^2(\nu)$ to every smooth compactly
supported vector field on $B(0, R)$ vanishes $\nu$-almost everywhere. -/
lemma ae_eq_zero_of_forall_integral_inner_contDiff_eq_zero
    {R : ℝ} (hR : 0 < R)
    {ν : Measure (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1))))}
    {f : (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) →
        EuclideanSpace ℝ (Fin (n + 1))}
    (hf : Integrable f ν)
    (h : ∀ Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Metric.ball 0 R →
        ∫ y, ⟪Φ y, f y⟫ ∂ν = 0) :
    f =ᵐ[ν] 0 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  refine ae_eq_zero_of_forall_integral_contDiff_smul_eq_zero hR hf fun φ hφ hφc hφs ↦ ?_
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_zero_right]
  have hint : Integrable (fun y : Ω ↦ φ y • f y) ν := by
    obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ.continuous
    refine (hf.norm.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable.smul
        hf.aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  have hcomm : ⟪v, ∫ y : Ω, φ y • f y ∂ν⟫ = ∫ y : Ω, ⟪v, φ y • f y⟫ ∂ν :=
    ((innerSL ℝ v).integral_comp_comm hint).symm
  rw [hcomm]
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ φ x • v
  have hΦ_smooth : ContDiff ℝ ∞ Φ := hφ.smul contDiff_const
  have hΦ_supp : HasCompactSupport Φ := hφc.smul_right
  have hΦ_sub : tsupport Φ ⊆ Metric.ball 0 R :=
    (closure_mono (Function.support_smul_subset_left φ fun _ ↦ v)).trans hφs
  have heq : (fun y : Ω ↦ ⟪v, φ y • f y⟫) = (fun y : Ω ↦ ⟪Φ y, f y⟫) := by
    funext y
    dsimp only [Φ]
    rw [inner_smul_right, inner_smul_left]
    simp
  rw [heq]
  exact h Φ hΦ_smooth hΦ_supp hΦ_sub

/-- No point of an open domain $\Omega \subset \mathbb{R}^{n+1}$ ($n \ge 1$) can lie simultaneously
in the reduced boundaries of three pairwise disjoint sets. -/
lemma not_mem_three_reducedBoundary (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h23 : Disjoint U₂ U₃)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx1 : x ∈ TauCeti.reducedBoundary volume Ω U₁)
    (hx2 : x ∈ TauCeti.reducedBoundary volume Ω U₂)
    (hx3 : x ∈ TauCeti.reducedBoundary volume Ω U₃) :
    False := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hd1 := TauCeti.hasDensityAt_of_mem_reducedBoundary hdim hx1
  have hd2 := TauCeti.hasDensityAt_of_mem_reducedBoundary hdim hx2
  have hd3 := TauCeti.hasDensityAt_of_mem_reducedBoundary hdim hx3
  rw [TauCeti.hasDensityAt_iff] at hd1 hd2 hd3
  have hsum : Tendsto
      (fun r ↦ volume (U₁ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) +
        volume (U₂ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) +
        volume (U₃ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ≥0∞) + 1 / 2 + 1 / 2)) :=
    (hd1.add hd2).add hd3
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.isOpen_iff.mp Ω.isOpen x (TauCeti.reducedBoundary_subset hx1)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (U₁ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) +
        volume (U₂ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) +
        volume (U₃ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hr_lt⟩
    have hcbΩ : Metric.closedBall x r ⊆ Ω :=
      (Metric.closedBall_subset_ball hr_lt).trans hr₀Ω
    have hnm1 : NullMeasurableSet (U₁ ∩ Metric.closedBall x r) volume := by
      have heq : U₁ ∩ Metric.closedBall x r = (U₁ ∩ Ω) ∩ Metric.closedBall x r := by
        ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcbΩ h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]
      exact (TauCeti.nullMeasurableSet_inter_of_mem_reducedBoundary hx1).inter
        isClosed_closedBall.measurableSet.nullMeasurableSet
    have hnm2 : NullMeasurableSet (U₂ ∩ Metric.closedBall x r) volume := by
      have heq : U₂ ∩ Metric.closedBall x r = (U₂ ∩ Ω) ∩ Metric.closedBall x r := by
        ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcbΩ h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]
      exact (TauCeti.nullMeasurableSet_inter_of_mem_reducedBoundary hx2).inter
        isClosed_closedBall.measurableSet.nullMeasurableSet
    have hnm3 : NullMeasurableSet (U₃ ∩ Metric.closedBall x r) volume := by
      have heq : U₃ ∩ Metric.closedBall x r = (U₃ ∩ Ω) ∩ Metric.closedBall x r := by
        ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcbΩ h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]
      exact (TauCeti.nullMeasurableSet_inter_of_mem_reducedBoundary hx3).inter
        isClosed_closedBall.measurableSet.nullMeasurableSet
    have hd12 : AEDisjoint volume (U₁ ∩ Metric.closedBall x r) (U₂ ∩ Metric.closedBall x r) :=
      (h12.mono inter_subset_left inter_subset_left).aedisjoint
    have hd123 : AEDisjoint volume
        ((U₁ ∩ Metric.closedBall x r) ∪ (U₂ ∩ Metric.closedBall x r))
        (U₃ ∩ Metric.closedBall x r) := by
      refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_union_left]
      exact ⟨h13.mono inter_subset_left inter_subset_left,
        h23.mono inter_subset_left inter_subset_left⟩
    have hvol_sum :
        volume (U₁ ∩ Metric.closedBall x r) + volume (U₂ ∩ Metric.closedBall x r) +
          volume (U₃ ∩ Metric.closedBall x r) ≤ volume (Metric.closedBall x r) := by
      rw [← measure_union₀ hnm2 hd12, ← measure_union₀ hnm3 hd123]
      refine measure_mono ?_
      intro z hz
      rcases hz with (hz | hz) | hz <;> exact hz.2
    have hB0 : volume (Metric.closedBall x r) ≠ 0 :=
      (Metric.measure_closedBall_pos volume x hr_pos).ne'
    have hBtop : volume (Metric.closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    calc (volume (U₁ ∩ Metric.closedBall x r) + volume (U₂ ∩ Metric.closedBall x r) +
            volume (U₃ ∩ Metric.closedBall x r)) / volume (Metric.closedBall x r)
        ≤ volume (Metric.closedBall x r) / volume (Metric.closedBall x r) :=
          ENNReal.div_le_div_right hvol_sum _
      _ = 1 := ENNReal.div_self hB0 hBtop
  have hle : (1 / 2 : ℝ≥0∞) + 1 / 2 + 1 / 2 ≤ 1 := le_of_tendsto hsum hev
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have hreal : ((1 / 2 : ℝ≥0∞) + 1 / 2 + 1 / 2).toReal ≤ (1 : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hhalf, hhalf⟩) hhalf,
    ENNReal.toReal_add hhalf hhalf, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at hreal
  norm_num at hreal

end DivergenceAndDensity

section BoundaryPairing

variable {n : ℕ}

/-- Every open complementary component of a closed set $E$ with locally finite $\mathcal{H}^n$
measure has locally integrable indicator and finite perimeter on $B(0, R)$, and the sum of the
variation measures of all components is a finite measure on $B(0, R)$. -/
lemma tsum_variationMeasure_univ_lt_top
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hU_union : ⋃ k, U k = Eᶜ) {R : ℝ} (hR : 0 < R)
    (hE_haus : μH[n] (E ∩ Metric.closedBall 0 R) < ⊤) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    (∀ k, LocallyIntegrableOn ((U k).indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
      Ω volume) ∧
    (∀ k, TauCeti.totalVariationOn volume Ω ((U k).indicator 1) < ⊤) ∧
    (∀ k, TauCeti.variationMeasure volume Ω ((U k).indicator 1) Set.univ =
      TauCeti.perimeter volume Ω (U k)) ∧
    Measure.sum (fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)) Set.univ < ⊤ := by
  intro Ω
  have hloc : ∀ k, LocallyIntegrableOn
      ((U k).indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) Ω volume := fun k ↦
    ((locallyIntegrable_const (1 : ℝ)).indicator (hU_open k).measurableSet).locallyIntegrableOn _
  have htsum_perim : ∑' k : ℕ, TauCeti.perimeter volume Ω (U k) < ⊤ := by
    refine lt_of_le_of_lt
      (tsum_perimeter_components_le hE_closed hU_open hU_disj hU_union hR) ?_
    refine ENNReal.mul_lt_top ?_ hE_haus
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) ?_
    exact measure_closedBall_lt_top
  have htv_lt : ∀ k, TauCeti.totalVariationOn volume Ω ((U k).indicator 1) < ⊤ := fun k ↦ by
    rw [← TauCeti.perimeter_def]
    exact lt_of_le_of_lt (le_tsum (f := fun j ↦ TauCeti.perimeter volume Ω (U j)) k) htsum_perim
  have hv_eq : ∀ k, TauCeti.variationMeasure volume Ω ((U k).indicator 1) Set.univ =
      TauCeti.perimeter volume Ω (U k) := fun k ↦ by
    rw [TauCeti.variationMeasure_univ (hloc k) (fun K _ hKΩ ↦ ⟨Ω, hKΩ, (htv_lt k).ne⟩),
      TauCeti.perimeter_def]
  refine ⟨hloc, htv_lt, hv_eq, ?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [hv_eq]
  exact htsum_perim

private lemma ae_reducedBoundary_pairing_aux (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hU_union : ⋃ k, U k = Eᶜ) {R : ℝ} (hR : 0 < R)
    (hloc : ∀ k, LocallyIntegrableOn
      ((U k).indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
      (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) volume)
    (htv_lt : ∀ k, TauCeti.totalVariationOn volume
      (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      ((U k).indicator 1) < ⊤)
    (σ_k : ℕ → Measure (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    (σ : Measure (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    (hσ_k_def : σ_k = fun k ↦ TauCeti.variationMeasure volume
      (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      ((U k).indicator 1))
    (hσ_def : σ = Measure.sum σ_k)
    [∀ k, IsFiniteMeasure (σ_k k)] [IsFiniteMeasure σ] :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ᵐ y : Ω ∂σ, ∃ i j : ℕ, i < j ∧
      (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U i) ∧
      (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U j) ∧
      TauCeti.outerNormal volume Ω (U j) y = -TauCeti.outerNormal volume Ω (U i) y ∧
      (σ_k i).rnDeriv σ y = (2 : ℝ≥0∞)⁻¹ ∧
      (σ_k j).rnDeriv σ y = (2 : ℝ≥0∞)⁻¹ ∧
      ∀ k, k ≠ i → k ≠ j → (σ_k k).rnDeriv σ y = 0 := by
  intro Ω
  subst hσ_def
  subst hσ_k_def
  let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
  let σ : Measure Ω := Measure.sum σ_k
  have hσ_le : ∀ k, σ_k k ≤ σ := fun k ↦ Measure.le_sum σ_k k
  have hσ_ac : ∀ k, σ_k k ≪ σ := fun k ↦ (hσ_le k).absolutelyContinuous
  have hvolE : volume E = 0 :=
    volume_eq_zero_of_hausdorffMeasure_inter_ball_lt_top hE_closed hE_haus
  -- Step 1: ∑' k, (σ_k k).rnDeriv σ y = 1 for σ-a.e. y.
  have htsum_rn : (fun y : Ω ↦ ∑' k, (σ_k k).rnDeriv σ y) =ᵐ[σ] fun _ ↦ (1 : ℝ≥0∞) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Measurable.tsum fun k ↦ (σ_k k).measurable_rnDeriv σ) measurable_const
      fun s hs _ ↦ ?_
    rw [lintegral_tsum fun k ↦ ((σ_k k).measurable_rnDeriv σ).aemeasurable]
    have hterm : ∀ k, ∫⁻ y in s, (σ_k k).rnDeriv σ y ∂σ = σ_k k s := fun k ↦ by
      rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq (σ_k k) σ (hσ_ac k)]
    simp_rw [hterm]
    rw [setLIntegral_one]
    exact (Measure.sum_apply σ_k hs).symm
  -- Step 2: For every k and σ-a.e. y, (σ_k k).rnDeriv σ y ≠ 0 → y ∈ ∂*(U k).
  have hmem_of_pos : ∀ᵐ y : Ω ∂σ, ∀ k,
      (σ_k k).rnDeriv σ y ≠ 0 →
        (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U k) := by
    rw [ae_all_iff]
    intro k
    let A : Set Ω := {y | (y : EuclideanSpace ℝ (Fin (n + 1))) ∉
      TauCeti.reducedBoundary volume Ω (U k)}
    have hA_null : σ_k k A = 0 := by
      simpa [A, ae_iff] using TauCeti.ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := U k)
    let B : Set Ω := toMeasurable (σ_k k) A
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable (σ_k k) A
    have hB_null : σ_k k B = 0 := by rw [measure_toMeasurable]; exact hA_null
    have hlint : ∫⁻ y in B, (σ_k k).rnDeriv σ y ∂σ = 0 := by
      rw [← withDensity_apply _ hB_meas, Measure.withDensity_rnDeriv_eq (σ_k k) σ (hσ_ac k),
        hB_null]
    have hae_B : ∀ᵐ y : Ω ∂σ.restrict B, (σ_k k).rnDeriv σ y = 0 :=
      (lintegral_eq_zero_iff' ((σ_k k).measurable_rnDeriv σ).aemeasurable).mp hlint
    rw [ae_restrict_iff' hB_meas] at hae_B
    filter_upwards [hae_B] with y hy hne
    by_contra hnot
    exact hne (hy (subset_toMeasurable (σ_k k) A hnot))
  -- Step 3: For every k and σ-a.e. y, outerNormal agrees with -polarDensity when rnDeriv ≠ 0.
  have houter_eq : ∀ k,
      (fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal • TauCeti.outerNormal volume Ω (U k) y) =ᵐ[σ]
        fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal •
          (-TauCeti.polarDensity volume Ω ((U k).indicator 1) y) := by
    intro k
    let A : Set Ω := {y | TauCeti.outerNormal volume Ω (U k) y ≠
      -TauCeti.polarDensity volume Ω ((U k).indicator 1) y}
    have hA_null : σ_k k A = 0 := by
      simpa [A, ae_iff] using TauCeti.ae_outerNormal_eq (μ := volume) (Ω := Ω) (s := U k)
    let B : Set Ω := toMeasurable (σ_k k) A
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable (σ_k k) A
    have hB_null : σ_k k B = 0 := by rw [measure_toMeasurable]; exact hA_null
    have hlint : ∫⁻ y in B, (σ_k k).rnDeriv σ y ∂σ = 0 := by
      rw [← withDensity_apply _ hB_meas, Measure.withDensity_rnDeriv_eq (σ_k k) σ (hσ_ac k),
        hB_null]
    have hae_B : ∀ᵐ y : Ω ∂σ.restrict B, (σ_k k).rnDeriv σ y = 0 :=
      (lintegral_eq_zero_iff' ((σ_k k).measurable_rnDeriv σ).aemeasurable).mp hlint
    rw [ae_restrict_iff' hB_meas] at hae_B
    filter_upwards [hae_B] with y hy
    by_cases hyB : y ∈ B
    · simp [hy hyB]
    · have hnotA : y ∉ A := fun hA ↦ hyB (subset_toMeasurable (σ_k k) A hA)
      dsimp only [A] at hnotA
      rw [not_not.mp hnotA]
  -- Step 4: The weighted sum of outer normals vanishes σ-a.e.
  let g : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 1)) := fun k y ↦
    ((σ_k k).rnDeriv σ y).toReal • TauCeti.outerNormal volume Ω (U k) y
  let v : Ω → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦ ∑' k, g k y
  have hg_meas : ∀ k, AEStronglyMeasurable (g k) σ := fun k ↦ by
    have hp : Measurable (fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal •
        (-TauCeti.polarDensity volume Ω ((U k).indicator 1) y)) :=
      ((σ_k k).measurable_rnDeriv σ).ennreal_toReal.smul
        (TauCeti.measurable_polarDensity.neg)
    exact hp.aestronglyMeasurable.congr (houter_eq k).symm
  have hg_norm_ae : ∀ᵐ y : Ω ∂σ, ∀ k, ‖g k y‖ ≤ ((σ_k k).rnDeriv σ y).toReal := by
    filter_upwards [hmem_of_pos] with y hy k
    dsimp only [g]
    by_cases h0 : (σ_k k).rnDeriv σ y = 0
    · simp [h0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        TauCeti.norm_outerNormal (hy k h0), mul_one]
  have htsum_toReal_ae : ∀ᵐ y : Ω ∂σ,
      Summable (fun k ↦ ((σ_k k).rnDeriv σ y).toReal) ∧
        ∑' k, ((σ_k k).rnDeriv σ y).toReal = 1 := by
    filter_upwards [htsum_rn] with y hy
    have hne_top : ∑' k, (σ_k k).rnDeriv σ y ≠ ⊤ := by rw [hy]; exact ENNReal.one_ne_top
    refine ⟨ENNReal.summable_toReal hne_top, ?_⟩
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ ne_top_of_le_ne_top hne_top
      (le_tsum (f := fun j ↦ (σ_k j).rnDeriv σ y) k)), hy]
    simp
  have hv_int : Integrable v σ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact AEStronglyMeasurable.tsum hg_meas
    · filter_upwards [hg_norm_ae, htsum_toReal_ae] with y hgn ⟨hsum, hsum1⟩
      have hsumm_norm : Summable (fun k ↦ ‖g k y‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgn hsum
      calc ‖v y‖ ≤ ∑' k, ‖g k y‖ := norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' k, ((σ_k k).rnDeriv σ y).toReal := hsumm_norm.tsum_le_tsum hgn hsum
        _ = 1 := hsum1
  have hv_zero : v =ᵐ[σ] 0 := by
    refine ae_eq_zero_of_forall_integral_inner_contDiff_eq_zero hR hv_int fun Φ hΦ hΦc hΦs ↦ ?_
    obtain ⟨M, hM⟩ := hΦc.exists_bound_of_continuous hΦ.continuous
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
    have hinner_eq : (fun y : Ω ↦ ⟪Φ y, v y⟫) =ᵐ[σ] fun y : Ω ↦ ∑' k, ⟪Φ y, g k y⟫ := by
      filter_upwards [hg_norm_ae, htsum_toReal_ae] with y hgn ⟨hsum, _⟩
      have hsumm : Summable (fun k ↦ g k y) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgn hsum)
      exact (innerSL ℝ (Φ y)).map_tsum hsumm
    rw [integral_congr_ae hinner_eq]
    have hterm_meas : ∀ k, AEStronglyMeasurable (fun y : Ω ↦ ⟪Φ y, g k y⟫) σ := fun k ↦
      continuous_inner.comp_aestronglyMeasurable
        ((hΦ.continuous.comp continuous_subtype_val).aestronglyMeasurable.prodMk (hg_meas k))
    have hterm_lint : ∑' k, ∫⁻ y : Ω, ‖⟪Φ y, g k y⟫‖ₑ ∂σ ≠ ⊤ := by
      have hle_k : ∀ k, ∫⁻ y : Ω, ‖⟪Φ y, g k y⟫‖ₑ ∂σ ≤ ENNReal.ofReal M * σ_k k Set.univ := by
        intro k
        calc ∫⁻ y : Ω, ‖⟪Φ y, g k y⟫‖ₑ ∂σ
            ≤ ∫⁻ y : Ω, ENNReal.ofReal M * (σ_k k).rnDeriv σ y ∂σ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hg_norm_ae, htsum_rn] with y hgn hsum1
              have hfin : (σ_k k).rnDeriv σ y ≠ ⊤ :=
                ne_top_of_le_ne_top (by rw [hsum1]; exact ENNReal.one_ne_top)
                  (le_tsum (f := fun j ↦ (σ_k j).rnDeriv σ y) k)
              have hnb : ‖⟪Φ y, g k y⟫‖ ≤ M * ((σ_k k).rnDeriv σ y).toReal :=
                (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul (hM y) (hgn k) (norm_nonneg _) hM0)
              rw [← ofReal_norm]
              calc ENNReal.ofReal ‖⟪Φ y, g k y⟫‖
                  ≤ ENNReal.ofReal (M * ((σ_k k).rnDeriv σ y).toReal) :=
                    ENNReal.ofReal_le_ofReal hnb
                _ = ENNReal.ofReal M * ENNReal.ofReal ((σ_k k).rnDeriv σ y).toReal :=
                    ENNReal.ofReal_mul hM0
                _ = ENNReal.ofReal M * (σ_k k).rnDeriv σ y := by
                    rw [ENNReal.ofReal_toReal hfin]
          _ = ENNReal.ofReal M * ∫⁻ y : Ω, (σ_k k).rnDeriv σ y ∂σ :=
              lintegral_const_mul _ ((σ_k k).measurable_rnDeriv σ)
          _ = ENNReal.ofReal M * σ_k k Set.univ := by
              rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
                Measure.withDensity_rnDeriv_eq (σ_k k) σ (hσ_ac k)]
      have hsum_le : ∑' k, ∫⁻ y : Ω, ‖⟪Φ y, g k y⟫‖ₑ ∂σ ≤ ENNReal.ofReal M * σ Set.univ := by
        calc ∑' k, ∫⁻ y : Ω, ‖⟪Φ y, g k y⟫‖ₑ ∂σ
            ≤ ∑' k, ENNReal.ofReal M * σ_k k Set.univ := tsum_le_tsum hle_k
          _ = ENNReal.ofReal M * ∑' k, σ_k k Set.univ := ENNReal.tsum_mul_left
          _ = ENNReal.ofReal M * σ Set.univ := by
              rw [Measure.sum_apply _ MeasurableSet.univ]
      exact ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _)).ne
        hsum_le
    rw [integral_tsum hterm_meas hterm_lint]
    have hdiv_eq : ∀ k, ∫ y : Ω, ⟪Φ y, g k y⟫ ∂σ =
        ∫ x in U k, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (n + 1))) ∂volume := fun k ↦ by
      have h1 : (fun y : Ω ↦ ⟪Φ y, g k y⟫) =
          fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal *
            ⟪Φ y, TauCeti.outerNormal volume Ω (U k) y⟫ := by
        funext y; dsimp only [g]; rw [inner_smul_right]
      rw [h1, integral_toReal_rnDeriv_mul (hσ_ac k)]
      rw [← TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal (hloc k)
        (fun K _ hKΩ ↦ ⟨Ω, hKΩ, (htv_lt k).ne⟩) (hΦ.of_le (by simp)) hΦc hΦs]
      rw [← integral_indicator (hU_open k).measurableSet]
      congr 1; funext x
      by_cases hx : x ∈ U k <;> simp [hx]
    simp_rw [hdiv_eq]
    have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
    have htr_int : Integrable (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)))) volume := by
      let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      have htr : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (n + 1)))) =
          fun x ↦ ∑ i, fderiv ℝ (fun y ↦ ⟪b i, Φ y⟫) x (b i) := by
        funext x
        rw [LinearMap.trace_eq_sum_inner _ b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hΦ1.differentiable one_ne_zero x)]
        simp
      rw [htr]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hg : ContDiff ℝ 1 fun x ↦ ⟪b i, Φ x⟫ := contDiff_const.inner ℝ hΦ1
      have hgc : HasCompactSupport fun x ↦ ⟪b i, Φ x⟫ :=
        hΦc.comp_left (g := fun w ↦ ⟪b i, w⟫) (inner_zero_right _)
      exact ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
        ).integrable_of_hasCompactSupport (hgc.fderiv_apply (𝕜 := ℝ) (b i))
    rw [← integral_iUnion (fun k ↦ (hU_open k).measurableSet) hU_disj htr_int.integrableOn,
      hU_union]
    have hcompl_ae : (Eᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume] Set.univ :=
      ae_eq_univ.mpr (by simpa using hvolE)
    rw [setIntegral_congr_set hcompl_ae, setIntegral_univ]
    exact integral_trace_fderiv_eq_zero hΦ1 hΦc
  -- Step 5: Pointwise pairing from Steps 1, 2, 4, and not_mem_three_reducedBoundary.
  filter_upwards [htsum_rn, hmem_of_pos, htsum_toReal_ae, hv_zero]
    with y hsum_rn hmem ⟨hsum_real, hsum_real_one⟩ hv0
  have hne_top : ∀ k, (σ_k k).rnDeriv σ y ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top (by rw [hsum_rn]; exact ENNReal.one_ne_top)
      (le_tsum (f := fun j ↦ (σ_k j).rnDeriv σ y) k)
  have hex1 : ∃ i, (σ_k i).rnDeriv σ y ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑' k, (σ_k k).rnDeriv σ y = 0 := by simp [hall]
    rw [hsum_rn] at this
    exact one_ne_zero this
  obtain ⟨i₀, hi₀⟩ := hex1
  have hex2 : ∃ j, j ≠ i₀ ∧ (σ_k j).rnDeriv σ y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hv_single : v y = g i₀ y := by
      dsimp only [v]
      refine tsum_eq_single i₀ fun k hk ↦ ?_
      dsimp only [g]
      simp [hall k hk]
    have hgi₀_zero : g i₀ y = 0 := by
      rw [← hv_single]
      exact hv0
    have hnorm0 : ‖g i₀ y‖ = 0 := by rw [hgi₀_zero, norm_zero]
    dsimp only [g] at hnorm0
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      TauCeti.norm_outerNormal (hmem i₀ hi₀), mul_one] at hnorm0
    have hpos : 0 < ((σ_k i₀).rnDeriv σ y).toReal :=
      ENNReal.toReal_pos hi₀ (hne_top i₀)
    linarith
  obtain ⟨j₀, hj₀_ne, hj₀⟩ := hex2
  have hno3 : ∀ k, k ≠ i₀ → k ≠ j₀ → (σ_k k).rnDeriv σ y = 0 := by
    intro k hki hkj
    by_contra hk
    exact not_mem_three_reducedBoundary hn (hU_disj hj₀_ne.symm) (hU_disj hki.symm)
      (hU_disj hkj.symm) (hmem i₀ hi₀) (hmem j₀ hj₀) (hmem k hk)
  have hpair_sum : ((σ_k i₀).rnDeriv σ y).toReal + ((σ_k j₀).rnDeriv σ y).toReal = 1 := by
    have h1 : ∑' k, ((σ_k k).rnDeriv σ y).toReal =
        ((σ_k i₀).rnDeriv σ y).toReal + ((σ_k j₀).rnDeriv σ y).toReal := by
      rw [tsum_eq_sum (s := ({i₀, j₀} : Finset ℕ))]
      · rw [Finset.sum_pair hj₀_ne.symm]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hno3 k hk.1 hk.2]
    linarith
  have hpair_vec : g i₀ y + g j₀ y = 0 := by
    have h1 : v y = g i₀ y + g j₀ y := by
      dsimp only [v]
      rw [tsum_eq_sum (s := ({i₀, j₀} : Finset ℕ))]
      · rw [Finset.sum_pair hj₀_ne.symm]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        dsimp only [g]
        simp [hno3 k hk.1 hk.2]
    rw [← h1]
    exact hv0
  have hgi_eq_neg : g i₀ y = -g j₀ y := eq_neg_of_add_eq_zero_left hpair_vec
  have hnorm_eq : ((σ_k i₀).rnDeriv σ y).toReal = ((σ_k j₀).rnDeriv σ y).toReal := by
    have h1 : ‖g i₀ y‖ = ‖g j₀ y‖ := by rw [hgi_eq_neg, norm_neg]
    dsimp only [g] at h1
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg,
      TauCeti.norm_outerNormal (hmem i₀ hi₀), TauCeti.norm_outerNormal (hmem j₀ hj₀),
      mul_one, mul_one] at h1
    exact h1
  have hwi : ((σ_k i₀).rnDeriv σ y).toReal = 1 / 2 := by linarith
  have hwj : ((σ_k j₀).rnDeriv σ y).toReal = 1 / 2 := by linarith
  have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hrn_i : (σ_k i₀).rnDeriv σ y = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal (hne_top i₀), hwi, hhalf]
  have hrn_j : (σ_k j₀).rnDeriv σ y = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal (hne_top j₀), hwj, hhalf]
  have hν_opp : TauCeti.outerNormal volume Ω (U j₀) y =
      -TauCeti.outerNormal volume Ω (U i₀) y := by
    dsimp only [g] at hpair_vec
    rw [hwi, hwj, ← smul_add] at hpair_vec
    have hadd0 : TauCeti.outerNormal volume Ω (U i₀) y +
        TauCeti.outerNormal volume Ω (U j₀) y = 0 :=
      (smul_eq_zero.mp hpair_vec).resolve_left (by norm_num)
    exact eq_neg_of_add_eq_zero_right hadd0
  rcases lt_or_gt_of_ne hj₀_ne.symm with hlt | hgt
  · exact ⟨i₀, j₀, hlt, hmem i₀ hi₀, hmem j₀ hj₀, hν_opp, hrn_i, hrn_j, hno3⟩
  · refine ⟨j₀, i₀, hgt, hmem j₀ hj₀, hmem i₀ hi₀, ?_, hrn_j, hrn_i,
      fun k hkj hki ↦ hno3 k hki hkj⟩
    rw [hν_opp, neg_neg]

/-- **Reduced-boundary pairing theorem.** For a closed set $E \subset \mathbb{R}^{n+1}$ ($n \ge 1$)
with locally finite $\mathcal{H}^n$-measure and open pairwise disjoint complementary components
$(U_k)$ covering $E^c$, let $\sigma_k = |D\chi_{U_k}|$ on $\Omega = B(0, R)$ and
$\sigma = \sum_k \sigma_k$. Then at $\sigma$-a.e. point $y \in \Omega$, there exists a unique pair
$i < j$ such that $y \in \partial^* U_i \cap \partial^* U_j$, the outer normals are opposite
($\nu_{U_j}(y) = -\nu_{U_i}(y)$), $d\sigma_i/d\sigma = d\sigma_j/d\sigma = 1/2$, and
$d\sigma_k/d\sigma = 0$ for all $k \notin \{i, j\}$. -/
lemma ae_reducedBoundary_pairing (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hU_union : ⋃ k, U k = Eᶜ) {R : ℝ} (hR : 0 < R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
    let σ : Measure Ω := Measure.sum σ_k
    ∀ᵐ y : Ω ∂σ, ∃ i j : ℕ, i < j ∧
      (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U i) ∧
      (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U j) ∧
      TauCeti.outerNormal volume Ω (U j) y = -TauCeti.outerNormal volume Ω (U i) y ∧
      (σ_k i).rnDeriv σ y = (2 : ℝ≥0∞)⁻¹ ∧
      (σ_k j).rnDeriv σ y = (2 : ℝ≥0∞)⁻¹ ∧
      ∀ k, k ≠ i → k ≠ j → (σ_k k).rnDeriv σ y = 0 := by
  obtain ⟨hloc, htv_lt, hv_eq, hσ_lt⟩ :=
    tsum_variationMeasure_univ_lt_top hE_closed hU_open hU_disj hU_union hR (hE_haus R hR)
  have hfin_k : ∀ k, IsFiniteMeasure
      (TauCeti.variationMeasure volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ((U k).indicator 1)) :=
    fun k ↦ ⟨by rw [hv_eq k, TauCeti.perimeter_def]; exact htv_lt k⟩
  have hfin : IsFiniteMeasure (Measure.sum fun k ↦
      TauCeti.variationMeasure volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ((U k).indicator 1)) :=
    ⟨hσ_lt⟩
  exact @ae_reducedBoundary_pairing_aux n hn E hE_closed hE_haus U hU_open hU_disj hU_union R hR
    hloc htv_lt _ _ rfl rfl hfin_k hfin

private lemma integral_piecewiseConst_trace_fderiv_eq_aux
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hU_union : ⋃ k, U k = Eᶜ) {R : ℝ}
    (hloc : ∀ k, LocallyIntegrableOn
      ((U k).indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
      (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) volume)
    (htv_lt : ∀ k, TauCeti.totalVariationOn volume
      (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      ((U k).indicator 1) < ⊤)
    (σ_k : ℕ → Measure (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    (σ : Measure (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    (hσ_k_def : σ_k = fun k ↦ TauCeti.variationMeasure volume
      (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      ((U k).indicator 1))
    (hσ_def : σ = Measure.sum σ_k)
    [∀ k, IsFiniteMeasure (σ_k k)] [IsFiniteMeasure σ]
    {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ∀ k, ∀ x ∈ U k, g x = a k)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball 0 R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))) * g x ∂volume =
      ∫ y : Ω, ∑' k, a k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫ ∂σ := by
  intro Ω
  subst hσ_def
  subst hσ_k_def
  let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
  let σ : Measure Ω := Measure.sum σ_k
  have hσ_le : ∀ k, σ_k k ≤ σ := fun k ↦ Measure.le_sum σ_k k
  have hσ_ac : ∀ k, σ_k k ≪ σ := fun k ↦ (hσ_le k).absolutelyContinuous
  have hvolE : volume E = 0 :=
    volume_eq_zero_of_hausdorffMeasure_inter_ball_lt_top hE_closed hE_haus
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (ha 0)
  let divφ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (fderiv ℝ φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  have hdivφ_int : Integrable divφ volume := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    have htr : divφ = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ ⟪b i, φ y⟫) x (b i) := by
      funext x; dsimp only [divφ]
      rw [LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hφ.differentiable one_ne_zero x)]
      simp
    rw [htr]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hgi : ContDiff ℝ 1 fun x ↦ ⟪b i, φ x⟫ := contDiff_const.inner ℝ hφ
    have hgic : HasCompactSupport fun x ↦ ⟪b i, φ x⟫ :=
      hφc.comp_left (g := fun w ↦ ⟪b i, w⟫) (inner_zero_right _)
    exact ((hgi.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (hgic.fderiv_apply (𝕜 := ℝ) (b i))
  have hg_ae_eq : g =ᵐ[volume] fun x ↦ ∑' k, (U k).indicator (fun _ ↦ a k) x := by
    have hcompl : ∀ᵐ x ∂volume, x ∈ Eᶜ := by
      rw [ae_iff]; simpa using hvolE
    filter_upwards [hcompl] with x hx
    rw [← hU_union, Set.mem_iUnion] at hx
    obtain ⟨k, hxk⟩ := hx
    rw [hg k x hxk]
    symm
    rw [tsum_eq_single k]
    · simp [hxk]
    · intro j hjk
      have hnot : x ∉ U j := Set.disjoint_left.mp (hU_disj hjk.symm) hxk
      simp [hnot]
  have hg_meas : AEStronglyMeasurable g volume := by
    refine AEStronglyMeasurable.congr ?_ hg_ae_eq.symm
    exact AEStronglyMeasurable.tsum fun k ↦
      aestronglyMeasurable_const.indicator (hU_open k).measurableSet
  have hg_bound : ∀ᵐ x ∂volume, ‖g x‖ ≤ M := by
    have hcompl : ∀ᵐ x ∂volume, x ∈ Eᶜ := by
      rw [ae_iff]; simpa using hvolE
    filter_upwards [hcompl] with x hx
    rw [← hU_union, Set.mem_iUnion] at hx
    obtain ⟨k, hxk⟩ := hx
    rw [hg k x hxk, Real.norm_eq_abs]
    exact ha k
  have hprod_int : Integrable (fun x ↦ divφ x * g x) volume := by
    refine (hdivφ_int.norm.mul_const M).mono' (hdivφ_int.aestronglyMeasurable.mul hg_meas) ?_
    filter_upwards [hg_bound] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hcompl_ae : (Eᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume] Set.univ :=
    ae_eq_univ.mpr (by simpa using hvolE)
  have hLHS : ∫ x, divφ x * g x ∂volume =
      ∑' k, a k * ∫ y : Ω, ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫ ∂σ_k k := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl_ae.symm, ← hU_union,
      integral_iUnion (fun k ↦ (hU_open k).measurableSet) hU_disj hprod_int.integrableOn]
    refine tsum_congr fun k ↦ ?_
    have heq_k : ∫ x in U k, divφ x * g x ∂volume = a k * ∫ x in U k, divφ x ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hU_open k).measurableSet fun x hx ↦ ?_
      rw [hg k x hx, mul_comm]
    rw [heq_k, ← integral_indicator (hU_open k).measurableSet]
    have hind : (U k).indicator divφ = fun x ↦ divφ x * (U k).indicator 1 x := by
      funext x; by_cases hx : x ∈ U k <;> simp [hx]
    rw [hind]
    congr 1
    exact TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal (hloc k)
      (fun K _ hKΩ ↦ ⟨Ω, hKΩ, (htv_lt k).ne⟩) hφ hφc hφs
  rw [hLHS]
  -- Convert RHS tsum of integrals into integral of tsum via integral_tsum.
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hMφ0 : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 0)
  have houter_eq : ∀ k, ∀ᵐ y : Ω ∂σ,
      ((σ_k k).rnDeriv σ y).toReal * ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫ =
        ((σ_k k).rnDeriv σ y).toReal *
          ⟪φ y, -TauCeti.polarDensity volume Ω ((U k).indicator 1) y⟫ := by
    intro k
    let A : Set Ω := {y | TauCeti.outerNormal volume Ω (U k) y ≠
      -TauCeti.polarDensity volume Ω ((U k).indicator 1) y}
    have hA_null : σ_k k A = 0 := by
      simpa [A, ae_iff] using TauCeti.ae_outerNormal_eq (μ := volume) (Ω := Ω) (s := U k)
    let B : Set Ω := toMeasurable (σ_k k) A
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable (σ_k k) A
    have hB_null : σ_k k B = 0 := by rw [measure_toMeasurable]; exact hA_null
    have hlint : ∫⁻ y in B, (σ_k k).rnDeriv σ y ∂σ = 0 := by
      rw [← withDensity_apply _ hB_meas, Measure.withDensity_rnDeriv_eq (σ_k k) σ (hσ_ac k),
        hB_null]
    have hae_B : ∀ᵐ y : Ω ∂σ.restrict B, (σ_k k).rnDeriv σ y = 0 :=
      (lintegral_eq_zero_iff' ((σ_k k).measurable_rnDeriv σ).aemeasurable).mp hlint
    rw [ae_restrict_iff' hB_meas] at hae_B
    filter_upwards [hae_B] with y hy
    by_cases hyB : y ∈ B
    · simp [hy hyB]
    · have hnotA : y ∉ A := fun hA ↦ hyB (subset_toMeasurable (σ_k k) A hA)
      dsimp only [A] at hnotA
      rw [not_not.mp hnotA]
  have hmem_of_pos : ∀ k, ∀ᵐ y : Ω ∂σ,
      (σ_k k).rnDeriv σ y ≠ 0 →
        (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U k) := by
    intro k
    let A : Set Ω := {y | (y : EuclideanSpace ℝ (Fin (n + 1))) ∉
      TauCeti.reducedBoundary volume Ω (U k)}
    have hA_null : σ_k k A = 0 := by
      simpa [A, ae_iff] using TauCeti.ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := U k)
    let B : Set Ω := toMeasurable (σ_k k) A
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable (σ_k k) A
    have hB_null : σ_k k B = 0 := by rw [measure_toMeasurable]; exact hA_null
    have hlint : ∫⁻ y in B, (σ_k k).rnDeriv σ y ∂σ = 0 := by
      rw [← withDensity_apply _ hB_meas, Measure.withDensity_rnDeriv_eq (σ_k k) σ (hσ_ac k),
        hB_null]
    have hae_B : ∀ᵐ y : Ω ∂σ.restrict B, (σ_k k).rnDeriv σ y = 0 :=
      (lintegral_eq_zero_iff' ((σ_k k).measurable_rnDeriv σ).aemeasurable).mp hlint
    rw [ae_restrict_iff' hB_meas] at hae_B
    filter_upwards [hae_B] with y hy hne
    by_contra hnot
    exact hne (hy (subset_toMeasurable (σ_k k) A hnot))
  have hterm_meas : ∀ k, AEStronglyMeasurable
      (fun y : Ω ↦ a k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫) σ := fun k ↦ by
    have h1 : (fun y : Ω ↦ a k * ((σ_k k).rnDeriv σ y).toReal *
          ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫) =ᵐ[σ]
        fun y : Ω ↦ a k * (((σ_k k).rnDeriv σ y).toReal *
          ⟪φ y, -TauCeti.polarDensity volume Ω ((U k).indicator 1) y⟫) := by
      filter_upwards [houter_eq k] with y hy
      rw [mul_assoc, hy]
    refine AEStronglyMeasurable.congr ?_ h1.symm
    exact aestronglyMeasurable_const.mul
      (((σ_k k).measurable_rnDeriv σ).ennreal_toReal.aestronglyMeasurable.mul
        (continuous_inner.comp_aestronglyMeasurable
          ((hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable.prodMk
            TauCeti.measurable_polarDensity.neg.aestronglyMeasurable)))
  have hterm_lint : ∑' k, ∫⁻ y : Ω,
      ‖a k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫‖ₑ ∂σ ≠ ⊤ := by
    have hle_k : ∀ k, ∫⁻ y : Ω,
        ‖a k * ((σ_k k).rnDeriv σ y).toReal *
          ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫‖ₑ ∂σ ≤
        ENNReal.ofReal (M * Mφ) * σ_k k Set.univ := fun k ↦ by
      calc ∫⁻ y : Ω, ‖a k * ((σ_k k).rnDeriv σ y).toReal *
              ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫‖ₑ ∂σ
          ≤ ∫⁻ y : Ω, ENNReal.ofReal (M * Mφ) * (σ_k k).rnDeriv σ y ∂σ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hmem_of_pos k, Measure.rnDeriv_lt_top (σ_k k) σ] with y hy hfin
            by_cases h0 : (σ_k k).rnDeriv σ y = 0
            · simp [h0]
            · have hnb : ‖a k * ((σ_k k).rnDeriv σ y).toReal *
                  ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫‖ ≤
                  (M * Mφ) * ((σ_k k).rnDeriv σ y).toReal := by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                have hin : |⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫| ≤ Mφ := by
                  calc |⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫|
                      ≤ ‖φ y‖ * ‖TauCeti.outerNormal volume Ω (U k) y‖ :=
                        abs_real_inner_le_norm _ _
                    _ = ‖φ y‖ := by rw [TauCeti.norm_outerNormal (hy h0), mul_one]
                    _ ≤ Mφ := hMφ y
                calc |a k| * ((σ_k k).rnDeriv σ y).toReal *
                      |⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫|
                    ≤ M * ((σ_k k).rnDeriv σ y).toReal * Mφ := by
                      gcongr
                      exact ha k
                  _ = M * Mφ * ((σ_k k).rnDeriv σ y).toReal := by ring
              rw [← ofReal_norm]
              calc ENNReal.ofReal ‖a k * ((σ_k k).rnDeriv σ y).toReal *
                      ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫‖
                  ≤ ENNReal.ofReal ((M * Mφ) * ((σ_k k).rnDeriv σ y).toReal) :=
                    ENNReal.ofReal_le_ofReal hnb
                _ = ENNReal.ofReal (M * Mφ) * ENNReal.ofReal ((σ_k k).rnDeriv σ y).toReal :=
                    ENNReal.ofReal_mul (mul_nonneg hM0 hMφ0)
                _ = ENNReal.ofReal (M * Mφ) * (σ_k k).rnDeriv σ y := by
                    rw [ENNReal.ofReal_toReal hfin.ne]
        _ = ENNReal.ofReal (M * Mφ) * ∫⁻ y : Ω, (σ_k k).rnDeriv σ y ∂σ :=
            lintegral_const_mul _ ((σ_k k).measurable_rnDeriv σ)
        _ = ENNReal.ofReal (M * Mφ) * σ_k k Set.univ := by
            rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
              Measure.withDensity_rnDeriv_eq (σ_k k) σ (hσ_ac k)]
    have hsum_le : ∑' k, ∫⁻ y : Ω,
        ‖a k * ((σ_k k).rnDeriv σ y).toReal *
          ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫‖ₑ ∂σ ≤
        ENNReal.ofReal (M * Mφ) * σ Set.univ := by
      calc _ ≤ ∑' k, ENNReal.ofReal (M * Mφ) * σ_k k Set.univ := tsum_le_tsum hle_k
        _ = ENNReal.ofReal (M * Mφ) * ∑' k, σ_k k Set.univ := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (M * Mφ) * σ Set.univ := by rw [Measure.sum_apply _ MeasurableSet.univ]
    exact ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _)).ne
      hsum_le
  rw [integral_tsum hterm_meas hterm_lint]
  refine tsum_congr fun k ↦ ?_
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_toReal_rnDeriv_mul (hσ_ac k)]

/-- **Divergence integration by parts for piecewise-constant functions.** If $g : \mathbb{R}^{n+1}
\to \mathbb{R}$ takes a uniformly bounded constant value $a_k$ on each open component $U_k$, then
for every $C^1_c(B(0, R))$ vector field $\varphi$, $\int \mathrm{tr}(D\varphi)\, g = \int
\sum_k a_k \frac{d\sigma_k}{d\sigma} \langle \varphi, \nu_{U_k}\rangle\, d\sigma$. -/
lemma integral_piecewiseConst_trace_fderiv_eq
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hU_union : ⋃ k, U k = Eᶜ) {R : ℝ} (hR : 0 < R)
    {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ∀ k, ∀ x ∈ U k, g x = a k)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball 0 R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
    let σ : Measure Ω := Measure.sum σ_k
    ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))) * g x ∂volume =
      ∫ y : Ω, ∑' k, a k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫ ∂σ := by
  obtain ⟨hloc, htv_lt, hv_eq, hσ_lt⟩ :=
    tsum_variationMeasure_univ_lt_top hE_closed hU_open hU_disj hU_union hR (hE_haus R hR)
  have hfin_k : ∀ k, IsFiniteMeasure
      (TauCeti.variationMeasure volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ((U k).indicator 1)) :=
    fun k ↦ ⟨by rw [hv_eq k, TauCeti.perimeter_def]; exact htv_lt k⟩
  have hfin : IsFiniteMeasure (Measure.sum fun k ↦
      TauCeti.variationMeasure volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ((U k).indicator 1)) :=
    ⟨hσ_lt⟩
  exact @integral_piecewiseConst_trace_fderiv_eq_aux n E hE_closed hE_haus U hU_open hU_disj
    hU_union R hloc htv_lt _ _ rfl rfl hfin_k hfin a M ha g hg φ hφ hφc hφs

/-- **Directional derivative integration by parts for piecewise-constant functions.** Specializing
`integral_piecewiseConst_trace_fderiv_eq` to $\varphi(x) = \psi(x)\, e$, for any scalar test
function $\psi \in C^1_c(B(0, R))$ and direction $e \in \mathbb{R}^{n+1}$,
$\int \partial_e \psi(x)\, g(x)\, dx = \int \psi(y) \sum_k a_k \frac{d\sigma_k}{d\sigma}(y)
\langle e, \nu_{U_k}(y)\rangle\, d\sigma(y)$. -/
lemma integral_piecewiseConst_fderiv_apply_eq
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hU_union : ⋃ k, U k = Eᶜ) {R : ℝ} (hR : 0 < R)
    {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ∀ k, ∀ x ∈ U k, g x = a k)
    (e : EuclideanSpace ℝ (Fin (n + 1)))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Metric.ball 0 R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
    let σ : Measure Ω := Measure.sum σ_k
    ∫ x, fderiv ℝ ψ x e * g x ∂volume =
      ∫ y : Ω, ψ y * ∑' k, a k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪e, TauCeti.outerNormal volume Ω (U k) y⟫ ∂σ := by
  intro Ω σ_k σ
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ ψ x • e
  have hφ : ContDiff ℝ 1 φ := hψ.smul contDiff_const
  have hφc : HasCompactSupport φ := hψc.smul_right
  have hφs : tsupport φ ⊆ Metric.ball 0 R :=
    (closure_mono (Function.support_smul_subset_left ψ fun _ ↦ e)).trans hψs
  have hbase := integral_piecewiseConst_trace_fderiv_eq hE_closed hE_haus hU_open hU_disj
    hU_union hR ha hg hφ hφc hφs
  have hLHS : (fun x ↦ fderiv ℝ ψ x e * g x) =
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))) * g x := by
    funext x
    rw [TauCeti.trace_fderiv_smul_const (hψ.differentiable one_ne_zero x) e]
  have hRHS : (fun y : Ω ↦ ∑' k, a k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪φ y, TauCeti.outerNormal volume Ω (U k) y⟫) =
      fun y : Ω ↦ ψ y * ∑' k, a k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪e, TauCeti.outerNormal volume Ω (U k) y⟫ := by
    funext y
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [φ]
    rw [inner_smul_left]
    simp only [conj_trivial]
    ring
  rw [hLHS, hbase, hRHS]

end BoundaryPairing

end MeasureTheory
