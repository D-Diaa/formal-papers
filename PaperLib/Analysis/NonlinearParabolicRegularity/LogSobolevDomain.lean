module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannHeatBounds

import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Logarithmic Sobolev Inequality and Weighted Dissipation on Smooth Domains

This module establishes the analytical ingredients for Davies' exponential-perturbation
ultracontractivity method on any smooth connected bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. `logSobolev_smoothDomain`: the family of logarithmic Sobolev inequalities
   `∫_Ω v² log(v²) ≤ ε (∫_Ω ‖∇v‖² + 1) + (n/2) log(C_LS / ε)` for all `ε > 0` and positive `C¹`
   functions `v` on `closure Ω` with `∫_Ω v² = 1`, proved via `W^{1,1}(ℝⁿ) ↪ L^{n/(n-1)}(ℝⁿ)` and
   the Hestenes reflection extension `hestenesExtend`.
2. `neumannHeatSemigroup_ge_of_ae_ge` and `exists_bound_semigroup_and_deriv_on_Ioi`: positivity
   preservation and uniform time-derivative bounds for the Neumann heat semigroup on `[t₀, ∞)`.
3. `ibp_weighted_semigroup_bound`: the weighted integration-by-parts dissipation estimate for
   `w = e^{α ψ} u` and `v = w^{p/2}` (`p ≥ 2`) with `‖∇ψ‖ ≤ 1`.
-/

open MeasureTheory Set Filter TopologicalSpace Topology Real
open PaperLib.PDE
open scoped ENNReal NNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

public section

noncomputable section

section LogSobolev

variable {n : ℕ}

private lemma hasCompactSupport_sq_davies {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  hf.comp_left (zero_pow two_ne_zero)

private lemma reflect0_comp_inv_local (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0)
    (w : EuclideanSpace ℝ (Fin n)) : reflect0 hn c (reflect0 hn c⁻¹ w) = w := by
  ext j
  rw [reflect0_apply_coord, reflect0_apply_coord]
  split_ifs with hj
  · field_simp [hc]
  · rfl

private lemma volume_coord0_eq_zero_local (hn : 2 ≤ n) :
    volume {w : EuclideanSpace ℝ (Fin n) | coord0 hn w = 0} = 0 := by
  have hker : {w : EuclideanSpace ℝ (Fin n) | coord0 hn w = 0} =
      (LinearMap.ker (coord0 hn).toLinearMap : Set (EuclideanSpace ℝ (Fin n))) := rfl
  rw [hker]
  refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
  have h1 : coord0 hn (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) = 0 := by
    have hm : EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∈
        LinearMap.ker (coord0 hn).toLinearMap := by rw [htop]; trivial
    exact hm
  rw [coord0_apply, PiLp.single_apply, ite_eq_left rfl] at h1; exact one_ne_zero h1

private lemma integral_sq_hestenesHalfSpace_le_local (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_int : Integrable (fun w ↦ (hestenesHalfSpace hn h w) ^ 2)) :
    ∫ w, (hestenesHalfSpace hn h w) ^ 2 ≤
      23 * ∫ w in {w : EuclideanSpace ℝ (Fin n) | 0 < coord0 hn w}, (h w) ^ 2 := by
  let Spos : Set (EuclideanSpace ℝ (Fin n)) := {w | 0 < coord0 hn w}
  let Sneg : Set (EuclideanSpace ℝ (Fin n)) := {w | coord0 hn w < 0}
  have hpos_open : IsOpen Spos := isOpen_lt continuous_const (coord0 hn).continuous
  have hneg_open : IsOpen Sneg := isOpen_lt (coord0 hn).continuous continuous_const
  have hsplit : ∫ w, (hestenesHalfSpace hn h w) ^ 2 =
      (∫ w in Spos, (hestenesHalfSpace hn h w) ^ 2) +
        (∫ w in Sneg, (hestenesHalfSpace hn h w) ^ 2) := by
    have hdisj : Disjoint Spos Sneg :=
      Set.disjoint_left.mpr fun w hw1 hw2 ↦
        not_lt_of_gt (show 0 < coord0 hn w from hw1) (show coord0 hn w < 0 from hw2)
    have hcompl : (Spos ∪ Sneg)ᶜ = {w : EuclideanSpace ℝ (Fin n) | coord0 hn w = 0} := by
      ext w; simp only [Spos, Sneg, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h0 ↦ ⟨h0.le, h0.ge⟩⟩
    have hae : (Spos ∪ Sneg : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] univ := by
      rw [ae_eq_univ, hcompl]; exact volume_coord0_eq_zero_local hn
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union hdisj hneg_open.measurableSet hH_int.integrableOn hH_int.integrableOn]
  have hpos_eq : ∫ w in Spos, (hestenesHalfSpace hn h w) ^ 2 = ∫ w in Spos, (h w) ^ 2 :=
    setIntegral_congr_fun hpos_open.measurableSet fun w hw ↦ by
      rw [hestenesHalfSpace_of_nonneg hn h (le_of_lt (show 0 < coord0 hn w from hw))]
  have hh_sq_int : IntegrableOn (fun w ↦ (h w) ^ 2) Spos :=
    hH_int.integrableOn.congr_fun (fun w hw ↦ by
      dsimp only
      rw [hestenesHalfSpace_of_nonneg hn h (le_of_lt (show 0 < coord0 hn w from hw))])
      hpos_open.measurableSet
  have h1_int := integrableOn_comp_reflect0 hn zero_lt_one hh_sq_int
  have h2_int := integrableOn_comp_reflect0 hn (by norm_num : (0 : ℝ) < 2) hh_sq_int
  have hneg_le : ∫ w in Sneg, (hestenesHalfSpace hn h w) ^ 2 ≤
      22 * ∫ w in Spos, (h w) ^ 2 := by
    have hpt : ∀ w ∈ Sneg, (hestenesHalfSpace hn h w) ^ 2 ≤
        18 * (h (reflect0 hn 1 w)) ^ 2 + 8 * (h (reflect0 hn 2 w)) ^ 2 := fun w hw ↦ by
      rw [hestenesHalfSpace_of_neg hn h (show coord0 hn w < 0 from hw)]
      nlinarith [sq_nonneg (3 * h (reflect0 hn 1 w) + 2 * h (reflect0 hn 2 w))]
    have hrhs_int : IntegrableOn
        (fun w ↦ 18 * (h (reflect0 hn 1 w)) ^ 2 + 8 * (h (reflect0 hn 2 w)) ^ 2) Sneg :=
      ((h1_int.const_mul 18).add (h2_int.const_mul 8)).congr
        (ae_of_all _ fun _ ↦ Pi.add_apply _ _ _)
    calc ∫ w in Sneg, (hestenesHalfSpace hn h w) ^ 2
        ≤ ∫ w in Sneg, (18 * (h (reflect0 hn 1 w)) ^ 2 + 8 * (h (reflect0 hn 2 w)) ^ 2) :=
          setIntegral_mono_on hH_int.integrableOn hrhs_int hneg_open.measurableSet hpt
      _ = 18 * (∫ w in Sneg, (h (reflect0 hn 1 w)) ^ 2) +
            8 * (∫ w in Sneg, (h (reflect0 hn 2 w)) ^ 2) := by
          rw [integral_add (h1_int.const_mul 18) (h2_int.const_mul 8),
            integral_const_mul, integral_const_mul]
      _ = 18 * ((1 : ℝ)⁻¹ * ∫ z in Spos, (h z) ^ 2) +
            8 * ((2 : ℝ)⁻¹ * ∫ z in Spos, (h z) ^ 2) := by
          rw [integral_reflect0_neg_halfSpace hn zero_lt_one (fun z ↦ (h z) ^ 2),
            integral_reflect0_neg_halfSpace hn (by norm_num : (0 : ℝ) < 2) (fun z ↦ (h z) ^ 2)]
      _ = 22 * ∫ z in Spos, (h z) ^ 2 := by ring
  linarith

private lemma exists_hestenesExtend_L2_bound (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A : SmoothBoundaryAtlas hn Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        ∫ x, (hestenesExtend hn A f x) ^ 2 ≤
          C₀ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (f x) ^ 2 := by
  obtain ⟨Mζ₀, hMζ₀⟩ :=
    A.ζ₀_compactSupport.exists_bound_of_continuous A.ζ₀_contDiff.continuous
  have hchart_bds : ∀ i : Fin A.numCharts, ∃ Mζ Mχ : ℝ,
      0 ≤ Mζ ∧ 0 ≤ Mχ ∧ (∀ x, |A.ζ i x| ≤ Mζ) ∧ (∀ x, |A.χ i x| ≤ Mχ) := fun i ↦ by
    obtain ⟨Mζ, hMζ⟩ :=
      (A.ζ_compactSupport i).exists_bound_of_continuous (A.ζ_contDiff i).continuous
    obtain ⟨Mχ, hMχ⟩ :=
      (A.χ_compactSupport i).exists_bound_of_continuous (A.χ_contDiff i).continuous
    exact ⟨max 0 Mζ, max 0 Mχ, le_max_left _ _, le_max_left _ _,
      fun x ↦ le_trans (by simpa [Real.norm_eq_abs] using hMζ x) (le_max_right _ _),
      fun x ↦ le_trans (by simpa [Real.norm_eq_abs] using hMχ x) (le_max_right _ _)⟩
  choose Mζ Mχ hMζ_nn hMχ_nn hMζ hMχ using hchart_bds
  let K0 : ℝ := max 0 Mζ₀
  let C₀ : ℝ := ((A.numCharts : ℝ) + 1) *
    (K0 ^ 2 + ∑ i : Fin A.numCharts, 23 * (Mχ i) ^ 2 * (Mζ i) ^ 2) + 1
  have hC₀_pos : 0 < C₀ := by
    have hsum : 0 ≤ ∑ i : Fin A.numCharts, 23 * (Mχ i) ^ 2 * (Mζ i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    dsimp only [C₀]; nlinarith [Nat.cast_nonneg (α := ℝ) A.numCharts, sq_nonneg K0]
  refine ⟨C₀, hC₀_pos, fun {f} hf_cont hf_diff hf_grad ↦ ?_⟩
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ A.ζ₀ x * f x
  let gi : Fin A.numCharts → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    A.χ i x * hestenesHalfSpace hn
      (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
        f (flattenFwd hn (A.coord i) (A.graph i) w))
      (flattenInv hn (A.coord i) (A.graph i) x)
  have h_ext_cd := contDiff_hestenesExtend hn A hf_cont hf_diff hf_grad
  have h_ext_cs := hasCompactSupport_hestenesExtend hn A f
  have hf_int_sq : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set _) :=
    ((hf_cont.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  -- Interior term `g₀`.
  have hg₀_cont : Continuous g₀ := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have h1 : ContinuousAt (fun y ↦ A.ζ₀ y * f y) x :=
        A.ζ₀_contDiff.continuous.continuousAt.mul
          (hf_cont.continuousAt (mem_nhds_iff.mpr ⟨Ω, subset_closure, Ω.isOpen, hxΩ⟩))
      exact h1
    · have hxC : x ∈ (tsupport A.ζ₀)ᶜ := fun hm ↦ hxΩ (A.ζ₀_tsupport hm)
      have hev : g₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport A.ζ₀).isOpen_compl.mem_nhds hxC] with y hy
        simp [g₀, image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr hev.symm
  have hg₀_int : Integrable (fun x ↦ (g₀ x) ^ 2) :=
    (hg₀_cont.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq_davies A.ζ₀_compactSupport.mul_right)
  have hg₀_bd : ∫ x, (g₀ x) ^ 2 ≤ K0 ^ 2 * ∫ x in (Ω : Set _), (f x) ^ 2 := by
    have hzero : ∀ x ∉ (Ω : Set _), (g₀ x) ^ 2 = 0 := fun x hx ↦ by
      simp [g₀, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (A.ζ₀_tsupport hm)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
    refine setIntegral_mono_on hg₀_int.integrableOn (hf_int_sq.const_mul (K0 ^ 2))
      Ω.isOpen.measurableSet fun x _ ↦ ?_
    dsimp only [g₀]
    rw [mul_pow]
    have h1 : |A.ζ₀ x| ≤ K0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hMζ₀ x) (le_max_right _ _)
    have h2 : (A.ζ₀ x) ^ 2 ≤ K0 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  -- Chart terms `gi i`.
  have hgi_all : ∀ i : Fin A.numCharts,
      Integrable (fun x ↦ (gi i x) ^ 2) ∧
      ∫ x, (gi i x) ^ 2 ≤ 23 * (Mχ i) ^ 2 * (Mζ i) ^ 2 * ∫ x in (Ω : Set _), (f x) ^ 2 := by
    intro i
    let Φ := flattenFwd hn (A.coord i) (A.graph i)
    let Ψ := flattenInv hn (A.coord i) (A.graph i)
    let h := fun w ↦ A.ζ i (Φ w) * f (Φ w)
    have hΦ_cd := contDiff_flattenFwd hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
    have hΨ_cd := contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
    have hΨΦ : ∀ w, Ψ (Φ w) = w := flattenInv_flattenFwd hn (A.coord i) (A.graph i)
    have hΦΨ : ∀ x, Φ (Ψ x) = x := flattenFwd_flattenInv hn (A.coord i) (A.graph i)
    let homeoΦ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      { toFun := Φ, invFun := Ψ, left_inv := hΨΦ, right_inv := hΦΨ,
        continuous_toFun := hΦ_cd.continuous, continuous_invFun := hΨ_cd.continuous }
    have hU_open : IsOpen ((A.coord i).symm '' normalCylinder (A.a i) (A.b i)) :=
      (A.coord i).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder (A.a i) (A.b i))
    have hW_open : IsOpen (Φ ⁻¹' ((A.coord i).symm '' normalCylinder (A.a i) (A.b i))) :=
      hU_open.preimage hΦ_cd.continuous
    have hC_open : IsOpen (Φ ⁻¹' (tsupport (A.ζ i))ᶜ) :=
      (isClosed_tsupport (A.ζ i)).isOpen_compl.preimage hΦ_cd.continuous
    have hΦ_maps : MapsTo Φ (Φ ⁻¹' ((A.coord i).symm '' normalCylinder (A.a i) (A.b i)) ∩
        {w | 0 ≤ coord0 hn w}) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      intro w ⟨hwU, hwnn⟩
      exact (chart_mem_closure_iff_coord0_nonneg hn A i hwU).mpr (by rwa [flattenInv_flattenFwd])
    have hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w} := by
      intro w hw
      by_cases hwU : Φ w ∈ (A.coord i).symm '' normalCylinder (A.a i) (A.b i)
      · have h1 : ContinuousWithinAt (fun y ↦ A.ζ i (Φ y) * f (Φ y))
            (Φ ⁻¹' ((A.coord i).symm '' normalCylinder (A.a i) (A.b i)) ∩
              {y | 0 ≤ coord0 hn y}) w :=
          ((A.ζ_contDiff i).continuous.comp hΦ_cd.continuous).continuousWithinAt.mul
            (hf_cont.comp hΦ_cd.continuous.continuousOn hΦ_maps w ⟨hwU, hw⟩)
        exact h1.mono_of_mem_nhdsWithin
          (inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hwU)) self_mem_nhdsWithin)
      · have hwC : w ∈ Φ ⁻¹' (tsupport (A.ζ i))ᶜ := fun hmem ↦ hwU (A.ζ_tsupport i hmem)
        have hev : h =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hC_open.mem_nhds hwC] with y hy
          simp [h, image_eq_zero_of_notMem_tsupport hy]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
    have hH_cont : Continuous (hestenesHalfSpace hn h) := continuous_hestenesHalfSpace hn hh_cont
    have hK_comp : IsCompact (Φ ⁻¹' tsupport (A.ζ i)) :=
      homeoΦ.isCompact_preimage.mpr (A.ζ_compactSupport i)
    let K_all : Set (EuclideanSpace ℝ (Fin n)) :=
      (Φ ⁻¹' tsupport (A.ζ i)) ∪ (reflect0 hn 1 ⁻¹' (Φ ⁻¹' tsupport (A.ζ i))) ∪
        (reflect0 hn 2 ⁻¹' (Φ ⁻¹' tsupport (A.ζ i)))
    have hK_all_comp : IsCompact K_all := by
      have hcomp_ref : ∀ c : ℝ, 0 < c → IsCompact (reflect0 hn c ⁻¹' (Φ ⁻¹' tsupport (A.ζ i))) :=
        fun c hc ↦ by
          let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
            { toFun := reflect0 hn c, invFun := reflect0 hn c⁻¹,
              left_inv := fun w ↦ by
                simpa [inv_inv] using reflect0_comp_inv_local hn (inv_ne_zero hc.ne') w,
              right_inv := reflect0_comp_inv_local hn hc.ne',
              continuous_toFun := (reflect0 hn c).continuous,
              continuous_invFun := (reflect0 hn c⁻¹).continuous }
          exact e.isCompact_preimage.mpr hK_comp
      exact (hK_comp.union (hcomp_ref 1 zero_lt_one)).union (hcomp_ref 2 (by norm_num))
    have hH_cs : HasCompactSupport (hestenesHalfSpace hn h) := by
      refine HasCompactSupport.of_support_subset_isCompact hK_all_comp fun w hw ↦ ?_
      by_contra hnot
      simp only [K_all, mem_union, mem_preimage, not_or] at hnot
      have h0 : ∀ z, z ∉ Φ ⁻¹' tsupport (A.ζ i) → h z = 0 := fun z hz ↦ by
        simp [h, image_eq_zero_of_notMem_tsupport hz]
      apply hw
      by_cases hnn : 0 ≤ coord0 hn w
      · rw [hestenesHalfSpace_of_nonneg hn h hnn]; exact h0 w hnot.1.1
      · rw [hestenesHalfSpace_of_neg hn h (not_le.mp hnn), h0 _ hnot.1.2, h0 _ hnot.2]; ring
    have hH_sq_int : Integrable (fun w ↦ (hestenesHalfSpace hn h w) ^ 2) :=
      (hH_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_davies hH_cs)
    have hHΨ_sq_int : Integrable (fun x ↦ (hestenesHalfSpace hn h (Ψ x)) ^ 2) :=
      ((hH_cont.comp hΨ_cd.continuous).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq_davies (hH_cs.comp_homeomorph homeoΦ.symm))
    have hgi_int : Integrable (fun x ↦ (gi i x) ^ 2) :=
      ((((A.χ_contDiff i).continuous.mul
        (hH_cont.comp hΨ_cd.continuous)).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq_davies (A.χ_compactSupport i).mul_right))
    have hΦ_det : ∀ w, |(fderiv ℝ Φ w).det| = 1 :=
      abs_det_flattenFwd_eq_one hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
    have hΦ_inj : InjOn Φ univ := fun w1 _ w2 _ h12 ↦ by
      have := congrArg Ψ h12; rwa [hΨΦ, hΨΦ] at this
    have hΦ_img : Φ '' univ = univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Ψ x, trivial, hΦΨ x⟩⟩
    have hchg : ∫ x, (hestenesHalfSpace hn h (Ψ x)) ^ 2 =
        ∫ w, (hestenesHalfSpace hn h w) ^ 2 := by
      have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
        (fun w _ ↦ (hΦ_cd.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt) hΦ_inj
        (fun x ↦ (hestenesHalfSpace hn h (Ψ x)) ^ 2)
      rw [hΦ_img, setIntegral_univ, setIntegral_univ] at h1; rw [h1]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      change |(fderiv ℝ Φ w).det| • (hestenesHalfSpace hn h (Ψ (Φ w))) ^ 2 = _
      rw [hΦ_det w, one_smul, hΨΦ]
    let S : Set (EuclideanSpace ℝ (Fin n)) := {w | 0 < coord0 hn w}
    have hS_open : IsOpen S := isOpen_lt continuous_const (coord0 hn).continuous
    have hΦS_eq : Φ '' S = Ψ ⁻¹' S := by
      ext x; exact ⟨fun ⟨w, hw, hwx⟩ ↦ by subst hwx; change Ψ (Φ w) ∈ S; rwa [hΨΦ],
        fun hx ↦ ⟨Ψ x, hx, hΦΨ x⟩⟩
    have hΦS_open : IsOpen (Φ '' S) := by rw [hΦS_eq]; exact hS_open.preimage hΨ_cd.continuous
    have hζf_int : IntegrableOn (fun x ↦ (A.ζ i x * f x) ^ 2) (Ω : Set _) :=
      ((((A.ζ_contDiff i).continuous.continuousOn.mul hf_cont).pow 2).integrableOn_compact
        hΩ.isCompact_closure).mono_set subset_closure
    have hpos_chg : ∫ w in S, (h w) ^ 2 ≤ ∫ x in (Ω : Set _), (A.ζ i x * f x) ^ 2 := by
      have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hS_open.measurableSet
        (fun w _ ↦ (hΦ_cd.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
        (hΦ_inj.mono (subset_univ _)) (fun x ↦ (A.ζ i x * f x) ^ 2)
      have hsimp : (∫ w in S, |(fderiv ℝ Φ w).det| • (A.ζ i (Φ w) * f (Φ w)) ^ 2) =
          ∫ w in S, (h w) ^ 2 :=
        setIntegral_congr_fun hS_open.measurableSet fun w _ ↦ by rw [hΦ_det w, one_smul]
      rw [hsimp] at h1; rw [← h1]
      have hzero_d : ∀ x ∈ (Φ '' S) \ (Ω : Set _), (A.ζ i x * f x) ^ 2 = 0 := by
        rintro x ⟨⟨w, hw, rfl⟩, hxΩ⟩
        by_contra hne
        have hxζ : Φ w ∈ tsupport (A.ζ i) := by
          by_contra hnζ; exact hne (by rw [image_eq_zero_of_notMem_tsupport hnζ]; ring)
        exact hxΩ ((chart_mem_domain_iff_coord0_pos hn A i (A.ζ_tsupport i hxζ)).mpr
          (by rwa [flattenInv_flattenFwd]))
      have hmd := hΦS_open.measurableSet.diff Ω.isOpen.measurableSet
      have hInt_d : IntegrableOn (fun x ↦ (A.ζ i x * f x) ^ 2) ((Φ '' S) \ (Ω : Set _)) :=
        (integrableOn_zero (μ := volume) (s := (Φ '' S) \ (Ω : Set _))).congr_fun
          (fun x hx ↦ (hzero_d x hx).symm) hmd
      have heq_i : ∫ x in Φ '' S, (A.ζ i x * f x) ^ 2 =
          ∫ x in (Φ '' S) ∩ (Ω : Set _), (A.ζ i x * f x) ^ 2 := by
        conv_lhs => rw [← Set.inter_union_sdiff (Φ '' S) (Ω : Set _)]
        rw [setIntegral_union disjoint_sdiff_inter.symm hmd
          (hζf_int.mono_set inter_subset_right) hInt_d,
          setIntegral_eq_zero_of_forall_eq_zero hzero_d, add_zero]
      exact le_of_eq_of_le heq_i (setIntegral_mono_set hζf_int
        (ae_of_all _ fun _ ↦ sq_nonneg _) inter_subset_right.eventuallySubset)
    refine ⟨hgi_int, ?_⟩
    calc ∫ x, (gi i x) ^ 2
        ≤ ∫ x, (Mχ i) ^ 2 * (hestenesHalfSpace hn h (Ψ x)) ^ 2 := by
          refine integral_mono hgi_int (hHΨ_sq_int.const_mul _) fun x ↦ ?_
          dsimp only [gi]; rw [mul_pow]
          have h1 : (A.χ i x) ^ 2 ≤ (Mχ i) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMχ i x) 2
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (Mχ i) ^ 2 * ∫ w, (hestenesHalfSpace hn h w) ^ 2 := by
          rw [integral_const_mul, hchg]
      _ ≤ (Mχ i) ^ 2 * (23 * ∫ w in S, (h w) ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_sq_hestenesHalfSpace_le_local hn hH_sq_int)
            (sq_nonneg _)
      _ ≤ (Mχ i) ^ 2 * (23 * ∫ x in (Ω : Set _), (A.ζ i x * f x) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos_chg (by norm_num))
            (sq_nonneg _)
      _ ≤ (Mχ i) ^ 2 * (23 * ∫ x in (Ω : Set _), (Mζ i) ^ 2 * (f x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            (sq_nonneg _)
          refine setIntegral_mono_on hζf_int (hf_int_sq.const_mul _)
            Ω.isOpen.measurableSet fun x _ ↦ ?_
          rw [mul_pow]
          have h1 : (A.ζ i x) ^ 2 ≤ (Mζ i) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMζ i x) 2
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 23 * (Mχ i) ^ 2 * (Mζ i) ^ 2 * ∫ x in (Ω : Set _), (f x) ^ 2 := by
          rw [integral_const_mul]; ring
  -- Combine `g₀` and `∑ i, gi i` via Cauchy–Schwarz on `N + 1` terms.
  have hsum_int : Integrable (fun x ↦ ∑ i : Fin A.numCharts, (gi i x) ^ 2) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hgi_all i).1
  have hsq_pt : ∀ x, (hestenesExtend hn A f x) ^ 2 ≤
      ((A.numCharts : ℝ) + 1) * ((g₀ x) ^ 2 + ∑ i : Fin A.numCharts, (gi i x) ^ 2) := fun x ↦ by
    have hdef : hestenesExtend hn A f x = g₀ x + ∑ i : Fin A.numCharts, gi i x :=
      hestenesExtend_def hn A f x
    rw [hdef]
    let S : ℝ := ∑ i : Fin A.numCharts, gi i x
    have hsq_sum : S ^ 2 ≤ (A.numCharts : ℝ) * ∑ i : Fin A.numCharts, (gi i x) ^ 2 := by
      simpa [S, one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin A.numCharts))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ gi i x)
    have hprod : 2 * g₀ x * S ≤
        (A.numCharts : ℝ) * (g₀ x) ^ 2 + ∑ i : Fin A.numCharts, (gi i x) ^ 2 := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        show 2 * g₀ x * gi i x ≤ (g₀ x) ^ 2 + (gi i x) ^ 2 by
          nlinarith [sq_nonneg (g₀ x - gi i x)]
      rwa [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
    have hexp : (g₀ x + S) ^ 2 = (g₀ x) ^ 2 + 2 * g₀ x * S + S ^ 2 := by ring
    change (g₀ x + S) ^ 2 ≤ _
    rw [hexp]; linarith
  calc ∫ x, (hestenesExtend hn A f x) ^ 2
      ≤ ∫ x, ((A.numCharts : ℝ) + 1) * ((g₀ x) ^ 2 + ∑ i : Fin A.numCharts, (gi i x) ^ 2) :=
        integral_mono ((h_ext_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq_davies h_ext_cs)) ((hg₀_int.add hsum_int).const_mul _) hsq_pt
    _ = ((A.numCharts : ℝ) + 1) * ((∫ x, (g₀ x) ^ 2) +
          ∑ i : Fin A.numCharts, ∫ x, (gi i x) ^ 2) := by
        rw [integral_const_mul, integral_add hg₀_int hsum_int,
          integral_finsetSum Finset.univ fun i _ ↦ (hgi_all i).1]
    _ ≤ ((A.numCharts : ℝ) + 1) * (K0 ^ 2 * (∫ x in (Ω : Set _), (f x) ^ 2) +
          ∑ i : Fin A.numCharts,
            23 * (Mχ i) ^ 2 * (Mζ i) ^ 2 * ∫ x in (Ω : Set _), (f x) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hg₀_bd (Finset.sum_le_sum fun i _ ↦ (hgi_all i).2))
          (by positivity)
    _ = ((A.numCharts : ℝ) + 1) *
          (K0 ^ 2 + ∑ i : Fin A.numCharts, 23 * (Mχ i) ^ 2 * (Mζ i) ^ 2) *
          ∫ x in (Ω : Set _), (f x) ^ 2 := by
        rw [← Finset.sum_mul, ← add_mul, mul_assoc]
    _ ≤ C₀ * ∫ x in (Ω : Set _), (f x) ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith)
          (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Logarithmic Sobolev inequality on a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`).**
For every `ε > 0` and every strictly positive `C¹(closure Ω)` function `v` normalized to
`∫_Ω v² = 1`, `∫_Ω v² log(v²) ≤ ε (∫_Ω ‖∇v‖² + 1) + (n/2) log(C_LS / ε)`. -/
theorem logSobolev_smoothDomain (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C_LS : ℝ, 0 < C_LS ∧ ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      DifferentiableOn ℝ v (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ContinuousOn (gradient v) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < v x) →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v x) ^ 2 = 1 →
      ∀ {ε : ℝ}, 0 < ε →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v x) ^ 2 * Real.log ((v x) ^ 2) ≤
          ε * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient v x‖ ^ 2) + 1) +
            (n : ℝ) / 2 * Real.log (C_LS / ε) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hp_pos : 0 < p := div_pos hn_pos hnm1_pos
  have hp_gt1 : 1 < p := by dsimp only [p]; rw [one_lt_div hnm1_pos]; linarith
  have hp_conj : Real.HolderConjugate (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) p := by
    rw [finrank_euclideanSpace_fin]
    refine ⟨?_, hn_pos, hp_pos⟩
    dsimp only [p]; field_simp [hn_pos.ne', hnm1_pos.ne']; ring
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ
  obtain ⟨C₀, hC₀_pos, hExtL2⟩ := exists_hestenesExtend_L2_bound hn hΩ A
  obtain ⟨_, C₂, _, hC₂_pos, hExt⟩ := exists_hestenesExtend_bounds hn hΩ A
  let C_sob : ℝ≥0 := lintegralPowLePowLIntegralFDerivConst
    (volume : Measure (EuclideanSpace ℝ (Fin n))) p
  let K : ℝ := max 1 ((C_sob : ℝ) ^ (1 / p))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K₂ : ℝ := 2 * K * Real.sqrt (C₀ * C₂)
  have hK₂_pos : 0 < K₂ := by positivity
  let C_LS : ℝ := (n : ℝ) * K₂ ^ 2 / 2
  refine ⟨C_LS, by positivity, fun {v} hv_cont hv_diff hv_grad hv_pos hv_norm {ε} hε ↦ ?_⟩
  let g := hestenesExtend hn A v
  have hg_cd : ContDiff ℝ 1 g := contDiff_hestenesExtend hn A hv_cont hv_diff hv_grad
  have hg_cs : HasCompactSupport g := hasCompactSupport_hestenesExtend hn A v
  have hg_L2 : ∫ x, (g x) ^ 2 ≤ C₀ := by
    simpa only [hv_norm, mul_one] using hExtL2 hv_cont hv_diff hv_grad
  let E : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient v x‖ ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hg_H1 : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ≤ C₂ * (E + 1) := by
    simpa only [hv_norm] using (hExt hv_cont hv_diff hv_grad).2
  -- Sobolev `W^{1,1} ↪ L^p` applied to `u = g²`.
  let I₂ : ℝ := ∫ x, (g x) ^ 2
  let Id : ℝ := ∫ x, ‖fderiv ℝ g x‖ ^ 2
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hId_nn : 0 ≤ Id := integral_nonneg fun _ ↦ sq_nonneg _
  have hg2_int : Integrable (fun x ↦ (g x) ^ 2) :=
    (hg_cd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_davies hg_cs)
  have hgd_int : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) :=
    ((hg_cd.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq_davies (hg_cs.fderiv ℝ).norm)
  have hL2_eq : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal I₂ := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; funext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have hLd_eq : (∫⁻ x, ‖fderiv ℝ g x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal Id := by
    rw [ofReal_integral_eq_lintegral_ofReal hgd_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; funext x
    have hne : ‖fderiv ℝ g x‖ₑ = ENNReal.ofReal ‖fderiv ℝ g x‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [hne, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hsob : (∫⁻ x, ‖g x‖ₑ ^ (2 * p)) ^ (1 / p) ≤
      ENNReal.ofReal (2 * K * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (g x) ^ 2
    have hdu : ∀ x, ‖fderiv ℝ u x‖ₑ = 2 * (‖g x‖ₑ * ‖fderiv ℝ g x‖ₑ) := fun x ↦ by
      have hfd := ((hg_cd.differentiable one_ne_zero x).hasFDerivAt.mul
        (hg_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
      have hu_eq : u = g * g := funext fun y ↦ sq (g y)
      rw [hu_eq, hfd, ← add_smul, ← two_mul, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_mul (by norm_num),
        ← Real.eNorm_eq_ofReal_abs, mul_assoc]
      simp
    have hsob0 := lintegral_pow_le_pow_lintegral_fderiv (μ := volume) (hg_cd.pow 2)
      (hasCompactSupport_sq_davies hg_cs) hp_conj
    have hlhs : (∫⁻ x, ‖u x‖ₑ ^ p) = ∫⁻ x, ‖g x‖ₑ ^ (2 * p) := by
      congr 1; funext x
      change ‖(g x) ^ 2‖ₑ ^ p = _
      rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
    have hcs : ∫⁻ x, ‖g x‖ₑ * ‖fderiv ℝ g x‖ₑ ≤
        (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ x, ‖fderiv ℝ g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22
        hg_cd.continuous.eNorm.aemeasurable
        (hg_cd.continuous_fderiv one_ne_zero).eNorm.aemeasurable
    have hdu_int : ∫⁻ x, ‖fderiv ℝ u x‖ₑ ≤
        ENNReal.ofReal (2 * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
      calc ∫⁻ x, ‖fderiv ℝ u x‖ₑ
          = 2 * ∫⁻ x, ‖g x‖ₑ * ‖fderiv ℝ g x‖ₑ := by
            simp_rw [hdu]
            exact lintegral_const_mul _
              (hg_cd.continuous.eNorm.measurable.mul
                (hg_cd.continuous_fderiv one_ne_zero).eNorm.measurable)
        _ ≤ 2 * ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
              (∫⁻ x, ‖fderiv ℝ g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by gcongr
        _ = ENNReal.ofReal (2 * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
            rw [hL2_eq, hLd_eq,
              ENNReal.ofReal_rpow_of_nonneg hI₂_nn (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hId_nn (by positivity),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hI₂_nn _),
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
    have hpow := ENNReal.rpow_le_rpow (hlhs ▸ hsob0) (show 0 ≤ 1 / p by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    have hC_enn : (C_sob : ℝ≥0∞) ^ (1 / p) ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg C_sob.coe_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    calc (∫⁻ x, ‖g x‖ₑ ^ (2 * p)) ^ (1 / p)
        ≤ (C_sob : ℝ≥0∞) ^ (1 / p) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ := hpow
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (2 * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) :=
          mul_le_mul' hC_enn hdu_int
      _ = ENNReal.ofReal (2 * K * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul hK_pos.le]; congr 1; ring
  -- Restrict to `Ω`: `M := ∫_Ω v^{2p} > 0` satisfies `M^{1/p} ≤ K₂ (E + 1)^{1/2}`.
  let M : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v x) ^ (2 * p)
  have hv2p_cont : ContinuousOn (fun x ↦ (v x) ^ (2 * p)) (closure (Ω : Set _)) :=
    hv_cont.rpow_const fun x hx ↦ Or.inl (hv_pos x hx).ne'
  have hv2p_int : IntegrableOn (fun x ↦ (v x) ^ (2 * p)) (Ω : Set _) :=
    (hv2p_cont.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, setIntegral_empty] at hv_norm
    norm_num at hv_norm
  have hM_pos : 0 < M := by
    obtain ⟨m, hm_mem, hm_le⟩ := hΩ.isCompact_closure.exists_isMinOn
      (hΩ_ne.mono subset_closure) hv_cont
    have hm_pos : 0 < v m := hv_pos m hm_mem
    have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ.isBounded.measure_lt_top.ne
    have hle : volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (v m) ^ (2 * p) ≤ M := by
      have hconst : ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v m) ^ (2 * p) =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (v m) ^ (2 * p) := by
        simp [Measure.real]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const hΩ.isBounded.measure_lt_top.ne) hv2p_int
        Ω.isOpen.measurableSet fun x hx ↦
          Real.rpow_le_rpow hm_pos.le (hm_le (subset_closure hx)) (by positivity)
    exact lt_of_lt_of_le (mul_pos hvol_pos (Real.rpow_pos_of_pos hm_pos _)) hle
  have hM_bound : M ^ (1 / p) ≤ K₂ * (E + 1) ^ (1 / (2 : ℝ)) := by
    have hM_enn : ENNReal.ofReal M ≤ ∫⁻ x, ‖g x‖ₑ ^ (2 * p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hv2p_int
        (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
          Real.rpow_nonneg (hv_pos x (subset_closure hx)).le _)]
      have hle_set : ∫⁻ x in (Ω : Set _), ENNReal.ofReal ((v x) ^ (2 * p)) ≤
          ∫⁻ x in (Ω : Set _), ‖g x‖ₑ ^ (2 * p) := by
        refine lintegral_mono_ae ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ ?_)
        have hgv : g x = v x := hestenesExtend_eq_on_closure hn A v (subset_closure hx)
        rw [hgv, Real.eNorm_eq_ofReal_abs, abs_of_pos (hv_pos x (subset_closure hx)),
          ENNReal.ofReal_rpow_of_nonneg (hv_pos x (subset_closure hx)).le (by positivity)]
      exact hle_set.trans (setLIntegral_le_lintegral _ _)
    have hstep := (ENNReal.rpow_le_rpow hM_enn (show 0 ≤ 1 / p by positivity)).trans hsob
    rw [ENNReal.ofReal_rpow_of_nonneg hM_pos.le (by positivity)] at hstep
    have hreal : M ^ (1 / p) ≤ 2 * K * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
    have hprod_le : I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ)) ≤
        Real.sqrt (C₀ * C₂) * (E + 1) ^ (1 / (2 : ℝ)) := by
      calc I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))
          ≤ C₀ ^ (1 / (2 : ℝ)) * (C₂ * (E + 1)) ^ (1 / (2 : ℝ)) :=
            mul_le_mul (Real.rpow_le_rpow hI₂_nn hg_L2 (by positivity))
              (Real.rpow_le_rpow hId_nn hg_H1 (by positivity)) (by positivity) (by positivity)
        _ = (C₀ ^ (1 / (2 : ℝ)) * C₂ ^ (1 / (2 : ℝ))) * (E + 1) ^ (1 / (2 : ℝ)) := by
            rw [Real.mul_rpow hC₂_pos.le (by linarith)]; ring
        _ = Real.sqrt (C₀ * C₂) * (E + 1) ^ (1 / (2 : ℝ)) := by
            rw [← Real.mul_rpow hC₀_pos.le hC₂_pos.le, Real.sqrt_eq_rpow]
    calc M ^ (1 / p)
        ≤ 2 * K * (I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by linarith
      _ ≤ 2 * K * (Real.sqrt (C₀ * C₂) * (E + 1) ^ (1 / (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = K₂ * (E + 1) ^ (1 / (2 : ℝ)) := by dsimp only [K₂]; ring
  -- Elementary entropy inequality via `Real.log_le_sub_one_of_pos`.
  let r : ℝ := 2 * p - 2
  have hr_eq : r = 2 / ((n : ℝ) - 1) := by
    dsimp only [r, p]; field_simp [hnm1_pos.ne']; ring
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hv2_int : IntegrableOn (fun x ↦ (v x) ^ 2) (Ω : Set _) :=
    ((hv_cont.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hvlog_cont : ContinuousOn (fun x ↦ (v x) ^ 2 * Real.log ((v x) ^ 2))
      (closure (Ω : Set _)) :=
    (hv_cont.pow 2).mul ((hv_cont.pow 2).log fun x hx ↦ (sq_pos_of_pos (hv_pos x hx)).ne')
  have hvlog_int : IntegrableOn (fun x ↦ (v x) ^ 2 * Real.log ((v x) ^ 2)) (Ω : Set _) :=
    (hvlog_cont.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hent_M : (r / 2) * ∫ x in (Ω : Set _), (v x) ^ 2 * Real.log ((v x) ^ 2) ≤
      Real.log M := by
    have hpt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (r / 2) * ((v x) ^ 2 * Real.log ((v x) ^ 2)) - Real.log M * (v x) ^ 2 ≤
          (1 / M) * (v x) ^ (2 * p) - (v x) ^ 2 := fun x hx ↦ by
      have hvx : 0 < v x := hv_pos x (subset_closure hx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hvx r) hM_pos)
      rw [Real.log_div (Real.rpow_pos_of_pos hvx r).ne' hM_pos.ne',
        Real.log_rpow hvx] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg (v x))
      have hlog2 : Real.log ((v x) ^ 2) = 2 * Real.log (v x) := by rw [Real.log_pow]; norm_num
      have hpow_add : (v x) ^ 2 * (v x) ^ r = (v x) ^ (2 * p) := by
        rw [← Real.rpow_two (v x), ← Real.rpow_add hvx]
        congr 1; dsimp only [r]; ring
      have hlhs_eq : (v x) ^ 2 * (r * Real.log (v x) - Real.log M) =
          (r / 2) * ((v x) ^ 2 * Real.log ((v x) ^ 2)) - Real.log M * (v x) ^ 2 := by
        rw [hlog2]; ring
      have hrhs_eq : (v x) ^ 2 * ((v x) ^ r / M - 1) =
          (1 / M) * (v x) ^ (2 * p) - (v x) ^ 2 := by
        rw [← hpow_add]; ring
      linarith
    have hint := setIntegral_mono_on
      ((hvlog_int.const_mul (r / 2)).sub (hv2_int.const_mul (Real.log M)))
      ((hv2p_int.const_mul (1 / M)).sub hv2_int) Ω.isOpen.measurableSet hpt
    dsimp only [Pi.sub_apply] at hint
    rw [integral_sub (hvlog_int.const_mul _) (hv2_int.const_mul _),
      integral_sub (hv2p_int.const_mul _) hv2_int,
      integral_const_mul, integral_const_mul, integral_const_mul, hv_norm] at hint
    have hM_div : 1 / M * M = 1 := one_div_mul_cancel hM_pos.ne'
    change (r / 2) * (∫ x in (Ω : Set _), (v x) ^ 2 * Real.log ((v x) ^ 2)) -
        Real.log M * 1 ≤ 1 / M * M - 1 at hint
    rw [hM_div] at hint; linarith
  have hent_n : ∫ x in (Ω : Set _), (v x) ^ 2 * Real.log ((v x) ^ 2) ≤
      (n : ℝ) / 2 * Real.log (K₂ ^ 2 * (E + 1)) := by
    have hdiv : ∫ x in (Ω : Set _), (v x) ^ 2 * Real.log ((v x) ^ 2) ≤
        ((n : ℝ) - 1) * Real.log M := by
      have hmul := mul_le_mul_of_nonneg_left hent_M hnm1_pos.le
      have hc : ((n : ℝ) - 1) * (r / 2) = 1 := by
        rw [hr_eq]; field_simp [hnm1_pos.ne']
      rw [← mul_assoc, hc, one_mul] at hmul; exact hmul
    have hlogM : ((n : ℝ) - 1) * Real.log M = (n : ℝ) * Real.log (M ^ (1 / p)) := by
      rw [Real.log_rpow hM_pos]
      dsimp only [p]; field_simp [hn_pos.ne', hnm1_pos.ne']
    have hlog_bd : Real.log (M ^ (1 / p)) ≤ Real.log (K₂ * (E + 1) ^ (1 / (2 : ℝ))) :=
      Real.log_le_log (Real.rpow_pos_of_pos hM_pos _) hM_bound
    have hlog_sq : (n : ℝ) * Real.log (K₂ * (E + 1) ^ (1 / (2 : ℝ))) =
        (n : ℝ) / 2 * Real.log (K₂ ^ 2 * (E + 1)) := by
      rw [Real.log_mul hK₂_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_rpow (by linarith), Real.log_mul (sq_pos_of_pos hK₂_pos).ne' (by linarith),
        Real.log_pow]
      push_cast; ring
    calc ∫ x in (Ω : Set _), (v x) ^ 2 * Real.log ((v x) ^ 2)
        ≤ ((n : ℝ) - 1) * Real.log M := hdiv
      _ = (n : ℝ) * Real.log (M ^ (1 / p)) := hlogM
      _ ≤ (n : ℝ) * Real.log (K₂ * (E + 1) ^ (1 / (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_bd hn_pos.le
      _ = (n : ℝ) / 2 * Real.log (K₂ ^ 2 * (E + 1)) := hlog_sq
  -- Linearize `log(K₂² (E + 1))` using `log a ≤ a - 1` at `a = (2 ε / n) (E + 1)`.
  let a : ℝ := (2 * ε / (n : ℝ)) * (E + 1)
  have ha_pos : 0 < a := by positivity
  have hfac : K₂ ^ 2 * (E + 1) = (C_LS / ε) * a := by
    dsimp only [C_LS, a]; field_simp [hn_pos.ne', hε.ne']
  have hlog_a := Real.log_le_sub_one_of_pos ha_pos
  rw [hfac, Real.log_mul (div_pos (by positivity) hε).ne' ha_pos.ne'] at hent_n
  have hlin : (n : ℝ) / 2 * Real.log a ≤ ε * (E + 1) := by
    calc (n : ℝ) / 2 * Real.log a
        ≤ (n : ℝ) / 2 * (a - 1) := mul_le_mul_of_nonneg_left hlog_a (by positivity)
      _ ≤ (n : ℝ) / 2 * a := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε * (E + 1) := by dsimp only [a]; field_simp [hn_pos.ne']
  linarith

end LogSobolev

section DaviesHypercontractivity

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Lower-bound preservation for the Neumann heat semigroup from an a.e. lower bound on `Ω`. -/
theorem neumannHeatSemigroup_ge_of_ae_ge (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {η : ℝ} (hη : ∀ᵐ y ∂(volume.restrict (Ω : Set _)), η ≤ h y)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    η ≤ neumannHeatSemigroup S h t x := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  rw [neumannHeatSemigroup_eq_integral S h ht x]
  have hp_int : Integrable (fun y ↦ neumannHeatKernel S t x y) μ :=
    ((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        hΩ.isBounded.isCompact_closure |>.mono_set subset_closure
  have hph_int : Integrable (fun y ↦ neumannHeatKernel S t x y * h y) μ := by
    obtain ⟨M, hM⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
      (((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn)
    have hmeas : AEStronglyMeasurable (fun y ↦ neumannHeatKernel S t x y * h y) μ :=
      ((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable h)
    refine (((Lp.memLp h).integrable one_le_two).norm.const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y (subset_closure hy)) (norm_nonneg _)
  calc η = ∫ y in (Ω : Set _), neumannHeatKernel S t x y * η := by
        rw [integral_mul_const, integral_neumannHeatKernel_eq_one S ht hx, one_mul]
    _ ≤ ∫ y in (Ω : Set _), neumannHeatKernel S t x y * h y := by
        refine integral_mono_ae (hp_int.mul_const η) hph_int ?_
        filter_upwards [hη, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
        exact mul_le_mul_of_nonneg_left hy
          (neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
            ht hx (subset_closure hyΩ))

/-- Uniform bounds on the Neumann heat semigroup and its time derivative on `[t₀, ∞)`. -/
theorem exists_bound_semigroup_and_deriv_on_Ioi (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ s ≥ t₀, ∀ x, |neumannHeatSemigroup S h s x| ≤ M₀) ∧
      (∀ s ≥ t₀, ∀ x, |deriv (fun r ↦ neumannHeatSemigroup S h r x) s| ≤ M₁) := by
  let u₀ : S.idx → ℝ := fun i ↦ (‖h‖ * S.polyBoundC 0) *
    ((1 + S.eigval i) ^ S.polyBoundDeg 0 * Real.exp (-(S.eigval i) * t₀))
  let u₁ : S.idx → ℝ := fun i ↦ (‖h‖ * S.polyBoundC 0) *
    ((1 + S.eigval i) ^ (1 + S.polyBoundDeg 0) * Real.exp (-(S.eigval i) * t₀))
  have hu₀_sum : Summable u₀ := (S.summable_poly_exp (S.polyBoundDeg 0) ht₀).mul_left _
  have hu₁_sum : Summable u₁ := (S.summable_poly_exp (1 + S.polyBoundDeg 0) ht₀).mul_left _
  have hrepr : ∀ i, ‖S.basis.repr h i‖ ≤ ‖h‖ := fun i ↦ by
    rw [S.basis.repr_apply_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [S.basis.orthonormal.1 i, one_mul])
  have heig0 : ∀ i x,
      ‖S.eigfun i x‖ ≤ S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0 :=
    fun i x ↦ by simpa [norm_iteratedFDeriv_zero] using S.eigfun_iteratedFDeriv_le 0 i x
  refine ⟨∑' i, u₀ i, ∑' i, u₁ i, tsum_nonneg fun i ↦ ?_, tsum_nonneg fun i ↦ ?_,
    fun s hs x ↦ ?_, fun s hs x ↦ ?_⟩
  · have := S.polyBoundC_nonneg 0; have := S.eigval_nonneg i; positivity
  · have := S.polyBoundC_nonneg 0; have := S.eigval_nonneg i; positivity
  · rw [neumannHeatSemigroup_eq_tsum]
    have hle : ∀ i,
        ‖Real.exp (-(S.eigval i) * s) * S.basis.repr h i * S.eigfun i x‖ ≤ u₀ i := fun i ↦ by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(S.eigval i) * s) ≤ Real.exp (-(S.eigval i) * t₀) :=
        Real.exp_le_exp.mpr (by nlinarith only [hs, S.eigval_nonneg i])
      have h12 := mul_le_mul hexp (hrepr i) (norm_nonneg _) (Real.exp_pos _).le
      have h123 := mul_le_mul h12 (heig0 i x) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      exact h123.trans_eq (by dsimp only [u₀]; ring)
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hu₀_sum
    exact (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum hle hsum hu₀_sum)
  · rw [(hasDerivAt_neumannHeatSemigroup S h (lt_of_lt_of_le ht₀ hs) x).deriv]
    have hle : ∀ i, ‖-(S.eigval i) * Real.exp (-(S.eigval i) * s) *
        S.basis.repr h i * S.eigfun i x‖ ≤ u₁ i := fun i ↦ by
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (S.eigval_nonneg i), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(S.eigval i) * s) ≤ Real.exp (-(S.eigval i) * t₀) :=
        Real.exp_le_exp.mpr (by nlinarith only [hs, S.eigval_nonneg i])
      have hlam_nn : 0 ≤ 1 + S.eigval i := by linarith only [S.eigval_nonneg i]
      have h1 := mul_le_mul (show S.eigval i ≤ 1 + S.eigval i by linarith only [])
        hexp (Real.exp_pos _).le hlam_nn
      have h2 := mul_le_mul h1 (hrepr i) (norm_nonneg _) (mul_nonneg hlam_nn (Real.exp_pos _).le)
      have h3 := mul_le_mul h2 (heig0 i x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hlam_nn (Real.exp_pos _).le) (norm_nonneg _))
      exact h3.trans_eq (by dsimp only [u₁]; rw [pow_add, pow_one]; ring)
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hu₁_sum
    exact (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum hle hsum hu₁_sum)

private lemma ibp_weighted_pointwise_le {α p w_val u_val : ℝ}
    {gψ gu gw gv : EuclideanSpace ℝ (Fin n)} (hp : 2 ≤ p) (hwx : 0 < w_val)
    (hψ1 : ‖gψ‖ ≤ 1)
    (hgu : gu = Real.exp (-(α * u_val)) • (gw - (α * w_val) • gψ))
    (hgv : gv = ((p / 2) * w_val ^ (p / 2 - 1)) • gw) :
    let v_val : ℝ := w_val ^ (p / 2)
    let gφ : EuclideanSpace ℝ (Fin n) :=
      (Real.exp (α * u_val) * w_val ^ (p - 1) * α) • gψ +
        (Real.exp (α * u_val) * ((p - 1) * w_val ^ (p - 2))) • gw
    (2 * (p - 1) / p ^ 2) * ‖gv‖ ^ 2 - p * α ^ 2 * v_val ^ 2 ≤ ⟪gu, gφ⟫_ℝ := by
  intro v_val gφ
  have hp_pos : 0 < p := by linarith
  have hpm1_pos : 0 < p - 1 := by linarith
  have hgw_v : w_val ^ (p / 2 - 1) • gw = (2 / p) • gv := by
    rw [hgv, smul_smul]; congr 1; field_simp [hp_pos.ne']
  have hv_sq : v_val ^ 2 = w_val ^ p := by
    dsimp only [v_val]; rw [← Real.rpow_two, ← Real.rpow_mul hwx.le]; congr 1; ring
  have hpow1 : w_val ^ (p - 2) = (w_val ^ (p / 2 - 1)) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hwx.le]; congr 1; ring
  have hpow2 : w_val ^ (p - 1) = v_val * w_val ^ (p / 2 - 1) := by
    dsimp only [v_val]; rw [← Real.rpow_add hwx]; congr 1; ring
  have hpow3 : w_val * w_val ^ (p - 2) = w_val ^ (p - 1) := by
    rw [← Real.rpow_one_add' hwx.le (by linarith)]; congr 1; ring
  have hpow4 : w_val * w_val ^ (p - 1) = v_val ^ 2 := by
    rw [← Real.rpow_one_add' hwx.le (by linarith), hv_sq]; congr 1; ring
  have hinner_eq : ⟪gu, gφ⟫_ℝ =
      (p - 1) * ((2 / p) * ‖gv‖) ^ 2 +
        (2 - p) * α * v_val * ((2 / p) * ⟪gv, gψ⟫_ℝ) -
        α ^ 2 * v_val ^ 2 * ‖gψ‖ ^ 2 := by
    rw [hgu]; dsimp only [gφ]
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have hnn_w : ⟪gw, gw⟫_ℝ = ‖gw‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hnn_ψ : ⟪gψ, gψ⟫_ℝ = ‖gψ‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hsym : ⟪gψ, gw⟫_ℝ = ⟪gw, gψ⟫_ℝ := real_inner_comm _ _
    rw [hnn_w, hnn_ψ, hsym]
    have hnv : ‖(2 / p) • gv‖ ^ 2 = ((2 / p) * ‖gv‖) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hgw_sq : w_val ^ (p - 2) * ‖gw‖ ^ 2 = ((2 / p) * ‖gv‖) ^ 2 := by
      rw [hpow1, ← mul_pow, ← hnv, ← hgw_v, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hwx _)]
    have hgw_in : w_val ^ (p - 1) * ⟪gw, gψ⟫_ℝ = v_val * ((2 / p) * ⟪gv, gψ⟫_ℝ) := by
      rw [hpow2, mul_assoc, ← real_inner_smul_left, hgw_v, real_inner_smul_left]
    have h1 : Real.exp (-(α * u_val)) *
          ((Real.exp (α * u_val) * w_val ^ (p - 1) * α) * (⟪gw, gψ⟫_ℝ - α * w_val * ‖gψ‖ ^ 2) +
            (Real.exp (α * u_val) * ((p - 1) * w_val ^ (p - 2))) *
              (‖gw‖ ^ 2 - α * w_val * ⟪gw, gψ⟫_ℝ)) =
        (p - 1) * (w_val ^ (p - 2) * ‖gw‖ ^ 2) +
          α * (w_val ^ (p - 1) * ⟪gw, gψ⟫_ℝ) -
          (p - 1) * α * ((w_val * w_val ^ (p - 2)) * ⟪gw, gψ⟫_ℝ) -
          α ^ 2 * (w_val * w_val ^ (p - 1)) * ‖gψ‖ ^ 2 := by
      have he : Real.exp (-(α * u_val)) * Real.exp (α * u_val) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination
        (w_val ^ (p - 1) * α * (⟪gw, gψ⟫_ℝ - α * w_val * ‖gψ‖ ^ 2) +
          (p - 1) * w_val ^ (p - 2) * (‖gw‖ ^ 2 - α * w_val * ⟪gw, gψ⟫_ℝ)) * he
    rw [h1, hgw_sq, hpow3, hpow4, hgw_in]; ring
  rw [hinner_eq]
  let X : ℝ := (2 / p) * ‖gv‖
  let Y : ℝ := |α| * v_val * ‖gψ‖
  have hX_nn : 0 ≤ X := by positivity
  have hvx_pos : 0 < v_val := Real.rpow_pos_of_pos hwx _
  have hY_nn : 0 ≤ Y := by positivity
  have hcs : |(2 - p) * α * v_val * ((2 / p) * ⟪gv, gψ⟫_ℝ)| ≤ (p - 2) * X * Y := by
    have habs_in : |⟪gv, gψ⟫_ℝ| ≤ ‖gv‖ * ‖gψ‖ := abs_real_inner_le_norm _ _
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonpos (by linarith : 2 - p ≤ 0), neg_sub,
      abs_of_pos hvx_pos, abs_of_pos (by positivity : 0 < 2 / p)]
    have hmul := mul_le_mul_of_nonneg_left habs_in
      (show 0 ≤ (p - 2) * |α| * v_val * (2 / p) by positivity)
    calc (p - 2) * |α| * v_val * (2 / p * |⟪gv, gψ⟫_ℝ|)
        = (p - 2) * |α| * v_val * (2 / p) * |⟪gv, gψ⟫_ℝ| := by ring
      _ ≤ (p - 2) * |α| * v_val * (2 / p) * (‖gv‖ * ‖gψ‖) := hmul
      _ = (p - 2) * X * Y := by dsimp only [X, Y]; ring
  have hcross : -((p - 2) * X * Y) ≤ (2 - p) * α * v_val * ((2 / p) * ⟪gv, gψ⟫_ℝ) :=
    neg_le_of_abs_le hcs
  have hyoung : (p - 2) * X * Y ≤
      ((p - 1) / 2) * X ^ 2 + ((p - 2) ^ 2 / (2 * (p - 1))) * Y ^ 2 := by
    have hsq : 0 ≤ ((p - 1) * X - (p - 2) * Y) ^ 2 / (2 * (p - 1)) := by positivity
    have hid : ((p - 1) / 2) * X ^ 2 + ((p - 2) ^ 2 / (2 * (p - 1))) * Y ^ 2 -
        (p - 2) * X * Y = ((p - 1) * X - (p - 2) * Y) ^ 2 / (2 * (p - 1)) := by
      field_simp [hpm1_pos.ne']; ring
    linarith
  have hcoeffY : 1 + (p - 2) ^ 2 / (2 * (p - 1)) ≤ p := by
    rw [← sub_nonneg]
    have hid : p - (1 + (p - 2) ^ 2 / (2 * (p - 1))) = (p ^ 2 - 2) / (2 * (p - 1)) := by
      field_simp [hpm1_pos.ne']; ring
    rw [hid]; exact div_nonneg (by nlinarith) (by linarith)
  have hY2 : Y ^ 2 ≤ α ^ 2 * v_val ^ 2 := by
    dsimp only [Y]; rw [mul_pow, mul_pow, sq_abs]
    have hψsq : ‖gψ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg gψ]
    calc α ^ 2 * v_val ^ 2 * ‖gψ‖ ^ 2 ≤ α ^ 2 * v_val ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hψsq (by positivity)
      _ = α ^ 2 * v_val ^ 2 := mul_one _
  have hY2_eq : α ^ 2 * v_val ^ 2 * ‖gψ‖ ^ 2 = Y ^ 2 := by
    dsimp only [Y]; rw [mul_pow, mul_pow, sq_abs]
  have hX2_eq : ((p - 1) / 2) * X ^ 2 = (2 * (p - 1) / p ^ 2) * ‖gv‖ ^ 2 := by
    dsimp only [X]; field_simp [hp_pos.ne']
  nlinarith [hcross, hyoung, hcoeffY, hY2, sq_nonneg Y]

/-- Weighted Green integration-by-parts dissipation estimate for `w = e^{α ψ} u` (`p ≥ 2`). -/
theorem ibp_weighted_semigroup_bound
    (hn : 2 ≤ n) (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_grad : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient ψ x‖ ≤ 1)
    (α : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (hu_N : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪gradient u x, gradient ρ x⟫_ℝ = 0)
    (hu_pos : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < u x)
    {p : ℝ} (hp : 2 ≤ p) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (α * ψ x) * u x
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (w x) ^ (p / 2)
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Laplacian.laplacian u x * (Real.exp (α * ψ x) * (w x) ^ (p - 1)) ≤
      -(2 * (p - 1) / p ^ 2) * (∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) +
        p * α ^ 2 * ∫ x in (Ω : Set _), (v x) ^ 2 := by
  intro w v
  have hw_pos : ∀ x ∈ closure (Ω : Set _), 0 < w x := fun x hx ↦
    mul_pos (Real.exp_pos _) (hu_pos x hx)
  have hw_cd : ContDiff ℝ 1 w :=
    ((contDiff_const.mul hψ_cd).exp.of_le (by simp)).mul (hu_cd.of_le (by simp))
  have hφ_raw_cont : ContinuousOn (fun x ↦ Real.exp (α * ψ x) * (w x) ^ (p - 1))
      (closure (Ω : Set _)) :=
    ((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).mul
      (hw_cd.continuous.continuousOn.rpow_const fun x hx ↦ Or.inl (hw_pos x hx).ne')
  have hφ_raw_hasGrad : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasGradientAt (fun y ↦ Real.exp (α * ψ y) * (w y) ^ (p - 1))
        ((Real.exp (α * ψ x) * (w x) ^ (p - 1) * α) • gradient ψ x +
          (Real.exp (α * ψ x) * ((p - 1) * (w x) ^ (p - 2))) • gradient w x) x := fun x hx ↦ by
    have hψ_at : HasGradientAt ψ (gradient ψ x) x :=
      (hψ_cd.differentiable (by simp) x).hasGradientAt
    have hw_at : HasGradientAt w (gradient w x) x :=
      (hw_cd.differentiable one_ne_zero x).hasGradientAt
    have hexp_at : HasGradientAt (fun y ↦ Real.exp (α * ψ y))
        ((Real.exp (α * ψ x) * α) • gradient ψ x) x := by
      have hd := (hasDerivAt_exp (α * ψ x)).comp_hasFDerivAt x
        ((hasGradientAt_iff_hasFDerivAt.mp hψ_at).const_mul α)
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, mul_smul]; exact hd
    have hpow_at : HasGradientAt (fun y ↦ (w y) ^ (p - 1))
        (((p - 1) * (w x) ^ (p - 2)) • gradient w x) x := by
      have hd := (Real.hasDerivAt_rpow_const (p := p - 1)
        (Or.inl (hw_pos x hx).ne')).comp_hasFDerivAt x (hasGradientAt_iff_hasFDerivAt.mp hw_at)
      have hsub : p - 1 - 1 = p - 2 := by ring
      rw [hsub] at hd
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hd
    have hmul := (hasGradientAt_iff_hasFDerivAt.mp hexp_at).mul
      (hasGradientAt_iff_hasFDerivAt.mp hpow_at)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hmul using 1; ext z
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul]
    ring
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ.isSmoothBoundedDomain
  let φ_raw : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (α * ψ x) * (w x) ^ (p - 1)
  have hφ_raw_grad_eq : ∀ x ∈ closure (Ω : Set _),
      gradient φ_raw x = (Real.exp (α * ψ x) * (w x) ^ (p - 1) * α) • gradient ψ x +
        (Real.exp (α * ψ x) * ((p - 1) * (w x) ^ (p - 2))) • gradient w x :=
    fun x hx ↦ (hφ_raw_hasGrad x hx).gradient
  have hφ_raw_diff : DifferentiableOn ℝ φ_raw (Ω : Set _) := fun x hx ↦
    (hφ_raw_hasGrad x (subset_closure hx)).differentiableAt.differentiableWithinAt
  have hφ_raw_grad_cont : ContinuousOn (gradient φ_raw) (closure (Ω : Set _)) := by
    have hc : ContinuousOn (fun x ↦
        (Real.exp (α * ψ x) * (w x) ^ (p - 1) * α) • gradient ψ x +
          (Real.exp (α * ψ x) * ((p - 1) * (w x) ^ (p - 2))) • gradient w x)
        (closure (Ω : Set _)) := by
      have h1 : ContinuousOn (fun x ↦ Real.exp (α * ψ x) * (w x) ^ (p - 1) * α)
          (closure (Ω : Set _)) := hφ_raw_cont.mul continuousOn_const
      have h2 : ContinuousOn (fun x ↦ Real.exp (α * ψ x) * ((p - 1) * (w x) ^ (p - 2)))
          (closure (Ω : Set _)) :=
        ((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).mul
          (continuousOn_const.mul
            (hw_cd.continuous.continuousOn.rpow_const fun x hx ↦ Or.inl (hw_pos x hx).ne'))
      have hgψ : Continuous (gradient ψ) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hψ_cd.continuous_fderiv (by simp))
      have hgw : Continuous (gradient w) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hw_cd.continuous_fderiv one_ne_zero)
      exact (h1.smul hgψ.continuousOn).add (h2.smul hgw.continuousOn)
    exact hc.congr fun x hx ↦ hφ_raw_grad_eq x hx
  let φ := hestenesExtend hn A φ_raw
  have hφ_cd : ContDiff ℝ 1 φ :=
    contDiff_hestenesExtend hn A hφ_raw_cont hφ_raw_diff hφ_raw_grad_cont
  have hgreen := greenFirstIdentity_zeroNeumann hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
    hρ_norm hu_cd hφ_cd hu_N
  have hlhs_eq : ∫ x in (Ω : Set _), Laplacian.laplacian u x * φ_raw x =
      -(∫ x in (Ω : Set _), ⟪gradient u x, gradient φ_raw x⟫_ℝ) := by
    have h1 : ∫ x in (Ω : Set _), Laplacian.laplacian u x * φ_raw x =
        ∫ x in (Ω : Set _), Laplacian.laplacian u x * φ x :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
        dsimp only [φ]; rw [hestenesExtend_eq_on_closure hn A φ_raw (subset_closure hx)]
    have h2 : ∫ x in (Ω : Set _), ⟪gradient u x, gradient φ x⟫_ℝ =
        ∫ x in (Ω : Set _), ⟪gradient u x, gradient φ_raw x⟫_ℝ :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
        dsimp only [φ]
        rw [gradient_hestenesExtend_eq_on_closure hn A hφ_raw_cont hφ_raw_diff hφ_raw_grad_cont
          (subset_closure hx)]
    rw [h1, hgreen, h2]
  -- Pointwise lower bound on `⟪gradient u x, gradient φ_raw x⟫_ℝ`.
  have hv_hasGrad : ∀ x ∈ closure (Ω : Set _),
      HasGradientAt v (((p / 2) * (w x) ^ (p / 2 - 1)) • gradient w x) x := fun x hx ↦ by
    have hw_at : HasGradientAt w (gradient w x) x :=
      (hw_cd.differentiable one_ne_zero x).hasGradientAt
    have hd := (Real.hasDerivAt_rpow_const (p := p / 2)
      (Or.inl (hw_pos x hx).ne')).comp_hasFDerivAt x (hasGradientAt_iff_hasFDerivAt.mp hw_at)
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hd
  have hpt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (2 * (p - 1) / p ^ 2) * ‖gradient v x‖ ^ 2 - p * α ^ 2 * (v x) ^ 2 ≤
        ⟪gradient u x, gradient φ_raw x⟫_ℝ := fun x hx ↦ by
    have hxcl : x ∈ closure (Ω : Set _) := subset_closure hx
    have hψ_at : HasGradientAt ψ (gradient ψ x) x :=
      (hψ_cd.differentiable (by simp) x).hasGradientAt
    have hu_at : HasGradientAt u (gradient u x) x :=
      (hu_cd.differentiable (by simp) x).hasGradientAt
    have hw_grad_eq : gradient w x =
        (Real.exp (α * ψ x) * α * u x) • gradient ψ x + Real.exp (α * ψ x) • gradient u x := by
      have hexp_at : HasGradientAt (fun y ↦ Real.exp (α * ψ y))
          ((Real.exp (α * ψ x) * α) • gradient ψ x) x := by
        have hd := (hasDerivAt_exp (α * ψ x)).comp_hasFDerivAt x
          ((hasGradientAt_iff_hasFDerivAt.mp hψ_at).const_mul α)
        rw [hasGradientAt_iff_hasFDerivAt, map_smul, mul_smul]; exact hd
      have hmul := (hasGradientAt_iff_hasFDerivAt.mp hexp_at).mul
        (hasGradientAt_iff_hasFDerivAt.mp hu_at)
      have hgw : HasGradientAt w
          ((Real.exp (α * ψ x) * α * u x) • gradient ψ x +
            Real.exp (α * ψ x) • gradient u x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hmul using 1; ext z
        simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
          inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul]; ring
      exact hgw.gradient
    have hu_grad_eq : gradient u x =
        Real.exp (-(α * ψ x)) • (gradient w x - (α * w x) • gradient ψ x) := by
      rw [hw_grad_eq]
      have h1 : Real.exp (α * ψ x) * α * u x = α * w x := by dsimp only [w]; ring
      rw [h1, add_sub_cancel_left, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul]
    rw [hφ_raw_grad_eq x hxcl]
    exact ibp_weighted_pointwise_le hp (hw_pos x hxcl) (hψ_grad x hx) hu_grad_eq
      (hv_hasGrad x hxcl).gradient
  -- Integrate the pointwise inequality over `Ω`.
  have hgv_cont : ContinuousOn (gradient v) (closure (Ω : Set _)) := by
    have hgw : Continuous (gradient w) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hw_cd.continuous_fderiv one_ne_zero)
    have hc : ContinuousOn (fun x ↦ ((p / 2) * (w x) ^ (p / 2 - 1)) • gradient w x)
        (closure (Ω : Set _)) :=
      (continuousOn_const.mul (hw_cd.continuous.continuousOn.rpow_const fun x hx ↦
        Or.inl (hw_pos x hx).ne')).smul hgw.continuousOn
    exact hc.congr fun x hx ↦ (hv_hasGrad x hx).gradient
  have hv_cont : ContinuousOn v (closure (Ω : Set _)) :=
    hw_cd.continuous.continuousOn.rpow_const fun x hx ↦ Or.inl (hw_pos x hx).ne'
  have hint_gv : IntegrableOn (fun x ↦ ‖gradient v x‖ ^ 2) (Ω : Set _) :=
    ((hgv_cont.norm.pow 2).integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
      subset_closure
  have hint_v2 : IntegrableOn (fun x ↦ (v x) ^ 2) (Ω : Set _) :=
    ((hv_cont.pow 2).integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hint_in : IntegrableOn (fun x ↦ ⟪gradient u x, gradient φ_raw x⟫_ℝ) (Ω : Set _) := by
    have hgu : Continuous (gradient u) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hu_cd.continuous_fderiv (by simp))
    exact ((hgu.continuousOn.inner hφ_raw_grad_cont).integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hint_le := setIntegral_mono_on
    ((hint_gv.const_mul (2 * (p - 1) / p ^ 2)).sub (hint_v2.const_mul (p * α ^ 2)))
    hint_in Ω.isOpen.measurableSet hpt
  dsimp only [Pi.sub_apply] at hint_le
  rw [integral_sub (hint_gv.const_mul _) (hint_v2.const_mul _),
    integral_const_mul, integral_const_mul] at hint_le
  change ∫ x in (Ω : Set _), Laplacian.laplacian u x * φ_raw x ≤ _
  rw [hlhs_eq]; linarith


end DaviesHypercontractivity

end
end
end TauCeti.PDE
