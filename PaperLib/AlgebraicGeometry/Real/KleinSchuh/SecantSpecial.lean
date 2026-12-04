module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.SecantBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DSlope

/-!
# Global Secant 1-Form Construction and Local Analysis at Nodes and `L₀`

This module constructs the global continuous secant 1-form
`s₂ : ContinuousOneForm C.Normalization` associated to a
`GenericSecantFrame C (secantAvoidSet C)` and analyzes its vanishing, local index, and zero
isolation at:

* isolated real node branches (acnodes): `s₂ = 0`, `localIndex = -1`, isolated zero;
* non-real node branches: `s₂ ≠ 0`;
* real hyperbolic node branches (crunodes): `s₂ ≠ 0`;
* smooth points on `L₀ = {X₁ = 0}`: `s₂ = 0`, `localIndex = -1`, isolated zero.
-/

public section

open scoped Topology ComplexConjugate Matrix LinearAlgebra.Projectivization Manifold
open Filter Metric Set MvPolynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Reusable real-symmetric local matching helper -/

/-- For a real-symmetric `LocalImmersion L₀` at a real non-acnode point `y₀`, the local secant
value along shifted immersions near `0` matches `acnodeDamping * conj (w z 1) * H z`, where `H`
is the uniform real-analytic factor from `real_analytic_secantRaw_expansion`. -/
theorem secantVal_realSymmetric_local {C : NodalPlaneCurve}
    (Q : GenericSecantFrame C (secantAvoidSet C)) {y₀ : C.Normalization}
    (L₀ : C.LocalImmersion y₀)
    (hconj₀ : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, L₀.γ (conj z) k = conj (L₀.γ z k))
    (hniso : ¬ ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
      C.resolve y₀ = Projectivization.embedReal pR) :
    let w := secantLift Q L₀.γ
    ∃ H : ℂ → ℂ,
      ContinuousAt H 0 ∧
      H 0 = -Complex.I * det3C (w 0) (deriv w 0) (deriv (deriv w) 0) /
        (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L₀' : C.LocalImmersion (L₀.φ.1.symm z)),
        L₀'.φ = holChartTranslate L₀.φ z → L₀'.γ = (fun t ↦ L₀.γ (z + t)) →
          secantVal C Q (L₀.φ.1.symm z) L₀' =
            (acnodeDamping (acnodePts C Q) (w z) : ℂ) * (conj (w z 1) * H z)) ∧
      (det3C (w 0) (deriv w 0) (deriv (deriv w) 0) = 0 →
        HasFDerivAt H
          (((-Complex.I / 3) *
            det3C (w 0) (deriv w 0) (deriv (deriv (deriv w)) 0) /
            (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ)) • conjAddTwoId) 0) := by
  intro w
  obtain ⟨hw_an, hw0_ne, _, hw_li⟩ := secantLift_props Q L₀
  have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hw_an k).eventually_analyticAt
  have hdw_all :
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ deriv w u k) z :=
    Filter.eventually_all.mpr fun k ↦ (((hw_an k).deriv).congr (hw_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)).eventually_analyticAt
  have hw_conj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, w (conj z) k = conj (w z k) := by
    filter_upwards [hconj₀] with z hz k
    have h1 := congr_fun (secantLift_conj Q L₀.γ z) k
    dsimp only [w]
    rw [h1, secantLift_apply, secantLift_apply]
    congr 1; ext j; exact hz j
  obtain ⟨H, hH_cont, hH0, hH_match, hH_fd⟩ :=
    real_analytic_secantRaw_expansion (LinearMap.proj 1) hw_an hw0_ne hw_li hw_conj
  have hdamp0_pos : 0 < acnodeDamping (acnodePts C Q) (w 0) :=
    lt_of_le_of_ne (acnodeDamping_nonneg _ _)
      (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L₀).mp hniso))
  have hdamp_ev : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < acnodeDamping (acnodePts C Q) (w z) :=
    (continuousAt_acnodeDamping (acnodePts C Q) (acnodePts_ne_zero C Q)
      (fun k ↦ (hw_an k).continuousAt) hw0_ne).eventually (lt_mem_nhds hdamp0_pos)
  choose S₁c S₂c hS₁_cont _ hS₁0 _ _ hS_ev using
    fun k : Fin 3 ↦ analytic_conj_sub_factor (hw_an k)
  let S₁ : ℂ → Fin 3 → ℂ := fun z k ↦ S₁c k z
  have hS₁_0 : S₁ 0 = deriv w 0 := funext fun k ↦
    (hS₁0 k).trans (deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) k).symm
  have hwedge_S₁_ev : ∀ᶠ z in 𝓝 (0 : ℂ), wedge3 (w z) (S₁ z) ≠ 0 := by
    have hne0 : wedge3 (w 0) (S₁ 0) ≠ 0 := by
      rw [hS₁_0]; exact (wedge3_ne_zero_iff_linearIndependent _ _).mpr hw_li
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, wedge3 (w 0) (S₁ 0) k ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (funext hall)
    have hwc : ContinuousAt (fun z ↦ wedge3 (w z) (S₁ z) k) 0 := by
      have heq : (fun z ↦ wedge3 (w z) (S₁ z) k) =
          fun z ↦ match k with
            | 0 => w z 1 * S₁c 2 z - w z 2 * S₁c 1 z
            | 1 => w z 2 * S₁c 0 z - w z 0 * S₁c 2 z
            | 2 => w z 0 * S₁c 1 z - w z 1 * S₁c 0 z := by
        ext z; fin_cases k <;> simp [wedge3_eq, S₁]
      rw [heq]; fin_cases k
      · exact ((hw_an 1).continuousAt.mul (hS₁_cont 2)).sub
          ((hw_an 2).continuousAt.mul (hS₁_cont 1))
      · exact ((hw_an 2).continuousAt.mul (hS₁_cont 0)).sub
          ((hw_an 0).continuousAt.mul (hS₁_cont 2))
      · exact ((hw_an 0).continuousAt.mul (hS₁_cont 1)).sub
          ((hw_an 1).continuousAt.mul (hS₁_cont 0))
    filter_upwards [hwc.eventually_ne hk] with z hz h0
    exact hz (by simp [h0])
  refine ⟨H, hH_cont, hH0, ?_, hH_fd⟩
  filter_upwards [L₀.hγ_ev, hw_all.eventually_nhds, hdw_all, hw_conj, hH_match, hdamp_ev,
    Filter.eventually_all.mpr hS_ev, hwedge_S₁_ev]
    with z ⟨_, hγz_ne, hres_z⟩ hwa_nhds hdwa hcz ⟨hH_nr, hH_r⟩ hdamp_z hSz hwS₁ L₀' _
      hL₀'_γ
  have hfn : secantLift Q L₀'.γ = fun t ↦ w (z + t) := by
    ext t k; simp [w, secantLift_apply, hL₀'_γ]
  have h0 : secantLift Q L₀'.γ 0 = w z := by simp [hfn]
  have hd1_ev : ∀ᶠ t in 𝓝 (0 : ℂ), deriv (secantLift Q L₀'.γ) t = deriv w (z + t) := by
    have htend : Tendsto (fun t : ℂ ↦ z + t) (𝓝 (0 : ℂ)) (𝓝 z) := by
      have hca : ContinuousAt (fun t : ℂ ↦ z + t) 0 :=
        continuousAt_const.add continuousAt_id
      simpa using hca.tendsto
    filter_upwards [htend.eventually hwa_nhds] with t hta
    ext k
    have hcomp : ∀ j : Fin 3, HasDerivAt (fun u ↦ w (z + u) j)
        (deriv (fun u ↦ w u j) (z + t)) t := fun j ↦ by
      have hd0 := (hta j).differentiableAt.hasDerivAt
      simpa [Function.comp_def, mul_one] using
        HasDerivAt.comp t hd0 ((hasDerivAt_id t).const_add z)
    rw [hfn, deriv_pi_apply (fun j ↦ (hcomp j).differentiableAt) k, (hcomp k).deriv,
      deriv_pi_apply (fun j ↦ (hta j).differentiableAt) k]
  have hd1 : deriv (secantLift Q L₀'.γ) 0 = deriv w z := by
    simpa using hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (secantLift Q L₀'.γ)) 0 = deriv (deriv w) z := by
    rw [Filter.EventuallyEq.deriv_eq hd1_ev]
    ext k
    have hcomp : ∀ j : Fin 3, HasDerivAt (fun u ↦ deriv w (z + u) j)
        (deriv (fun u ↦ deriv w u j) z) 0 := fun j ↦ by
      have hd0 : HasDerivAt (fun u ↦ deriv w u j)
          (deriv (fun u ↦ deriv w u j) z) (z + (0 : ℂ)) := by
        rw [add_zero]; exact (hdwa j).differentiableAt.hasDerivAt
      simpa [Function.comp_def, mul_one] using
        HasDerivAt.comp (0 : ℂ) hd0 ((hasDerivAt_id (0 : ℂ)).const_add z)
    rw [deriv_pi_apply (fun j ↦ (hcomp j).differentiableAt) k, (hcomp k).deriv,
      deriv_pi_apply (fun j ↦ (hdwa j).differentiableAt) k]
  have hniso_z : ¬ ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
      C.resolve (L₀.φ.1.symm z) = Projectivization.embedReal pR := by
    rw [← acnodeDamping_eq_zero_iff_isolated Q L₀', h0]
    exact hdamp_z.ne'
  by_cases him : z.im = 0
  · have hreal_z : C.resolve (L₀.φ.1.symm z) ∈
        Set.range (Projectivization.embedReal (σ := Fin 3)) := by
      rw [hres_z, mem_range_embedReal_secantLift_iff Q hγz_ne]
      have hcw : (fun k ↦ conj (w z k)) = w z := funext fun k ↦ by
        rw [← hcz k, Complex.conj_eq_iff_im.mpr him]
      rw [← secantLift_apply Q L₀.γ z]
      change wedge3 (w z) (fun k ↦ conj (w z k)) = 0
      rw [hcw, wedge3_self]
    rw [secantVal_of_real_not_isolated C Q L₀' hreal_z hniso_z, h0, hd1, hd2, hH_r him]
    simp only [LinearMap.proj_apply, w]
  · have hnr_z : C.resolve (L₀.φ.1.symm z) ∉
        Set.range (Projectivization.embedReal (σ := Fin 3)) := by
      rw [hres_z, mem_range_embedReal_secantLift_iff Q hγz_ne]
      rw [← secantLift_apply Q L₀.γ z]
      change wedge3 (w z) (fun k ↦ conj (w z k)) ≠ 0
      have hcw : (fun k ↦ conj (w z k)) = w z + (conj z - z) • S₁ z := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, S₁]
        rw [← hcz k]; linear_combination (hSz k).1
      rw [hcw, wedge3_add_right, wedge3_self, zero_add, wedge3_smul_right]
      have hsub_ne : conj z - z ≠ 0 := by
        intro h0'
        have h1 := congrArg Complex.im h0'
        simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h1
        exact him (by linarith)
      exact smul_ne_zero hsub_ne hwS₁
    rw [secantVal_of_not_real C Q L₀' hnr_z, h0, hd1, hH_nr him]
    simp only [LinearMap.proj_apply, w]

/-! ### Continuity of `secantVal` and global construction of `s₂` -/

theorem secantVal_cont (C : NodalPlaneCurve)
    (Q : GenericSecantFrame C (secantAvoidSet C)) (y₀ : C.Normalization)
    (L : C.LocalImmersion y₀) :
    ∃ f : ℂ → ℂ, ContinuousAt f 0 ∧ f 0 = secantVal C Q y₀ L ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
        L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
          secantVal C Q (L.φ.1.symm z) L' = f z := by
  by_cases hnr : C.resolve y₀ ∉ Set.range (Projectivization.embedReal (σ := Fin 3))
  · let w : ℂ → Fin 3 → ℂ := secantLift Q L.γ
    obtain ⟨hw_an, hw0_ne, _, _⟩ := secantLift_props Q L
    have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z :=
      Filter.eventually_all.mpr fun k ↦ (hw_an k).eventually_analyticAt
    have hdw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv w z k) 0 := fun k ↦
      ((hw_an k).deriv).congr (hw_all.mono fun z hz ↦
        (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
    have hwedge0_ne : wedge3 (w 0) (fun k ↦ conj (w 0 k)) ≠ 0 := by
      intro h0
      apply hnr
      rw [← L.hγ0_eq, mem_range_embedReal_secantLift_iff Q L.hγ0_ne,
        ← secantLift_apply Q L.γ 0]
      exact h0
    let f : ℂ → ℂ := fun z ↦
      (acnodeDamping (acnodePts C Q) (w z) : ℂ) * secantRaw (LinearMap.proj 1) (w z) (deriv w z)
    have hwedge_cont : ∀ k : Fin 3,
        ContinuousAt (fun z ↦ wedge3 (w z) (fun j ↦ conj (w z j)) k) 0 := fun k ↦ by
      have heq : (fun z ↦ wedge3 (w z) (fun j ↦ conj (w z j)) k) =
          fun z ↦ match k with
            | 0 => w z 1 * conj (w z 2) - w z 2 * conj (w z 1)
            | 1 => w z 2 * conj (w z 0) - w z 0 * conj (w z 2)
            | 2 => w z 0 * conj (w z 1) - w z 1 * conj (w z 0) := by
        ext z; fin_cases k <;> simp [wedge3_eq]
      rw [heq]
      fin_cases k
      · exact ((hw_an 1).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
          (hw_an 2).continuousAt)).sub ((hw_an 2).continuousAt.mul
          (Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt))
      · exact ((hw_an 2).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
          (hw_an 0).continuousAt)).sub ((hw_an 0).continuousAt.mul
          (Complex.continuous_conj.continuousAt.comp (hw_an 2).continuousAt))
      · exact ((hw_an 0).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
          (hw_an 1).continuousAt)).sub ((hw_an 1).continuousAt.mul
          (Complex.continuous_conj.continuousAt.comp (hw_an 0).continuousAt))
    have hden_cont : ContinuousAt
        (fun z ↦ ((normSq3 (wedge3 (w z) (fun j ↦ conj (w z j))) / 4 : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_normSq3 hwedge_cont).div_const 4)
    have hden0_ne : ((normSq3 (wedge3 (w 0) (fun j ↦ conj (w 0 j))) / 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (normSq3_pos hwedge0_ne) (by norm_num)).ne'
    have hdet_cont : ContinuousAt
        (fun z ↦ det3C (w z) (fun j ↦ conj (w z j)) (deriv w z)) 0 := by
      simp only [det3C_eq]
      have hcw : ∀ k : Fin 3, ContinuousAt (fun z ↦ conj (w z k)) 0 :=
        fun k ↦ Complex.continuous_conj.continuousAt.comp (hw_an k).continuousAt
      exact ((((hw_an 0).continuousAt.mul
        (((hcw 1).mul (hdw_an 2).continuousAt).sub ((hcw 2).mul (hdw_an 1).continuousAt))).sub
        ((hw_an 1).continuousAt.mul
          (((hcw 0).mul (hdw_an 2).continuousAt).sub ((hcw 2).mul (hdw_an 0).continuousAt)))).add
        ((hw_an 2).continuousAt.mul
          (((hcw 0).mul (hdw_an 1).continuousAt).sub ((hcw 1).mul (hdw_an 0).continuousAt))))
    have hraw_cont :
        ContinuousAt (fun z ↦ secantRaw (LinearMap.proj 1) (w z) (deriv w z)) 0 := by
      simp only [secantRaw_eq, secantRatio_eq, LinearMap.proj_apply]
      exact (Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt).mul
        ((continuousAt_const.mul hdet_cont).div hden_cont hden0_ne)
    have hf_cont : ContinuousAt f 0 :=
      (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_acnodeDamping (acnodePts C Q) (acnodePts_ne_zero C Q)
          (fun k ↦ (hw_an k).continuousAt) hw0_ne)).mul hraw_cont
    have hf_0 : f 0 = secantVal C Q y₀ L := by
      rw [secantVal_of_not_real C Q L hnr]
    refine ⟨f, hf_cont, hf_0, ?_⟩
    have hwedge_ev : ∀ᶠ z in 𝓝 (0 : ℂ), wedge3 (w z) (fun j ↦ conj (w z j)) ≠ 0 := by
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, wedge3 (w 0) (fun j ↦ conj (w 0 j)) k ≠ 0 := by
        by_contra hall; push Not at hall; exact hwedge0_ne (funext hall)
      filter_upwards [(hwedge_cont k).eventually_ne hk] with z hz h0
      exact hz (by simp [h0])
    filter_upwards [L.hγ_ev, hw_all, hwedge_ev] with z ⟨_, hγz_ne, hres_z⟩ hwa hwz L' _ hL'_γ
    have hnr_z : C.resolve (L.φ.1.symm z) ∉
        Set.range (Projectivization.embedReal (σ := Fin 3)) := by
      rw [hres_z, mem_range_embedReal_secantLift_iff Q hγz_ne, ← secantLift_apply Q L.γ z]
      exact hwz
    rw [secantVal_of_not_real C Q L' hnr_z]
    have h0 : secantLift Q L'.γ 0 = secantLift Q L.γ z := by simp [secantLift_apply, hL'_γ]
    have hd : deriv (secantLift Q L'.γ) 0 = deriv (secantLift Q L.γ) z := by
      have hfn : secantLift Q L'.γ = fun t ↦ w (z + t) := by
        ext t k; simp [w, secantLift_apply, hL'_γ]
      rw [hfn]
      ext k
      have hcomp : ∀ j : Fin 3, HasDerivAt (fun t ↦ w (z + t) j)
          (deriv (fun u ↦ w u j) z) 0 := fun j ↦ by
        have hd0 : HasDerivAt (fun u ↦ w u j) (deriv (fun u ↦ w u j) z) (z + (0 : ℂ)) := by
          rw [add_zero]; exact (hwa j).differentiableAt.hasDerivAt
        simpa [Function.comp_def, mul_one] using
          HasDerivAt.comp (0 : ℂ) hd0 ((hasDerivAt_id (0 : ℂ)).const_add z)
      rw [deriv_pi_apply (fun j ↦ (hcomp j).differentiableAt) k, (hcomp k).deriv,
        deriv_pi_apply (fun j ↦ (hwa j).differentiableAt) k]
    rw [h0, hd]
  · by_cases hiso : ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
        C.resolve y₀ = Projectivization.embedReal pR
    · obtain ⟨pR, hpR, hres⟩ := hiso
      induction y₀ using TauCeti.PunctureFilling.induction with
      | incl q =>
        exfalso
        rw [C.resolve_incl] at hres
        have hsing : q.1 ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
          rw [hres]
          induction pR using Projectivization.ind with | h v hv =>
          exact _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
            C.hF hv ((_root_.AlgebraicGeometry.mem_isolatedRealNodeSet_mk C.hF v hv).mp hpR).1
        exact q.2.2 hsing
      | center i =>
        rw [C.resolve_center] at hres
        obtain ⟨L₀, f₀, _, _, hf₀_cont, hf₀_0, hf₀_ev, _⟩ :=
          secantVal_acnode_local Q i hres hpR
        have hf₀_val : f₀ 0 =
            secantVal C Q (TauCeti.PunctureFilling.center C.branchMap i) L₀ := by
          rw [hf₀_0, secantVal_of_isolated C Q L₀
            ⟨pR, hpR, by rw [C.resolve_center, hres]⟩]
        exact hcont_of_single_immersion (secantVal C Q) (secantVal_change C Q) L₀ f₀
          hf₀_cont hf₀_val hf₀_ev L
    · push Not at hnr
      obtain ⟨L₀, hconj₀⟩ := exists_realSymmetric_immersion hnr hiso
      let w : ℂ → Fin 3 → ℂ := secantLift Q L₀.γ
      obtain ⟨hw_an, hw0_ne, _, _⟩ := secantLift_props Q L₀
      obtain ⟨H, hH_cont, _, hf₀_ev, _⟩ := secantVal_realSymmetric_local Q L₀ hconj₀ hiso
      let f₀ : ℂ → ℂ := fun z ↦
        (acnodeDamping (acnodePts C Q) (w z) : ℂ) * (conj (w z 1) * H z)
      have hf₀_cont : ContinuousAt f₀ 0 :=
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_acnodeDamping (acnodePts C Q) (acnodePts_ne_zero C Q)
            (fun k ↦ (hw_an k).continuousAt) hw0_ne)).mul
          ((Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt).mul hH_cont)
      have hf₀_0 : f₀ 0 = secantVal C Q y₀ L₀ := by
        have ⟨L₀', hφ, hγ, _⟩ := L₀.eventually_shift.self_of_nhds
        have hpt0 : L₀.φ.1.symm 0 = y₀ := by rw [← L₀.hφy, L₀.φ.1.left_inv L₀.hy]
        have hval := hf₀_ev.self_of_nhds L₀' hφ hγ
        have hcast_val : ∀ {y₁ y₂ : C.Normalization} (heq : y₁ = y₂)
            (L₁ : C.LocalImmersion y₁),
            secantVal C Q y₁ L₁ = secantVal C Q y₂ (heq ▸ L₁) := by
          rintro y₁ _ rfl L₁; rfl
        have hcast_φ : ∀ {y₁ y₂ : C.Normalization} (heq : y₁ = y₂)
            (L₁ : C.LocalImmersion y₁), (heq ▸ L₁).φ = L₁.φ := by
          rintro y₁ _ rfl L₁; rfl
        have hL₀'_eq : secantVal C Q (L₀.φ.1.symm 0) L₀' = secantVal C Q y₀ L₀ := by
          rw [hcast_val hpt0 L₀', secantVal_change C Q y₀ L₀ (hpt0 ▸ L₀'),
            hcast_φ hpt0 L₀', hφ]
          have h1 := holChartTranslate_deriv_transition L₀.φ 0 L₀.hy
          rw [L₀.hφy] at h1
          rw [h1, inv_one, one_mul]
        exact hval.symm.trans hL₀'_eq
      exact hcont_of_single_immersion (secantVal C Q) (secantVal_change C Q) L₀ f₀
        hf₀_cont hf₀_0 hf₀_ev L

/-- Global construction of the continuous secant 1-form `s₂` associated to a
`GenericSecantFrame C (secantAvoidSet C)`. -/
theorem NodalPlaneCurve.exists_secantOneForm_raw (C : NodalPlaneCurve)
    (Q : GenericSecantFrame C (secantAvoidSet C)) :
    ∃ s₂ : ContinuousOneForm C.Normalization,
      (∀ (y : C.Normalization) (L : C.LocalImmersion y),
        s₂.repr L.φ y = secantVal C Q y L) ∧
      (∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
        ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
          L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
            s₂.repr L.φ (L.φ.1.symm z) = secantVal C Q (L.φ.1.symm z) L') :=
  oneFormOfLocalVal (secantVal C Q) (secantVal_change C Q) (secantVal_cont C Q)

/-! ### Isolation helper and local analysis at nodes and `L₀` -/

/-- If `s.repr L.φ (L.φ.1.symm z) ≠ 0` on `𝓝[≠] 0`, then `y` is an isolated zero of `s`. -/
theorem isolated_zero_of_eventually_ne {C : NodalPlaneCurve}
    (s : ContinuousOneForm C.Normalization) {y : C.Normalization} (L : C.LocalImmersion y)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s.repr L.φ (L.φ.1.symm z) ≠ 0) :
    ∀ᶠ x in 𝓝 y, s.toSection x = 0 → x = y := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → s.repr L.φ (L.φ.1.symm z) ≠ 0 :=
    eventually_nhdsWithin_iff.mp hne
  have htend : Tendsto L.φ.1 (𝓝 y) (𝓝 (0 : ℂ)) := by
    rw [← L.hφy]
    exact (L.φ.1.continuousOn_toFun.continuousAt (L.φ.1.open_source.mem_nhds L.hy)).tendsto
  filter_upwards [L.φ.1.open_source.mem_nhds L.hy, htend.eventually h1] with x hx hzx hx0
  have hr0 : s.repr L.φ x = 0 := (s.toSection_eq_zero_iff L.φ hx).mp hx0
  by_contra hxy
  have hφx_ne : L.φ.1 x ≠ 0 := fun h0 ↦ hxy (L.φ.1.injOn hx L.hy (h0.trans L.hφy.symm))
  have := hzx hφx_ne
  rw [L.φ.1.left_inv hx] at this
  exact this hr0

/-- At every isolated real node branch (acnode), `s₂` vanishes, is isolated, and has index
`-1`. -/
theorem secantOneForm_at_acnode {C : NodalPlaneCurve}
    (Q : GenericSecantFrame C (secantAvoidSet C))
    {s₂ : ContinuousOneForm C.Normalization}
    (hs₂_val : ∀ (y : C.Normalization) (L : C.LocalImmersion y),
      s₂.repr L.φ y = secantVal C Q y L)
    (hs₂_shift : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
        L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
          s₂.repr L.φ (L.φ.1.symm z) = secantVal C Q (L.φ.1.symm z) L')
    (i : C.BranchIdx) {pR : ℙ ℝ (Fin 3 → ℝ)}
    (hi_real : i.1.1 = Projectivization.embedReal pR)
    (hiso : pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F) :
    s₂.toSection (TauCeti.PunctureFilling.center C.branchMap i) = 0 ∧
    s₂.localIndex (TauCeti.PunctureFilling.center C.branchMap i) = -1 ∧
    ∀ᶠ x in 𝓝 (TauCeti.PunctureFilling.center C.branchMap i),
      s₂.toSection x = 0 → x = TauCeti.PunctureFilling.center C.branchMap i := by
  obtain ⟨L₀, f₀, c, hc_ne, _, _, hf₀_ev, hlt⟩ := secantVal_acnode_local Q i hi_real hiso
  have hzero : s₂.toSection (TauCeti.PunctureFilling.center C.branchMap i) = 0 := by
    rw [s₂.toSection_eq_zero_iff L₀.φ L₀.hy, hs₂_val _ L₀,
      secantVal_of_isolated C Q L₀ ⟨pR, hiso, by rw [C.resolve_center, hi_real]⟩]
  have hrepr_eq : ∀ᶠ z in 𝓝 (0 : ℂ), s₂.repr L₀.φ (L₀.φ.1.symm z) = f₀ z := by
    filter_upwards [L₀.eventually_shift, hs₂_shift _ L₀, hf₀_ev]
      with z ⟨L₀', hφ, hγ, _⟩ h1 h2
    rw [h1 L₀' hφ hγ, h2 L₀' hφ hγ]
  have hlt_s₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖s₂.repr L₀.φ (L₀.φ.1.symm z) - c * (conj z) ^ 1‖ < ‖c‖ * ‖z‖ ^ 1 := by
    filter_upwards [nhdsWithin_le_nhds hrepr_eq, hlt] with z hr hl
    simpa [hr] using hl
  have hind : s₂.localIndex (TauCeti.PunctureFilling.center C.branchMap i) = -1 := by
    simpa using localIndex_eq_neg_pow_of_eventually_lt s₂ L₀.φ L₀.hy L₀.hφy hc_ne
      (k := 1) le_rfl hlt_s₂
  have hisol : ∀ᶠ x in 𝓝 (TauCeti.PunctureFilling.center C.branchMap i),
      s₂.toSection x = 0 → x = TauCeti.PunctureFilling.center C.branchMap i := by
    refine isolated_zero_of_eventually_ne s₂ L₀ ?_
    filter_upwards [hlt_s₂] with z hz h0
    simp only [h0, zero_sub, norm_neg, pow_one, norm_mul, Complex.norm_conj] at hz
    exact lt_irrefl _ hz
  exact ⟨hzero, hind, hisol⟩

/-- At every non-real node branch, `s₂` does not vanish. -/
theorem secantOneForm_at_nonreal_node {C : NodalPlaneCurve}
    (hnonreal_secant : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F →
        Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) →
          hessianQuad C.FC v (Projectivization.complexCoordConj v) ≠ 0)
    (Q : GenericSecantFrame C (secantAvoidSet C))
    {s₂ : ContinuousOneForm C.Normalization}
    (hs₂_val : ∀ (y : C.Normalization) (L : C.LocalImmersion y),
      s₂.repr L.φ y = secantVal C Q y L)
    (i : C.BranchIdx)
    (hnr : i.1.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3))) :
    s₂.toSection (TauCeti.PunctureFilling.center C.branchMap i) ≠ 0 := by
  obtain ⟨L, hhess, _⟩ := C.exists_nodeBranchImmersion i
  rw [ne_eq, s₂.toSection_eq_zero_iff L.φ L.hy, hs₂_val _ L]
  have hres_nr : C.resolve (TauCeti.PunctureFilling.center C.branchMap i) ∉
      Set.range (Projectivization.embedReal (σ := Fin 3)) := by
    simpa [C.resolve_center] using hnr
  rw [secantVal_of_not_real C Q L hres_nr]
  let w := secantLift Q L.γ
  have hw0_ne : w 0 ≠ 0 := (secantLift_props Q L).2.1
  have hdamp_pos : 0 < acnodeDamping (acnodePts C Q) (w 0) :=
    lt_of_le_of_ne (acnodeDamping_nonneg _ _)
      (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L).mp
        fun ⟨pR, _, hres⟩ ↦ hres_nr ⟨pR, hres.symm⟩))
  have hw1_ne : w 0 1 ≠ 0 := by
    have hQw : Q.QC.1.mulVec (w 0) ≠ 0 := by rw [secantLift_mulVec_QC]; exact L.hγ0_ne
    refine Q.havoids_QC hw0_ne (hv' := hQw) (mem_secantAvoidSet.mpr (Or.inl ?_))
    have heq : Projectivization.mk ℂ (Q.QC.1.mulVec (w 0)) hQw = i.1.1 := by
      have : Q.QC.1.mulVec (w 0) = L.γ 0 := secantLift_mulVec_QC Q L.γ 0
      rw [← C.resolve_center i, ← L.hγ0_eq]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [this]⟩
    rw [heq]; exact i.1.2
  have hwedge_ne : wedge3 (w 0) (fun k ↦ conj (w 0 k)) ≠ 0 := by
    intro h0
    apply hres_nr
    rw [← L.hγ0_eq, mem_range_embedReal_secantLift_iff Q L.hγ0_ne,
      ← secantLift_apply Q L.γ 0]
    exact h0
  have hdet_γ_ne :
      det3C (L.γ 0) (Projectivization.complexCoordConj (L.γ 0)) (deriv L.γ 0) ≠ 0 := by
    intro hdet0
    have hli_vc : LinearIndependent ℂ ![L.γ 0, Projectivization.complexCoordConj (L.γ 0)] := by
      rw [← wedge3_ne_zero_iff_linearIndependent]
      intro h0; apply hnr
      rw [← C.resolve_center i, ← L.hγ0_eq, mem_range_embedReal_iff_wedge3_eq_zero L.hγ0_ne]
      exact h0
    obtain ⟨α, β, hdv⟩ := (det3C_eq_zero_iff_mem_span hli_vc).mp hdet0
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      rw [hβ0, zero_smul, add_zero] at hdv
      have hsum : ∑ j : Fin 2, (![α, -1] j) • (![L.γ 0, deriv L.γ 0] j) = 0 := by
        simp [Fin.sum_univ_two, hdv]
      exact neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa using Fintype.linearIndependent_iff.mp L.hγ_li ![α, -1] hsum 1)
    have hsing : IsSingularPoint C.FC (L.γ 0) := by
      rw [NodalPlaneCurve.FC_eq, ← _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF
        _ L.hγ0_ne, L.hγ0_eq, C.resolve_center]
      exact i.1.2
    have hbil_v : ∀ u : Fin 3 → ℂ, hessianBilin C.FC (L.γ 0) (L.γ 0) u = 0 := fun u ↦ by
      rw [hessianBilin_self_left C.hFC, eval_firstPolar]
      have h0 : ∑ k : Fin 3, u k * eval (L.γ 0) (pderiv k C.FC) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hsing.2 k, mul_zero]
      rw [h0, smul_zero]
    have hquad_exp : hessianQuad C.FC (L.γ 0)
        (α • L.γ 0 + β • Projectivization.complexCoordConj (L.γ 0)) =
        β ^ 2 * hessianQuad C.FC (L.γ 0) (Projectivization.complexCoordConj (L.γ 0)) := by
      have hexp : ∀ u₁ u₂ : Fin 3 → ℂ,
          hessianQuad C.FC (L.γ 0) (α • u₁ + β • u₂) =
            α ^ 2 * hessianQuad C.FC (L.γ 0) u₁ +
            2 * α * β * hessianBilin C.FC (L.γ 0) u₁ u₂ +
            β ^ 2 * hessianQuad C.FC (L.γ 0) u₂ := fun u₁ u₂ ↦ by
        simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        have hsym : ∑ j : Fin 3, ∑ k : Fin 3,
              u₂ j * u₁ k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) =
            ∑ j : Fin 3, ∑ k : Fin 3,
              u₁ j * u₂ k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pderiv_comm]; ring
        have h1 : ∑ j : Fin 3, ∑ k : Fin 3,
              (α * u₁ j + β * u₂ j) * (α * u₁ k + β * u₂ k) *
                eval (L.γ 0) (pderiv j (pderiv k C.FC)) =
            α ^ 2 * ∑ j : Fin 3, ∑ k : Fin 3,
                u₁ j * u₁ k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) +
            α * β * ∑ j : Fin 3, ∑ k : Fin 3,
                u₁ j * u₂ k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) +
            α * β * ∑ j : Fin 3, ∑ k : Fin 3,
                u₂ j * u₁ k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) +
            β ^ 2 * ∑ j : Fin 3, ∑ k : Fin 3,
                u₂ j * u₂ k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [h1, hsym]; ring
      rw [hexp, hessianQuad_def, hbil_v, hbil_v]; ring
    rw [hdv, hquad_exp] at hhess
    have hq0 := (mul_eq_zero.mp hhess).resolve_left (pow_ne_zero 2 hβ_ne)
    exact hnonreal_secant (L.γ 0) L.hγ0_ne (by rw [L.hγ0_eq, C.resolve_center]; exact i.1.2)
      (by rw [L.hγ0_eq, C.resolve_center]; exact hnr) hq0
  have hdet_w_ne : det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv w 0) ≠ 0 := by
    have hcw : (fun k ↦ conj (w 0 k)) =
        Q.QC⁻¹.1.mulVec (Projectivization.complexCoordConj (L.γ 0)) := by
      dsimp only [w]
      rw [secantLift_conj Q L.γ 0, secantLift_apply]
      rfl
    rw [hcw,
      show deriv w 0 = Q.QC⁻¹.1.mulVec (deriv L.γ 0) from secantLift_deriv_eq Q L.hγ_anal,
      show w 0 = Q.QC⁻¹.1.mulVec (L.γ 0) from secantLift_apply Q L.γ 0, det3C_mulVec_eq]
    have hdet_inv : Q.QC⁻¹.1.det ≠ 0 := by
      have h1 : Q.QC⁻¹.1.det * Q.QC.1.det = 1 := by
        rw [← Matrix.det_mul, show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.det_one]
      exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    exact mul_ne_zero hdet_inv hdet_γ_ne
  rw [secantRaw_eq, secantRatio_eq]
  simp only [LinearMap.proj_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hdamp_pos.ne')
    (mul_ne_zero ((map_ne_zero _).mpr hw1_ne)
      (div_ne_zero
        (mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
          hdet_w_ne)
        (Complex.ofReal_ne_zero.mpr (div_pos (normSq3_pos hwedge_ne) (by norm_num)).ne')))

/-- At every real hyperbolic node branch (crunode), `s₂` does not vanish. -/
theorem secantOneForm_at_crunode {C : NodalPlaneCurve}
    (hnode_uninflected : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      IsSingularPoint C.F v → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0)
    (Q : GenericSecantFrame C (secantAvoidSet C))
    {s₂ : ContinuousOneForm C.Normalization}
    (hs₂_val : ∀ (y : C.Normalization) (L : C.LocalImmersion y),
      s₂.repr L.φ y = secantVal C Q y L)
    (i : C.BranchIdx) {pR : ℙ ℝ (Fin 3 → ℝ)}
    (hi_real : i.1.1 = Projectivization.embedReal pR)
    (hniso : pR ∉ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F) :
    s₂.toSection (TauCeti.PunctureFilling.center C.branchMap i) ≠ 0 := by
  obtain ⟨L, hhess, hreal_br⟩ := C.exists_nodeBranchImmersion i
  have hconj := (hreal_br pR hi_real).2 hniso
  have hdet_γ_ne : det3C (L.γ 0) (deriv L.γ 0) (deriv (deriv L.γ) 0) ≠ 0 :=
    C.crunode_wronskian_ne_zero L hhess hconj hnode_uninflected
  rw [ne_eq, s₂.toSection_eq_zero_iff L.φ L.hy, hs₂_val _ L]
  have hreal_y : C.resolve (TauCeti.PunctureFilling.center C.branchMap i) ∈
      Set.range (Projectivization.embedReal (σ := Fin 3)) :=
    ⟨pR, by rw [C.resolve_center, hi_real]⟩
  have hniso_y : ¬ ∃ pR' ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
      C.resolve (TauCeti.PunctureFilling.center C.branchMap i) =
        Projectivization.embedReal pR' := by
    rintro ⟨pR', hpR', hres⟩
    rw [C.resolve_center, hi_real] at hres
    exact hniso (Projectivization.embedReal_injective hres ▸ hpR')
  rw [secantVal_of_real_not_isolated C Q L hreal_y hniso_y]
  let w := secantLift Q L.γ
  obtain ⟨hw_an, hw0_ne, _, hw_li⟩ := secantLift_props Q L
  have hdamp_pos : 0 < acnodeDamping (acnodePts C Q) (w 0) :=
    lt_of_le_of_ne (acnodeDamping_nonneg _ _)
      (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L).mp hniso_y))
  have hw_conj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, w (conj z) k = conj (w z k) := by
    filter_upwards [hconj] with z hz k
    have h1 := congr_fun (secantLift_conj Q L.γ z) k
    dsimp only [w]
    rw [h1, secantLift_apply, secantLift_apply]
    congr 1; ext j; exact hz j
  obtain ⟨H, _, hH0, hH_match, _⟩ :=
    real_analytic_secantRaw_expansion (LinearMap.proj 1) hw_an hw0_ne hw_li hw_conj
  rw [(hH_match.self_of_nhds).2 (by simp), hH0]
  simp only [LinearMap.proj_apply]
  have hw1_ne : w 0 1 ≠ 0 := by
    have hQw : Q.QC.1.mulVec (w 0) ≠ 0 := by rw [secantLift_mulVec_QC]; exact L.hγ0_ne
    refine Q.havoids_QC hw0_ne (hv' := hQw) (mem_secantAvoidSet.mpr (Or.inl ?_))
    have heq : Projectivization.mk ℂ (Q.QC.1.mulVec (w 0)) hQw = i.1.1 := by
      have : Q.QC.1.mulVec (w 0) = L.γ 0 := secantLift_mulVec_QC Q L.γ 0
      rw [← C.resolve_center i, ← L.hγ0_eq]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [this]⟩
    rw [heq]; exact i.1.2
  have hdet_w_ne : det3C (w 0) (deriv w 0) (deriv (deriv w) 0) ≠ 0 := by
    rw [secantLift_deriv_eq Q L.hγ_anal, secantLift_deriv2_eq Q L.hγ_anal,
      show w 0 = Q.QC⁻¹.1.mulVec (L.γ 0) from secantLift_apply Q L.γ 0, det3C_mulVec_eq]
    have hdet_inv : Q.QC⁻¹.1.det ≠ 0 := by
      have h1 : Q.QC⁻¹.1.det * Q.QC.1.det = 1 := by
        rw [← Matrix.det_mul, show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.det_one]
      exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    exact mul_ne_zero hdet_inv hdet_γ_ne
  have hden_ne : (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (normSq3_pos ((wedge3_ne_zero_iff_linearIndependent _ _).mpr hw_li)).ne'
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hdamp_pos.ne')
    (mul_ne_zero ((map_ne_zero _).mpr hw1_ne)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hdet_w_ne) hden_ne))

/-- At every smooth point `y = incl q` on `L₀ = {X₁ = 0}` (i.e., `secantLift Q L.γ 0 1 = 0`),
`s₂` vanishes, is isolated, and has index `-1`. -/
theorem secantOneForm_at_L0 {C : NodalPlaneCurve}
    (Q : GenericSecantFrame C (secantAvoidSet C))
    {s₂ : ContinuousOneForm C.Normalization}
    (hs₂_shift : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
        L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
          s₂.repr L.φ (L.φ.1.symm z) = secantVal C Q (L.φ.1.symm z) L')
    (q : C.SmoothLocus) (L_in : C.LocalImmersion (TauCeti.PunctureFilling.incl C.branchMap q))
    (hw1_zero : secantLift Q L_in.γ 0 1 = 0) :
    s₂.toSection (TauCeti.PunctureFilling.incl C.branchMap q) = 0 ∧
    s₂.localIndex (TauCeti.PunctureFilling.incl C.branchMap q) = -1 ∧
    ∀ᶠ x in 𝓝 (TauCeti.PunctureFilling.incl C.branchMap q),
      s₂.toSection x = 0 → x = TauCeti.PunctureFilling.incl C.branchMap q := by
  let y₀ : C.Normalization := TauCeti.PunctureFilling.incl C.branchMap q
  have hF₂C_map : Q.F₂C = MvPolynomial.map (algebraMap ℝ ℂ) Q.F₂ := by
    rw [Q.F₂C_eq, Q.hF₂_eq, NodalPlaneCurve.FC_eq, map_transformPoly, Q.QC_val]
  have hL0_jet : ∀ (L : C.LocalImmersion y₀),
      secantLift Q L.γ 0 1 = 0 ∧ deriv (secantLift Q L.γ) 0 1 ≠ 0 := fun L ↦ by
    obtain ⟨lam, _, _, _, _, hw, _, _⟩ := immersion_jet_change Q L_in L
    have hw1 : secantLift Q L.γ 0 1 = 0 := by simp [hw, hw1_zero]
    refine ⟨hw1, fun hdw1 ↦ ?_⟩
    obtain ⟨hw_an, hw0_ne, hF₂_ev, hw_li⟩ := secantLift_props Q L
    have hw0_0_ne : secantLift Q L.γ 0 0 ≠ 0 := by
      intro hw0_0
      have hw0_2_ne : secantLift Q L.γ 0 2 ≠ 0 := fun hw0_2 ↦ hw0_ne (funext fun k ↦ by
        fin_cases k <;> assumption)
      have hsc : secantLift Q L.γ 0 = secantLift Q L.γ 0 2 • ![0, 0, 1] := by
        ext k; fin_cases k <;> simp [hw0_0, hw1]
      have hF0 := hF₂_ev.self_of_nhds
      rw [hsc, isHomogeneous_eval_smul Q.F₂C_isHomogeneous] at hF0
      have hev := (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hw0_2_ne)
      have hvec : (![0, 0, 1] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 0, 1] := by
        ext k; fin_cases k <;> simp
      rw [hvec, hF₂C_map, eval_map_ofReal_comp] at hev
      exact Q.h001 (Complex.ofReal_eq_zero.mp hev)
    let y_coord : ℂ := secantLift Q L.γ 0 2 / secantLift Q L.γ 0 0
    have hsc : secantLift Q L.γ 0 = secantLift Q L.γ 0 0 • ![1, 0, y_coord] := by
      ext k; fin_cases k <;> simp [y_coord, hw1, mul_div_cancel₀ _ hw0_0_ne]
    have hF0 : eval ![1, 0, y_coord] Q.F₂C = 0 := by
      have h := hF₂_ev.self_of_nhds
      rw [hsc, isHomogeneous_eval_smul Q.F₂C_isHomogeneous] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hw0_0_ne)
    have h1 := (curve_deriv_identities hw_an hF₂_ev).1
    have hEuler : eval (secantLift Q L.γ 0) (firstPolar (secantLift Q L.γ 0) Q.F₂C) = 0 := by
      rw [eval_firstPolar_self Q.F₂C_isHomogeneous, hF₂_ev.self_of_nhds, smul_zero]
    have hdet2 : secantLift Q L.γ 0 0 * deriv (secantLift Q L.γ) 0 2 -
        secantLift Q L.γ 0 2 * deriv (secantLift Q L.γ) 0 0 ≠ 0 := by
      intro h0
      have hw_ne := (wedge3_ne_zero_iff_linearIndependent _ _).mpr hw_li
      apply hw_ne; ext k; fin_cases k
      · simp [wedge3_eq, hw1, hdw1]
      · simp [wedge3_eq]; linear_combination -h0
      · simp [wedge3_eq, hw1, hdw1]
    have he0 : secantLift Q L.γ 0 0 * eval (secantLift Q L.γ 0) (pderiv 0 Q.F₂C) +
        secantLift Q L.γ 0 2 * eval (secantLift Q L.γ 0) (pderiv 2 Q.F₂C) = 0 := by
      simpa [eval_firstPolar, Fin.sum_univ_three, hw1] using hEuler
    have he1 : deriv (secantLift Q L.γ) 0 0 * eval (secantLift Q L.γ 0) (pderiv 0 Q.F₂C) +
        deriv (secantLift Q L.γ) 0 2 * eval (secantLift Q L.γ 0) (pderiv 2 Q.F₂C) = 0 := by
      simpa [eval_firstPolar, Fin.sum_univ_three, hdw1] using h1
    have hp2_0 : eval (secantLift Q L.γ 0) (pderiv 2 Q.F₂C) = 0 := by
      have hcomb : (secantLift Q L.γ 0 0 * deriv (secantLift Q L.γ) 0 2 -
          secantLift Q L.γ 0 2 * deriv (secantLift Q L.γ) 0 0) *
          eval (secantLift Q L.γ 0) (pderiv 2 Q.F₂C) = 0 := by
        linear_combination secantLift Q L.γ 0 0 * he1 - deriv (secantLift Q L.γ) 0 0 * he0
      exact (mul_eq_zero.mp hcomb).resolve_left hdet2
    rw [hsc, isHomogeneous_eval_smul Q.F₂C_isHomogeneous.pderiv] at hp2_0
    have hp2_1 := (mul_eq_zero.mp hp2_0).resolve_left (pow_ne_zero _ hw0_0_ne)
    rw [hF₂C_map] at hF0 hp2_1
    exact Q.hL0_simple y_coord hF0 hp2_1
  have hconcl_of_factor : ∀ (L : C.LocalImmersion y₀) (P : ℂ → ℂ),
      ContinuousAt P 0 → P 0 ≠ 0 →
      (∀ᶠ z in 𝓝 (0 : ℂ),
        s₂.repr L.φ (L.φ.1.symm z) = conj (secantLift Q L.γ z 1) * P z) →
      s₂.toSection y₀ = 0 ∧ s₂.localIndex y₀ = -1 ∧
        ∀ᶠ x in 𝓝 y₀, s₂.toSection x = 0 → x = y₀ := fun L P hP_cont hP0 hev ↦ by
    obtain ⟨hw1, hdw1⟩ := hL0_jet L
    have hw_an := secantLift_analyticAt Q L.hγ_anal
    have hw1_0 : s₂.repr L.φ y₀ = 0 := by
      have h0 := hev.self_of_nhds
      have hpt0 : L.φ.1.symm 0 = y₀ := by rw [← L.hφy, L.φ.1.left_inv L.hy]
      rw [hpt0, hw1, map_zero, zero_mul] at h0
      exact h0
    have hzero : s₂.toSection y₀ = 0 := (s₂.toSection_eq_zero_iff L.φ L.hy).mpr hw1_0
    let q₁ : ℂ → ℂ := dslope (fun z ↦ secantLift Q L.γ z 1) 0
    have hq₁_cont : ContinuousAt q₁ 0 :=
      ((hw_an 1).dslope 0).continuousAt
    have hq₁_0 : q₁ 0 = deriv (secantLift Q L.γ) 0 1 := by
      simp [q₁, dslope_same, deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) 1]
    let g : ℂ → ℂ := fun z ↦ conj (q₁ z) * P z
    have hg_cont : ContinuousAt g 0 :=
      (Complex.continuous_conj.continuousAt.comp hq₁_cont).mul hP_cont
    let c : ℂ := conj (deriv (secantLift Q L.γ) 0 1) * P 0
    have hg0 : g 0 = c := by simp [g, hq₁_0, c]
    have hc_ne : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hdw1) hP0
    have hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        ‖s₂.repr L.φ (L.φ.1.symm z) - c * (conj z) ^ 1‖ < ‖c‖ * ‖z‖ ^ 1 := by
      have hclose : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z - c‖ < ‖c‖ := by
        obtain ⟨δ, hδ, hb⟩ :=
          Metric.continuousAt_iff.mp hg_cont ‖c‖ (norm_pos_iff.mpr hc_ne)
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
        simpa [dist_eq_norm, hg0] using hb hz
      filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hclose, self_mem_nhdsWithin]
        with z hrep hcl hz_ne
      have hwz : secantLift Q L.γ z 1 = z * q₁ z := by
        have h1 := (sub_smul_dslope (fun u ↦ secantLift Q L.γ u 1) 0 z).symm
        simpa [q₁, hw1, smul_eq_mul] using h1
      rw [hrep, hwz, map_mul, pow_one, pow_one]
      have hrew : conj z * conj (q₁ z) * P z - c * conj z = (g z - c) * conj z := by
        simp only [g]; ring
      rw [hrew, norm_mul, Complex.norm_conj]
      exact mul_lt_mul_of_pos_right hcl (norm_pos_iff.mpr hz_ne)
    have hind : s₂.localIndex y₀ = -1 := by
      simpa using localIndex_eq_neg_pow_of_eventually_lt s₂ L.φ L.hy L.hφy hc_ne
        (k := 1) le_rfl hlt
    have hisol : ∀ᶠ x in 𝓝 y₀, s₂.toSection x = 0 → x = y₀ := by
      refine isolated_zero_of_eventually_ne s₂ L ?_
      filter_upwards [hlt] with z hz h0
      simp only [h0, zero_sub, norm_neg, pow_one, norm_mul, Complex.norm_conj] at hz
      exact lt_irrefl _ hz
    exact ⟨hzero, hind, hisol⟩
  by_cases hnr : q.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3))
  · let w := secantLift Q L_in.γ
    obtain ⟨hw_an, hw0_ne, _, _⟩ := secantLift_props Q L_in
    obtain ⟨hw1, hdw1⟩ := hL0_jet L_in
    have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z :=
      Filter.eventually_all.mpr fun k ↦ (hw_an k).eventually_analyticAt
    have hdw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv w z k) 0 := fun k ↦
      ((hw_an k).deriv).congr (hw_all.mono fun z hz ↦
        (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
    have hwedge0_ne : wedge3 (w 0) (fun k ↦ conj (w 0 k)) ≠ 0 := by
      intro h0; apply hnr
      rw [← C.resolve_incl q, ← L_in.hγ0_eq, mem_range_embedReal_secantLift_iff Q L_in.hγ0_ne,
        ← secantLift_apply Q L_in.γ 0]
      exact h0
    let P : ℂ → ℂ := fun z ↦
      (acnodeDamping (acnodePts C Q) (w z) : ℂ) *
        ((1 / (2 * Complex.I)) * det3C (w z) (fun k ↦ conj (w z k)) (deriv w z) /
          ((normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) / 4 : ℝ) : ℂ))
    have hwedge_cont : ∀ k : Fin 3,
        ContinuousAt (fun z ↦ wedge3 (w z) (fun j ↦ conj (w z j)) k) 0 := fun k ↦ by
      have heq : (fun z ↦ wedge3 (w z) (fun j ↦ conj (w z j)) k) =
          fun z ↦ match k with
            | 0 => w z 1 * conj (w z 2) - w z 2 * conj (w z 1)
            | 1 => w z 2 * conj (w z 0) - w z 0 * conj (w z 2)
            | 2 => w z 0 * conj (w z 1) - w z 1 * conj (w z 0) := by
        ext z; fin_cases k <;> simp [wedge3_eq]
      rw [heq]; fin_cases k
      · exact ((hw_an 1).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
          (hw_an 2).continuousAt)).sub ((hw_an 2).continuousAt.mul
          (Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt))
      · exact ((hw_an 2).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
          (hw_an 0).continuousAt)).sub ((hw_an 0).continuousAt.mul
          (Complex.continuous_conj.continuousAt.comp (hw_an 2).continuousAt))
      · exact ((hw_an 0).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
          (hw_an 1).continuousAt)).sub ((hw_an 1).continuousAt.mul
          (Complex.continuous_conj.continuousAt.comp (hw_an 0).continuousAt))
    have hden0_ne : ((normSq3 (wedge3 (w 0) (fun j ↦ conj (w 0 j))) / 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (normSq3_pos hwedge0_ne) (by norm_num)).ne'
    have hdet_cont : ContinuousAt
        (fun z ↦ det3C (w z) (fun j ↦ conj (w z j)) (deriv w z)) 0 := by
      simp only [det3C_eq]
      have hcw : ∀ k : Fin 3, ContinuousAt (fun z ↦ conj (w z k)) 0 :=
        fun k ↦ Complex.continuous_conj.continuousAt.comp (hw_an k).continuousAt
      exact ((((hw_an 0).continuousAt.mul
        (((hcw 1).mul (hdw_an 2).continuousAt).sub ((hcw 2).mul (hdw_an 1).continuousAt))).sub
        ((hw_an 1).continuousAt.mul
          (((hcw 0).mul (hdw_an 2).continuousAt).sub ((hcw 2).mul (hdw_an 0).continuousAt)))).add
        ((hw_an 2).continuousAt.mul
          (((hcw 0).mul (hdw_an 1).continuousAt).sub ((hcw 1).mul (hdw_an 0).continuousAt))))
    have hP_cont : ContinuousAt P 0 :=
      (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_acnodeDamping (acnodePts C Q) (acnodePts_ne_zero C Q)
          (fun k ↦ (hw_an k).continuousAt) hw0_ne)).mul
        ((continuousAt_const.mul hdet_cont).div
          (Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_normSq3 hwedge_cont).div_const 4)) hden0_ne)
    have hdet0_ne : det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv w 0) ≠ 0 := by
      have h1 : det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv w 0) =
          deriv w 0 1 * (w 0 2 * conj (w 0 0) - w 0 0 * conj (w 0 2)) := by
        dsimp only [w]
        simp only [det3C_eq, hw1, map_zero]; ring
      rw [h1]
      have hminor_ne : w 0 2 * conj (w 0 0) - w 0 0 * conj (w 0 2) ≠ 0 := by
        intro h0; apply hwedge0_ne; ext k; fin_cases k
        · simp [w, wedge3_eq, hw1]
        · simpa [wedge3_eq] using h0
        · simp [w, wedge3_eq, hw1]
      exact mul_ne_zero hdw1 hminor_ne
    have hdamp0_pos : 0 < acnodeDamping (acnodePts C Q) (w 0) :=
      lt_of_le_of_ne (acnodeDamping_nonneg _ _)
        (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L_in).mp
          fun ⟨pR, _, hres⟩ ↦ hnr ⟨pR, by rw [← C.resolve_incl q, hres]⟩))
    have hP0_ne : P 0 ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hdamp0_pos.ne')
        (div_ne_zero (mul_ne_zero
          (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
          hdet0_ne) hden0_ne)
    have hwedge_ev : ∀ᶠ z in 𝓝 (0 : ℂ), wedge3 (w z) (fun j ↦ conj (w z j)) ≠ 0 := by
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, wedge3 (w 0) (fun j ↦ conj (w 0 j)) k ≠ 0 := by
        by_contra hall; push Not at hall; exact hwedge0_ne (funext hall)
      filter_upwards [(hwedge_cont k).eventually_ne hk] with z hz h0
      exact hz (by simp [h0])
    refine hconcl_of_factor L_in P hP_cont hP0_ne ?_
    filter_upwards [L_in.eventually_shift, hs₂_shift y₀ L_in, L_in.hγ_ev, hw_all, hwedge_ev]
      with z ⟨L', hφ, hγ, _⟩ hrep ⟨_, hγz_ne, hres_z⟩ hwa hwz
    rw [hrep L' hφ hγ]
    have hnr_z : C.resolve (L_in.φ.1.symm z) ∉
        Set.range (Projectivization.embedReal (σ := Fin 3)) := by
      rw [hres_z, mem_range_embedReal_secantLift_iff Q hγz_ne, ← secantLift_apply Q L_in.γ z]
      exact hwz
    have h0 : secantLift Q L'.γ 0 = w z := by simp [w, secantLift_apply, hγ]
    have hd : deriv (secantLift Q L'.γ) 0 = deriv w z := by
      have hfn : secantLift Q L'.γ = fun t ↦ w (z + t) := by
        ext t k; simp [w, secantLift_apply, hγ]
      rw [hfn]; ext k
      have hcomp : ∀ j : Fin 3, HasDerivAt (fun t ↦ w (z + t) j)
          (deriv (fun u ↦ w u j) z) 0 := fun j ↦ by
        have hd0 : HasDerivAt (fun u ↦ w u j) (deriv (fun u ↦ w u j) z) (z + (0 : ℂ)) := by
          rw [add_zero]; exact (hwa j).differentiableAt.hasDerivAt
        simpa [Function.comp_def, mul_one] using
          HasDerivAt.comp (0 : ℂ) hd0 ((hasDerivAt_id (0 : ℂ)).const_add z)
      rw [deriv_pi_apply (fun j ↦ (hcomp j).differentiableAt) k, (hcomp k).deriv,
        deriv_pi_apply (fun j ↦ (hwa j).differentiableAt) k]
    rw [secantVal_of_not_real C Q L' hnr_z, h0, hd, secantRaw_eq, secantRatio_eq]
    dsimp only [P, w]
    simp only [LinearMap.proj_apply]
    ring
  · push Not at hnr
    obtain ⟨pR, hpR⟩ := hnr
    obtain ⟨L₀, hconj₀⟩ := C.exists_realLocalImmersion_smooth hpR.symm
    let w := secantLift Q L₀.γ
    obtain ⟨hw_an, hw0_ne, _, hw_li⟩ := secantLift_props Q L₀
    obtain ⟨hw1, _⟩ := hL0_jet L₀
    have hniso_y : ¬ ∃ pR' ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
        C.resolve y₀ = Projectivization.embedReal pR' := by
      rintro ⟨pR', hpR', hres⟩
      rw [C.resolve_incl] at hres
      induction pR' using Projectivization.ind with | h v hv =>
      exact q.2.2 (hres ▸
        _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
          C.hF hv ((_root_.AlgebraicGeometry.mem_isolatedRealNodeSet_mk C.hF v hv).mp hpR').1)
    obtain ⟨H, hH_cont, hH0, hf₀_ev, _⟩ :=
      secantVal_realSymmetric_local Q L₀ hconj₀ hniso_y
    have hpR_not_flex : pR ∉ _root_.AlgebraicGeometry.realFlexSet C.F := by
      intro hfl
      have hQw : Q.QC.1.mulVec (w 0) ≠ 0 := by rw [secantLift_mulVec_QC]; exact L₀.hγ0_ne
      have hmem : Projectivization.mk ℂ (Q.QC.1.mulVec (w 0)) hQw ∈ secantAvoidSet C := by
        rw [mem_secantAvoidSet]
        right
        refine ⟨pR, hfl, ?_⟩
        rw [hpR, ← C.resolve_incl q, ← L₀.hγ0_eq]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by
          simp [w, secantLift_mulVec_QC]⟩
      exact Q.havoids_QC hw0_ne (hv' := hQw) hmem hw1
    have hdet_ne : det3C (w 0) (deriv w 0) (deriv (deriv w) 0) ≠ 0 := by
      intro hdet0
      have hdet_γ : det3C (L₀.γ 0) (deriv L₀.γ 0) (deriv (deriv L₀.γ) 0) = 0 := by
        rw [secantLift_deriv_eq Q L₀.hγ_anal, secantLift_deriv2_eq Q L₀.hγ_anal,
          show w 0 = Q.QC⁻¹.1.mulVec (L₀.γ 0) from secantLift_apply Q L₀.γ 0,
          det3C_mulVec_eq] at hdet0
        have hdet_inv : Q.QC⁻¹.1.det ≠ 0 := by
          have h1 : Q.QC⁻¹.1.det * Q.QC.1.det = 1 := by
            rw [← Matrix.det_mul, show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.det_one]
          exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
        exact (mul_eq_zero.mp hdet0).resolve_left hdet_inv
      obtain ⟨α, β, hγ2⟩ := (det3C_eq_zero_iff_mem_span L₀.hγ_li).mp hdet_γ
      have hzero_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (L₀.γ z) C.FC = 0 := by
        filter_upwards [L₀.hγ_ev] with z ⟨_, hne, hres⟩
        exact (C.mem_complexCurveSet_mk (L₀.γ z) hne).mp
          (hres ▸ C.resolve_mem_complexCurveSet _)
      have ⟨h1, h2, _⟩ := curve_deriv_identities L₀.hγ_anal hzero_ev
      have hF0 : eval (L₀.γ 0) C.FC = 0 := hzero_ev.self_of_nhds
      have hp0 : eval (L₀.γ 0) (firstPolar (L₀.γ 0) C.FC) = 0 := by
        rw [eval_firstPolar_self C.hFC, hF0, smul_zero]
      have hp2 : eval (L₀.γ 0) (firstPolar (deriv (deriv L₀.γ) 0) C.FC) = 0 := by
        rw [hγ2]
        simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [show ∑ i : Fin 3, L₀.γ 0 i * eval (L₀.γ 0) (pderiv i C.FC) = 0 by
              simpa [eval_firstPolar] using hp0,
          show ∑ i : Fin 3, deriv L₀.γ 0 i * eval (L₀.γ 0) (pderiv i C.FC) = 0 by
              simpa [eval_firstPolar] using h1,
          mul_zero, mul_zero, add_zero]
      have hhess0 : hessianQuad C.FC (L₀.γ 0) (deriv L₀.γ 0) = 0 := by
        linear_combination h2 - hp2
      let vR : Fin 3 → ℝ := fun k ↦ (L₀.γ 0 k).re
      let wR : Fin 3 → ℝ := fun k ↦ (deriv L₀.γ 0 k).re
      have hv_eq : Complex.ofRealHom ∘ vR = L₀.γ 0 := funext fun k ↦ by
        have hre := (real_val_and_deriv_of_conj_symm (L₀.hγ_anal k).differentiableAt
          (hconj₀.mono fun z hz ↦ hz k)).1
        exact Complex.ext rfl (by simp [vR, hre])
      have hw_eq : Complex.ofRealHom ∘ wR = deriv L₀.γ 0 := funext fun k ↦ by
        have hre := (real_val_and_deriv_of_conj_symm (L₀.hγ_anal k).differentiableAt
          (hconj₀.mono fun z hz ↦ hz k)).2
        rw [← deriv_pi_apply (fun j ↦ (L₀.hγ_anal j).differentiableAt) k] at hre
        exact Complex.ext rfl (by simp [wR, hre])
      have hvR_ne : vR ≠ 0 := fun h0 ↦ L₀.hγ0_ne (by rw [← hv_eq, h0]; ext k; simp)
      have hliR : LinearIndependent ℝ ![vR, wR] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hgC :
            ∑ i : Fin 2, ((g i : ℝ) : ℂ) • (![L₀.γ 0, deriv L₀.γ 0] i) = 0 := by
          ext k
          have hk := congr_fun hg k
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hv_eq, ← hw_eq,
            Function.comp_apply, Complex.ofRealHom_eq_coe] at hk ⊢
          exact_mod_cast hk
        intro i
        exact Complex.ofReal_eq_zero.mp (Fintype.linearIndependent_iff.mp L₀.hγ_li _ hgC i)
      have hpR_eq : pR = Projectivization.mk ℝ vR hvR_ne := by
        apply Projectivization.embedReal_injective
        rw [hpR, ← C.resolve_incl q, ← L₀.hγ0_eq, Projectivization.embedReal_mk]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [hv_eq]⟩
      apply hpR_not_flex
      rw [hpR_eq, _root_.AlgebraicGeometry.mem_realFlexSet_mk C.hF vR hvR_ne]
      have hcoe : (algebraMap ℝ ℂ : ℝ →+* ℂ) = Complex.ofRealHom := rfl
      refine ⟨Complex.ofReal_eq_zero.mp (by
          rw [← eval_map_ofReal_comp, ← NodalPlaneCurve.FC_eq, hv_eq]; exact hF0),
        fun hs ↦ q.2.2 (by
          rw [← hpR, hpR_eq]
          exact _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
            C.hF hvR_ne hs),
        wR, hliR,
        Complex.ofReal_eq_zero.mp (by
          rw [← eval_map_ofReal_comp, map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv_eq,
            hw_eq]
          exact h1),
        Complex.ofReal_eq_zero.mp (by
          rw [hessianQuad_def, hessianBilin_def, ← eval_map_ofReal_comp, map_firstPolar,
            map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv_eq, hw_eq]
          exact hhess0)⟩
    have hH0_ne : H 0 ≠ 0 := by
      rw [hH0]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hdet_ne)
        (Complex.ofReal_ne_zero.mpr
          (normSq3_pos ((wedge3_ne_zero_iff_linearIndependent _ _).mpr hw_li)).ne')
    have hdamp0_pos : 0 < acnodeDamping (acnodePts C Q) (w 0) :=
      lt_of_le_of_ne (acnodeDamping_nonneg _ _)
        (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L₀).mp hniso_y))
    let P : ℂ → ℂ := fun z ↦ (acnodeDamping (acnodePts C Q) (w z) : ℂ) * H z
    have hP_cont : ContinuousAt P 0 :=
      (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_acnodeDamping (acnodePts C Q) (acnodePts_ne_zero C Q)
          (fun k ↦ (hw_an k).continuousAt) hw0_ne)).mul hH_cont
    have hP0_ne : P 0 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hdamp0_pos.ne') hH0_ne
    refine hconcl_of_factor L₀ P hP_cont hP0_ne ?_
    filter_upwards [L₀.eventually_shift, hs₂_shift y₀ L₀, hf₀_ev]
      with z ⟨L', hφ, hγ, _⟩ hrep hval
    rw [hrep L' hφ hγ, hval L' hφ hγ]
    simp only [P, w]; ring

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
