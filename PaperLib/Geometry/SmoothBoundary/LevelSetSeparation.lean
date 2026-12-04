module

public import PaperLib.Geometry.SmoothBoundary.C1DomainCharts

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jordan–Brouwer Separation for Bounded `C¹` Regular Level Hypersurfaces

This module proves, under standard Lean axioms, the elementary Lima (1988) Jordan–Brouwer
separation theorem for compact connected `C¹` regular level hypersurfaces `S ⊆ {x | ρ x = t}`
in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), together with `C¹` defining-domain regularity:

1. **Enclosed region (`SmoothBoundary.levelSetEnclosed`)**: union of all bounded connected
   components of `Sᶜ`.
2. **Separation & regularity (`SmoothBoundary.isC1DefiningDomain_levelSetEnclosed`,
   `SmoothBoundary.frontier_levelSetEnclosed`, `SmoothBoundary.isConnected_levelSetEnclosed`,
   `SmoothBoundary.levelSetEnclosed_normal_eq_pm`)**: `Sᶜ` has exactly two connected components,
   one unbounded and one bounded (`levelSetEnclosed S`), with `frontier (levelSetEnclosed S) = S`,
   `IsC1DefiningDomain n (levelSetEnclosed S)`, outward unit normal `±‖∇ρ‖⁻¹ • ∇ρ`
   (constant global sign on `S`), and an interior critical point `x₀ ∈ levelSetEnclosed S`
   with `∇ρ x₀ = 0`.

## Main declarations

* `SmoothBoundary.levelSetEnclosed`, `SmoothBoundary.levelSetEnclosed_def`
* `SmoothBoundary.isOpen_levelSetEnclosed`, `SmoothBoundary.isBounded_levelSetEnclosed`
* `SmoothBoundary.isConnected_levelSetEnclosed`, `SmoothBoundary.frontier_levelSetEnclosed`
* `SmoothBoundary.closure_levelSetEnclosed`, `SmoothBoundary.isC1DefiningDomain_levelSetEnclosed`
* `SmoothBoundary.levelSetEnclosed_normal_eq_pm`,
  `SmoothBoundary.exists_levelSetEnclosed_mem_extremum`
* `SmoothBoundary.levelSetEnclosed_eq_of_bounded_component`
* `SmoothBoundary.levelSetEnclosed_empty`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace SmoothBoundary

open TauCeti

section Definitions

variable {n : ℕ}

/-- The union of all bounded connected components of `Sᶜ` in `EuclideanSpace ℝ (Fin n)`. When
`S` is a compact connected `C¹` regular level hypersurface (`n ≥ 2`), this is the unique bounded
connected component `enc(S)` of `Sᶜ`. -/
def levelSetEnclosed (S : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

theorem levelSetEnclosed_def (S : Set (EuclideanSpace ℝ (Fin n))) :
    levelSetEnclosed S =
      {x | x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)} := by
  rw [levelSetEnclosed]

/-- Negative/empty witness: in dimension `n ≥ 1`, `levelSetEnclosed ∅ = ∅` since `ℝⁿ` is
unbounded. -/
@[simp]
theorem levelSetEnclosed_empty (hn : 1 ≤ n) :
    levelSetEnclosed (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  rw [levelSetEnclosed_def]
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, not_false_eq_true, compl_empty,
    connectedComponentIn_univ, true_and, iff_false]
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let v : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hv : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (by simp)
  have hnorm : ‖v‖ = max R 0 + 1 := by
    simp [v, norm_smul, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)]
  linarith [le_max_left R 0]

end Definitions

section Helpers

variable {n : ℕ}

private theorem norm_inv_smul_self' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

private theorem affineIsometryEquiv_eq_add' {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) : e x = e.linearIsometryEquiv x + e 0 := by
  have h := e.toAffineEquiv.toAffineMap.map_vadd (0 : P) x
  simp only [vadd_eq_add, add_zero] at h
  exact h

private theorem affineIsometryEquiv_hasFDerivAt' {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add' e y
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
    (e 0)

private theorem affineIsometryEquiv_contDiff' {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ ∞ e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add' e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private theorem normalGraphEmbedding_eq' {V : Type*} (g : V → ℝ) (y : V) :
    normalGraphEmbedding g y = WithLp.toLp 2 (g y, y) :=
  WithLp.ofLp_injective 2
    (Prod.ext (normalGraphEmbedding_fst g y) (normalGraphEmbedding_snd g y))

private theorem continuous_normalGraphEmbedding' {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) :
    Continuous (normalGraphEmbedding g) := by
  have h : normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
    funext (normalGraphEmbedding_eq' g)
  rw [h]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

private theorem isConnected_compl_closedBall' (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsConnected (Metric.closedBall x₀ R)ᶜ := by
  by_cases hR : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR, compl_empty]; exact isConnected_univ
  · push Not at hR
    have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n)
    let f : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ x₀ + p.2 • (p.1 - x₀)
    have hf_cont : Continuous f :=
      continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
    have himg : f '' (Metric.sphere x₀ 1 ×ˢ Ioi R) = (Metric.closedBall x₀ R)ᶜ := by
      ext y; constructor
      · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        have hu1 : ‖u - x₀‖ = 1 := by simpa only [Metric.mem_sphere, dist_eq_norm] using hu
        rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm,
          show f (u, t) - x₀ = t • (u - x₀) by simp only [f]; abel, norm_smul,
          Real.norm_of_nonneg (hR.trans_lt ht).le, hu1, mul_one, not_le]
        exact ht
      · intro hy
        rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
        have ht_pos : 0 < ‖y - x₀‖ := hR.trans_lt hy
        refine ⟨(x₀ + ‖y - x₀‖⁻¹ • (y - x₀), ‖y - x₀‖), ⟨?_, hy⟩, ?_⟩
        · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
          exact norm_inv_smul_self' (norm_pos_iff.mp ht_pos)
        · simp only [f, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
            add_sub_cancel]
    rw [← himg]
    exact ((isConnected_sphere hrank x₀ zero_le_one).prod isConnected_Ioi).image f
      hf_cont.continuousOn

private theorem exists_smooth_cutoff_of_isCompact_subset_isOpen'
    {K W : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ᶠ x in 𝓝ˢ K, χ x = 1) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK.isBounded
  obtain ⟨U, hU_open, hKU, hclU⟩ :=
    normal_exists_closure_subset hK.isClosed (hW.inter isOpen_ball) (subset_inter hKW hR)
  have hclU_cpt : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((isBounded_ball.subset inter_subset_right).subset hclU)
  obtain ⟨f, hf0, hf1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hU_open.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.mpr hKU) (n := (⊤ : ℕ∞))
  have htsupp : tsupport (f : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ closure U := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_contra hnotcl
    exact hx (hf0.self_of_nhdsSet _ fun hxU ↦ hnotcl (subset_closure hxU))
  exact ⟨f, f.contMDiff.contDiff,
    HasCompactSupport.of_support_subset_isCompact hclU_cpt ((subset_tsupport _).trans htsupp),
    htsupp.trans (hclU.trans inter_subset_left), hf1⟩

private theorem hasFDerivAt_radialPoincare' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → E →L[ℝ] ℝ} (hα : ContDiff ℝ ∞ α)
    (hsym : ∀ x u v, (fderiv ℝ α x u) v = (fderiv ℝ α x v) u) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, α (t • x) x) (α x₀) x₀ := by
  let f : E → ℝ → ℝ := fun x t ↦ α (t • x) x
  have hf_cd : ContDiff ℝ ∞ f.uncurry := by
    change ContDiff ℝ ∞ (fun p : E × ℝ ↦ (α (p.2 • p.1)) p.1)
    exact (hα.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
  have hparam : HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, f x t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) x₀) x₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
      (hf_cd.of_le (by simp)).contDiffOn
  let L : ℝ → E →L[ℝ] ℝ := fun t ↦ fderiv ℝ (fun x ↦ f x t) x₀
  have hL_eq : ∀ t : ℝ, L t = α (t • x₀) +
      t • ((ContinuousLinearMap.apply ℝ ℝ x₀).comp
        (fderiv ℝ α (t • x₀))) := fun t ↦ by
    have hc : HasFDerivAt (fun x ↦ α (t • x))
        ((fderiv ℝ α (t • x₀)).comp (t • ContinuousLinearMap.id ℝ E)) x₀ :=
      ((hα.differentiable (by simp) (t • x₀)).hasFDerivAt).comp x₀
        ((hasFDerivAt_id x₀).const_smul t)
    have hclm : fderiv ℝ (fun x ↦ (α (t • x)) x) x₀ =
        (α (t • x₀)).comp (ContinuousLinearMap.id ℝ E) +
          ((fderiv ℝ α (t • x₀)).comp (t • ContinuousLinearMap.id ℝ E)).flip x₀ :=
      (hc.clm_apply (hasFDerivAt_id x₀)).fderiv
    change fderiv ℝ (fun x ↦ (α (t • x)) x) x₀ = _
    rw [hclm]
    ext v
    simp
  have hL_apply : ∀ (t : ℝ) (v : E),
      L t v = α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v := fun t v ↦ by
    rw [hL_eq t]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, hsym (t • x₀) v x₀]
  have hL_cont : Continuous L := by
    rw [show L = fun t : ℝ ↦ α (t • x₀) +
        t • ((ContinuousLinearMap.apply ℝ ℝ x₀).comp
          (fderiv ℝ α (t • x₀))) from funext hL_eq]
    have h1 : Continuous (fun t : ℝ ↦ α (t • x₀)) :=
      hα.continuous.comp (continuous_id.smul continuous_const)
    have h2 : Continuous (fun t : ℝ ↦ fderiv ℝ α (t • x₀)) :=
      (hα.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
    have hcomp : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦
        (ContinuousLinearMap.apply ℝ ℝ x₀).comp B) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ
        (ContinuousLinearMap.apply ℝ ℝ x₀)).continuous
    exact h1.add (continuous_id.smul (hcomp.comp h2))
  have hInt_eq : ∫ t in (0 : ℝ)..1, L t = α x₀ := by
    ext v
    have hcomm :=
      ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
        (hL_cont.intervalIntegrable (μ := volume) 0 1)).symm
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, L t) = α x₀ v
    rw [hcomm]
    have heq_fun : (fun t : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ v) (L t)) =
        fun t : ℝ ↦ 1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v := by
      ext t; simpa [one_mul] using hL_apply t v
    rw [heq_fun]
    have hderiv_g : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s * α (s • x₀) v)
          (1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v) t := fun t _ ↦ by
      have hd_α : HasDerivAt (fun s : ℝ ↦ α (s • x₀))
          (fderiv ℝ α (t • x₀) x₀) t := by
        have h := ((hα.differentiable (by simp) (t • x₀)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).smul_const x₀)
        rwa [one_smul] at h
      have hd_αv : HasDerivAt (fun s : ℝ ↦ α (s • x₀) v)
          ((fderiv ℝ α (t • x₀) x₀) v) t := by
        have h := hd_α.clm_apply (hasDerivAt_const t v)
        rwa [map_zero, add_zero] at h
      exact (hasDerivAt_id t).mul hd_αv
    have hint_g : IntervalIntegrable
        (fun t : ℝ ↦ 1 * α (t • x₀) v +
          t * (fderiv ℝ α (t • x₀) x₀) v) volume 0 1 := by
      rw [← heq_fun]
      exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hL_cont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g]
    simp
  simpa [L, hInt_eq] using hparam

/-- Local `C¹` graph chart for a regular level set `{x | ρ x = t}` around `x₀` with
`ρ x₀ = t` and `∇ρ x₀ ≠ 0`, splitting a cylinder neighborhood into connected superlevel,
level, and sublevel parts. -/
private theorem exists_c1LevelChart (hn : 2 ≤ n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ) {t : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ρ x₀ = t) (hgrad : gradient ρ x₀ ≠ 0) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
      (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
      e x₀ = 0 ∧
      0 < a ∧ 0 < b ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧
      (∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2) ∧
      (∀ z ∈ normalCylinder a b,
        (t < ρ (e.symm z) ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)) ∧
      (∀ z ∈ normalCylinder a b,
        (ρ (e.symm z) = t ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)) ∧
      (∀ z ∈ normalCylinder a b,
        (ρ (e.symm z) < t ↔ (WithLp.ofLp z).1 < g (WithLp.ofLp z).2)) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ t - ρ x
  have hφ : ContDiff ℝ 1 φ := contDiff_const.sub hρ
  have hφ0 : φ x₀ = 0 := by simp [φ, hx₀]
  have hφ_grad : gradient φ x₀ = -gradient ρ x₀ := by
    have hfd : HasFDerivAt φ (-InnerProductSpace.toDual ℝ _ (gradient ρ x₀)) x₀ :=
      (hasGradientAt_iff_hasFDerivAt.mp
        (hρ.differentiable (by simp) x₀).hasGradientAt).const_sub t
    rw [gradient, hfd.fderiv, map_neg, LinearIsometryEquiv.symm_apply_apply]
  have hgradφ : gradient φ x₀ ≠ 0 := by rw [hφ_grad]; exact neg_ne_zero.mpr hgrad
  obtain ⟨e, g, a, b, hex₀, heν₀, ha, hb, hg_cd, -, hg0, -, -, -, -, hmem_fr, -⟩ :=
    exists_c1GraphChart_of_definingFunction hn (isOpen_lt hφ.continuous continuous_const)
      isOpen_univ (mem_univ x₀) hφ hφ0 hgradφ rfl
  let ψ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ -φ (e.symm z)
  have hψ_eq : ∀ z, ψ z = ρ (e.symm z) - t := fun z ↦ by simp [ψ, φ]
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (hφ.comp ((affineIsometryEquiv_contDiff' e.symm).of_le (by simp))).neg
  have hψ_grad0 :
      fderiv ℝ ψ 0 (WithLp.toLp 2 ((1 : ℝ), (0 : E))) = ‖gradient φ x₀‖ := by
    have he0 : e.symm 0 = x₀ := by rw [← hex₀, e.symm_apply_apply]
    have hφ_at := hasGradientAt_iff_hasFDerivAt.mp
      (hφ.differentiable (by simp) x₀).hasGradientAt
    have hcomp := ((he0 ▸ hφ_at).comp 0 (affineIsometryEquiv_hasFDerivAt' e.symm 0)).neg
    have hψ_fd : HasFDerivAt ψ
        (-InnerProductSpace.toDual ℝ _ (gradient φ (e.symm 0)) ∘L
          e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) 0 := hcomp
    rw [hψ_fd.fderiv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have heν₀' : e.linearIsometryEquiv (-(‖gradient φ x₀‖⁻¹ • gradient φ x₀)) =
        WithLp.toLp 2 ((1 : ℝ), (0 : E)) := heν₀
    have hsymm : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
    have hν₀ : -(‖gradient φ x₀‖⁻¹ • gradient φ x₀) = e.symm.linearIsometryEquiv
        (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
      rw [hsymm, ← heν₀', LinearIsometryEquiv.symm_apply_apply]
    change -(⟪gradient φ (e.symm 0),
      e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E)))⟫_ℝ) = _
    rw [he0, ← hν₀, inner_neg_right, neg_neg, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sq]
    have hn0 : ‖gradient φ x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hgradφ
    field_simp [hn0]
  have hds_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦
      fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) :=
    (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hopen_good : IsOpen {z : WithLp 2 (ℝ × E) |
      0 < fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E)))} :=
    isOpen_lt continuous_const hds_cont
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_good 0
    (by simpa [hψ_grad0] using norm_pos_iff.mpr hgradφ)
  have hg_cont0 : ContinuousAt (fun y : E ↦ |g y|) 0 := hg_cd.continuous.continuousAt.abs
  let δ₀ : ℝ := min (min a b) (r₁ / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min ha hb) (by positivity)
  have hball_ev : ∀ᶠ y in 𝓝 (0 : E), |g y| < δ₀ / 2 :=
    hg_cont0.eventually (gt_mem_nhds (by dsimp only; rw [hg0, abs_zero]; positivity))
  obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.eventually_nhds_iff.mp hball_ev
  set a' : ℝ := δ₀
  set b' : ℝ := min δ₀ r₃
  have ha' : 0 < a' := hδ₀
  have hb' : 0 < b' := lt_min hδ₀ hr₃
  have hsub_cyl : normalCylinder a' b' ⊆ normalCylinder a b :=
    fun (z : WithLp 2 (ℝ × E)) hz ↦ by
    rw [mem_normalCylinder] at hz; rw [mem_normalCylinder]
    dsimp only [WithLp.fst, WithLp.snd] at hz ⊢
    have hle_a : a' ≤ a := (min_le_left (min a b) (r₁ / 2)).trans (min_le_left a b)
    have hle_b : b' ≤ b :=
      (min_le_left δ₀ r₃).trans ((min_le_left (min a b) (r₁ / 2)).trans (min_le_right a b))
    exact ⟨by linarith [hz.1, hle_a], by linarith [hz.2.1, hle_a], hz.2.2.trans_le hle_b⟩
  have hsub_ball : normalCylinder a' b' ⊆ ball (0 : WithLp 2 (ℝ × E)) r₁ := fun z hz ↦ by
    rw [mem_normalCylinder] at hz
    dsimp only [WithLp.fst, WithLp.snd] at hz
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr₁.le,
      WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [WithLp.fst, WithLp.snd]
    have h1 : |(WithLp.ofLp z).1| < r₁ / 2 :=
      (abs_lt.mpr ⟨hz.1, hz.2.1⟩).trans_le (min_le_right (min a b) (r₁ / 2))
    have h2 : ‖(WithLp.ofLp z).2‖ < r₁ / 2 :=
      hz.2.2.trans_le ((min_le_left δ₀ r₃).trans (min_le_right (min a b) (r₁ / 2)))
    have h1sq : ‖(WithLp.ofLp z).1‖ ^ 2 < (r₁ / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (WithLp.ofLp z).1]) h1
    have h2sq : ‖(WithLp.ofLp z).2‖ ^ 2 < (r₁ / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (WithLp.ofLp z).2]) h2
    nlinarith
  have hg_bound' : ∀ z ∈ normalCylinder a' b', |g (WithLp.ofLp z).2| < a' / 2 := fun z hz ↦ by
    have hyd : dist (WithLp.ofLp z).2 0 < r₃ := by
      rw [dist_zero_right]
      exact (mem_normalCylinder.mp hz).2.2.trans_le (min_le_right δ₀ r₃)
    exact hr₃_sub hyd
  have hψ_zero : ∀ y ∈ ball (0 : E) b', ψ (WithLp.toLp 2 (g y, y)) = 0 := fun y hy ↦ by
    have hy_norm : ‖y‖ < b' := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hgy : |g y| < a' / 2 :=
      hr₃_sub (by rw [dist_zero_right]; exact hy_norm.trans_le (min_le_right δ₀ r₃))
    have hy_cyl : WithLp.toLp 2 (g y, y) ∈ normalCylinder a' b' := by
      rw [mem_normalCylinder]
      simp only [WithLp.fst, WithLp.snd]
      exact ⟨by linarith [(abs_lt.mp hgy).1, ha'],
        by linarith [(abs_lt.mp hgy).2, ha'], hy_norm⟩
    have hfr := (hmem_fr (WithLp.toLp 2 (g y, y)) (hsub_cyl hy_cyl)).mpr rfl
    have hle : φ (e.symm (WithLp.toLp 2 (g y, y))) ≤ 0 := by
      by_contra! hgt
      obtain ⟨w, hw1, hw2⟩ := _root_.mem_closure_iff.mp hfr.1 {x | 0 < φ x}
        (isOpen_lt continuous_const hφ.continuous) hgt
      change 0 < φ w at hw1; change φ w < 0 at hw2; linarith
    have heq0 : φ (e.symm (WithLp.toLp 2 (g y, y))) = 0 :=
      le_antisymm hle (not_lt.mp fun hlt ↦
        hfr.2 ((isOpen_lt hφ.continuous continuous_const).interior_eq.symm ▸ hlt))
    simp [ψ, heq0]
  have hψ_strictMono : ∀ y ∈ ball (0 : E) b',
      StrictMonoOn (fun s : ℝ ↦ ψ (WithLp.toLp 2 (s, y))) (Ioo (-a') a') := fun y hy ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-a') a') ?_ ?_
    · exact (hψ_cd.continuous.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousOn
    · intro s hs
      rw [interior_Ioo] at hs
      have hz : WithLp.toLp 2 (s, y) ∈ normalCylinder a' b' := by
        rw [mem_normalCylinder]
        exact ⟨hs.1, hs.2, by simpa [Metric.mem_ball, dist_zero_right] using hy⟩
      have hline : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (r, y))
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) s :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
      have hcomp := (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
      change 0 < deriv (ψ ∘ fun r : ℝ ↦ WithLp.toLp 2 (r, y)) s
      rw [hcomp.deriv]
      exact hr₁_sub (hsub_ball hz)
  have hψ_sign : ∀ z ∈ normalCylinder a' b',
      (0 < ψ z ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1) ∧
      (ψ z = 0 ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
      (ψ z < 0 ↔ (WithLp.ofLp z).1 < g (WithLp.ofLp z).2) := fun z hz ↦ by
    set s := (WithLp.ofLp z).1; set y := (WithLp.ofLp z).2
    have hz_eq : z = WithLp.toLp 2 (s, y) := WithLp.ofLp_injective 2 rfl
    have hyb : y ∈ ball (0 : E) b' := by
      rw [Metric.mem_ball, dist_zero_right]; exact (mem_normalCylinder.mp hz).2.2
    have hsIoo : s ∈ Ioo (-a') a' :=
      ⟨(mem_normalCylinder.mp hz).1, (mem_normalCylinder.mp hz).2.1⟩
    have hgyIoo : g y ∈ Ioo (-a') a' := by
      have h := abs_lt.mp (hg_bound' z hz); exact ⟨by linarith, by linarith⟩
    have hmono := hψ_strictMono y hyb; have h0 := hψ_zero y hyb
    rw [hz_eq]
    refine ⟨⟨fun hpos ↦ ?_, fun hlt ↦ by rw [← h0]; exact hmono hgyIoo hsIoo hlt⟩,
      ⟨fun hz0 ↦ ?_, fun h ↦ by rw [h, h0]⟩,
      ⟨fun hneg ↦ ?_, fun hlt' ↦ by rw [← h0]; exact hmono hsIoo hgyIoo hlt'⟩⟩
    · by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h | hlt
      · rw [h, h0] at hpos; linarith
      · linarith [hmono hsIoo hgyIoo hlt, h0]
    · rcases lt_trichotomy s (g y) with hlt | h | hgt
      · linarith [hmono hsIoo hgyIoo hlt, h0]
      · exact h
      · linarith [hmono hgyIoo hsIoo hgt, h0]
    · by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h | hgt
      · rw [← h, h0] at hneg; linarith
      · linarith [hmono hgyIoo hsIoo hgt, h0]
  refine ⟨e, g, a', b', hex₀, ha', hb', hg_cd, hg0, hg_bound', ?_, ?_, ?_⟩
  · intro z hz; rw [← sub_pos, ← hψ_eq]; exact (hψ_sign z hz).1
  · intro z hz; rw [← sub_eq_zero, ← hψ_eq]; exact (hψ_sign z hz).2.1
  · intro z hz; rw [← sub_neg, ← hψ_eq]; exact (hψ_sign z hz).2.2

private theorem isConnected_halfCylinder_above {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (_hg : Continuous g) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hgb : ∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2) :
    IsConnected {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) |
      z ∈ normalCylinder a b ∧ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1} := by
  let E := EuclideanSpace ℝ (Fin m)
  let U : Set (WithLp 2 (ℝ × E)) :=
    {z | z ∈ normalCylinder a b ∧ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1}
  let p₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (3 * a / 4, (0 : E))
  have hp₀_cyl : p₀ ∈ normalCylinder a b := by
    rw [mem_normalCylinder]
    exact ⟨by change -a < 3 * a / 4; linarith, by change 3 * a / 4 < a; linarith,
      by change ‖(0 : E)‖ < b; simpa using hb⟩
  have hg0_abs : |g 0| < a / 2 := hgb (WithLp.toLp 2 (0, 0)) (zero_mem_normalCylinder ha hb)
  have hp₀ : p₀ ∈ U :=
    ⟨hp₀_cyl, by change g 0 < 3 * a / 4; linarith [(abs_lt.mp hg0_abs).2]⟩
  refine IsPathConnected.isConnected ⟨p₀, hp₀, fun z hz ↦ ?_⟩
  rcases hz with ⟨hz_cyl, hz_gt⟩
  set s := (WithLp.ofLp z).1; set y := (WithLp.ofLp z).2
  have hz_mem := mem_normalCylinder.mp hz_cyl
  have hgy_abs : |g y| < a / 2 := hgb z hz_cyl
  let p₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (3 * a / 4, y)
  have hp₁_cyl : p₁ ∈ normalCylinder a b := by
    rw [mem_normalCylinder]
    exact ⟨by change -a < 3 * a / 4; linarith, by change 3 * a / 4 < a; linarith, hz_mem.2.2⟩
  have hp₁ : p₁ ∈ U :=
    ⟨hp₁_cyl, by change g y < 3 * a / 4; linarith [(abs_lt.mp hgy_abs).2]⟩
  have hj1 : JoinedIn U p₀ p₁ := by
    let γ₁ : ℝ → WithLp 2 (ℝ × E) := fun r ↦ WithLp.toLp 2 (3 * a / 4, r • y)
    have hcont : Continuous γ₁ :=
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (continuous_const.prodMk (continuous_id.smul continuous_const))
    refine JoinedIn.ofLine hcont.continuousOn (by simp [γ₁, p₀]) (by simp [γ₁, p₁]) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hry : ‖r • y‖ < b := by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      have hle : r * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg y) hr.2
      exact hle.trans_lt hz_mem.2.2
    have hcyl : γ₁ r ∈ normalCylinder a b := by
      rw [mem_normalCylinder]
      exact ⟨by change -a < 3 * a / 4; linarith, by change 3 * a / 4 < a; linarith, hry⟩
    have hgy_r : |g (r • y)| < a / 2 := hgb (γ₁ r) hcyl
    exact ⟨hcyl, by change g (r • y) < 3 * a / 4; linarith [(abs_lt.mp hgy_r).2]⟩
  have hj2 : JoinedIn U p₁ z := by
    let γ₂ : ℝ → WithLp 2 (ℝ × E) :=
      fun r ↦ WithLp.toLp 2 ((1 - r) * (3 * a / 4) + r * s, y)
    have hcont : Continuous γ₂ :=
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        ((((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).prodMk continuous_const)
    refine JoinedIn.ofLine hcont.continuousOn (by simp [γ₂, p₁])
      (WithLp.ofLp_injective 2 (Prod.ext (by simp [γ₂, s]) (by simp [γ₂, y]))) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := hr.1; have hr1 : r ≤ 1 := hr.2
    have hfst_gt : g y < (1 - r) * (3 * a / 4) + r * s := by
      have h1 : 0 < 3 * a / 4 - g y := by linarith [(abs_lt.mp hgy_abs).2]
      have h2 : 0 < s - g y := by linarith
      by_cases hr_zero : r = 0
      · simp [hr_zero]; linarith
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        have hmul1 : 0 ≤ (1 - r) * (3 * a / 4 - g y) := mul_nonneg (by linarith) h1.le
        have hmul2 : 0 < r * (s - g y) := mul_pos hr_pos h2
        linarith
    have hfst_gt_na : -a < (1 - r) * (3 * a / 4) + r * s := by
      dsimp only [WithLp.fst] at hz_mem; nlinarith [hz_mem.1]
    have hfst_lt_a : (1 - r) * (3 * a / 4) + r * s < a := by
      dsimp only [WithLp.fst] at hz_mem; nlinarith [hz_mem.2.1]
    exact ⟨mem_normalCylinder.mpr ⟨hfst_gt_na, hfst_lt_a, hz_mem.2.2⟩, hfst_gt⟩
  exact hj1.trans hj2

private theorem isConnected_halfCylinder_below {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Continuous g) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hgb : ∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2) :
    IsConnected {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) |
      z ∈ normalCylinder a b ∧ (WithLp.ofLp z).1 < g (WithLp.ofLp z).2} := by
  let h : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₜ
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (-(WithLp.ofLp z).1, (WithLp.ofLp z).2)
      invFun := fun z ↦ WithLp.toLp 2 (-(WithLp.ofLp z).1, (WithLp.ofLp z).2)
      left_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by dsimp; ring) rfl)
      right_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by dsimp; ring) rfl)
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ _).symm.continuous.comp
        ((WithLp.continuous_fst 2 ℝ _).neg.prodMk (WithLp.continuous_snd 2 ℝ _))
      continuous_invFun := (WithLp.homeomorphProd 2 ℝ _).symm.continuous.comp
        ((WithLp.continuous_fst 2 ℝ _).neg.prodMk (WithLp.continuous_snd 2 ℝ _)) }
  have hfst : ∀ z, (WithLp.ofLp (h z)).1 = -(WithLp.ofLp z).1 := fun _ ↦ rfl
  have hsnd : ∀ z, (WithLp.ofLp (h z)).2 = (WithLp.ofLp z).2 := fun _ ↦ rfl
  have hgb' : ∀ z ∈ normalCylinder a b, |(-g) (WithLp.ofLp z).2| < a / 2 := fun z hz ↦ by
    simpa using hgb z hz
  have hconn := isConnected_halfCylinder_above hg.neg ha hb hgb'
  have himg : h '' {z | z ∈ normalCylinder a b ∧ (-g) (WithLp.ofLp z).2 < (WithLp.ofLp z).1} =
      {z | z ∈ normalCylinder a b ∧ (WithLp.ofLp z).1 < g (WithLp.ofLp z).2} := by
    ext z; constructor
    · rintro ⟨w, ⟨hw_cyl, hw_gt⟩, rfl⟩
      simp only [mem_ofPred_eq, mem_normalCylinder, WithLp.fst, WithLp.snd, hfst,
        hsnd] at hw_cyl ⊢
      exact ⟨⟨by linarith [hw_cyl.2.1], by linarith [hw_cyl.1], hw_cyl.2.2⟩,
        by simp only [Pi.neg_apply] at hw_gt; linarith⟩
    · rintro ⟨hz_cyl, hz_lt⟩
      refine ⟨h z, ?_, h.left_inv z⟩
      simp only [mem_ofPred_eq, mem_normalCylinder, WithLp.fst, WithLp.snd, hfst,
        hsnd] at hz_cyl ⊢
      exact ⟨⟨by linarith [hz_cyl.2.1], by linarith [hz_cyl.1], hz_cyl.2.2⟩,
        by simp only [Pi.neg_apply]; linarith⟩
  rw [← himg]
  exact hconn.image h h.continuous.continuousOn

end Helpers

section SeparationTheorem

variable {n : ℕ}

private theorem isCompact_component_of_closed_level {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : Continuous ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀) :
    IsCompact S ∧ IsConnected S ∧ S ⊆ {y | ρ y = t} ∧
      ∀ x ∈ S, connectedComponentIn {y | ρ y = t} x = S := by
  obtain ⟨x₀, hx₀, rfl⟩ := hS_comp
  have hcl_level : IsClosed {y : EuclideanSpace ℝ (Fin n) | ρ y = t} :=
    isClosed_eq hρ continuous_const
  have hconn : IsConnected (connectedComponentIn {y | ρ y = t} x₀) :=
    isConnected_connectedComponentIn_iff.mpr hx₀
  have hsub : connectedComponentIn {y | ρ y = t} x₀ ⊆ {y | ρ y = t} :=
    connectedComponentIn_subset _ _
  have hcl_S : IsClosed (connectedComponentIn {y | ρ y = t} x₀) := by
    have hcomp : IsClosed (connectedComponent (⟨x₀, hx₀⟩ : {y | ρ y = t})) :=
      isClosed_connectedComponent
    have himg := hcl_level.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcomp
    have heq : Subtype.val '' connectedComponent (⟨x₀, hx₀⟩ : {y | ρ y = t}) =
        connectedComponentIn {y | ρ y = t} x₀ :=
      (connectedComponentIn_eq_image hx₀).symm
    rwa [heq] at himg
  have hcmp : ∀ x ∈ connectedComponentIn {y | ρ y = t} x₀,
      connectedComponentIn {y | ρ y = t} x = connectedComponentIn {y | ρ y = t} x₀ :=
    fun x hx ↦ (connectedComponentIn_eq hx).symm
  exact ⟨Metric.isCompact_of_isClosed_isBounded hcl_S hS_bdd, hconn, hsub, hcmp⟩

/-- Core Lima (1988) separation structure for a compact connected `C¹` regular level
hypersurface `S` of `{ρ = t}` in `ℝⁿ` (`n ≥ 2`): `Sᶜ` has exactly two connected components,
one unbounded and one bounded (`levelSetEnclosed S`), both having `frontier = S`. -/
private theorem levelSet_two_components (hn : 2 ≤ n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ) {t : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    IsOpen (levelSetEnclosed S) ∧
      Bornology.IsBounded (levelSetEnclosed S) ∧
      IsConnected (levelSetEnclosed S) ∧
      frontier (levelSetEnclosed S) = S ∧
      (∀ x₀ ∈ S, ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (σ : ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ (σ = 1 ∨ σ = -1) ∧
          V ∩ levelSetEnclosed S = V ∩ {x | σ * (ρ x - t) < 0}) := by
  obtain ⟨hS_cpt, hS_conn, hS_sub, hS_mem⟩ :=
    isCompact_component_of_closed_level hρ.continuous hS_bdd hS_comp
  have hchart_at : ∀ x₀ ∈ S,
      ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
        (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
        e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧
        (∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2) ∧
        (∀ z ∈ normalCylinder a b,
          (t < ρ (e.symm z) ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)) ∧
        (∀ z ∈ normalCylinder a b,
          (ρ (e.symm z) = t ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)) ∧
        (∀ z ∈ normalCylinder a b,
          (ρ (e.symm z) < t ↔ (WithLp.ofLp z).1 < g (WithLp.ofLp z).2)) :=
    fun x₀ hx₀ ↦ exists_c1LevelChart hn hρ (hS_sub hx₀) (hgrad x₀ hx₀)
  choose e g a b hex₀ ha hb hg_cd hg0 hg_bd hgt heq hlt using hchart_at
  let U : ∀ x : S, Set (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ (e x.1 x.2).symm '' normalCylinder (a x.1 x.2) (b x.1 x.2)
  let Upos : ∀ x : S, Set (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ U x ∩ {y | t < ρ y}
  let Uneg : ∀ x : S, Set (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ U x ∩ {y | ρ y < t}
  have hU_open : ∀ x : S, IsOpen (U x) := fun x ↦
    (e x.1 x.2).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _)
  have hx_U : ∀ x : S, x.1 ∈ U x := fun x ↦
    ⟨0, zero_mem_normalCylinder (ha x.1 x.2) (hb x.1 x.2),
      by rw [← hex₀ x.1 x.2, (e x.1 x.2).symm_apply_apply]⟩
  have hU_level_sub : ∀ x : S, U x ∩ {y | ρ y = t} ⊆ S := fun x ↦ by
    let E := EuclideanSpace ℝ (Fin (n - 1))
    have himg : U x ∩ {y | ρ y = t} =
        (fun y : E ↦ (e x.1 x.2).symm (WithLp.toLp 2 (g x.1 x.2 y, y))) ''
          Metric.ball (0 : E) (b x.1 x.2) := by
      ext z; constructor
      · rintro ⟨⟨w, hw_cyl, rfl⟩, hw_t⟩
        have hfst : (WithLp.ofLp w).1 = g x.1 x.2 (WithLp.ofLp w).2 :=
          (heq x.1 x.2 w hw_cyl).mp hw_t
        have hyb : (WithLp.ofLp w).2 ∈ Metric.ball (0 : E) (b x.1 x.2) := by
          rw [Metric.mem_ball, dist_zero_right]; exact (mem_normalCylinder.mp hw_cyl).2.2
        refine ⟨(WithLp.ofLp w).2, hyb, ?_⟩
        exact congrArg (e x.1 x.2).symm (WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl))
      · rintro ⟨y, hy, rfl⟩
        have hy_norm : ‖y‖ < b x.1 x.2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hgy : |g x.1 x.2 y| < a x.1 x.2 / 2 :=
          hg_bd x.1 x.2 (WithLp.toLp 2 (0, y)) (mem_normalCylinder.mpr (by
            simp only [WithLp.fst, WithLp.snd]
            exact ⟨by linarith [ha x.1 x.2], ha x.1 x.2, hy_norm⟩))
        have hcyl : WithLp.toLp 2 (g x.1 x.2 y, y) ∈ normalCylinder (a x.1 x.2) (b x.1 x.2) :=
          mem_normalCylinder.mpr (by
            simp only [WithLp.fst, WithLp.snd]
            exact ⟨by linarith [(abs_lt.mp hgy).1, ha x.1 x.2],
              by linarith [(abs_lt.mp hgy).2, ha x.1 x.2], hy_norm⟩)
        exact ⟨⟨_, hcyl, rfl⟩, (heq x.1 x.2 _ hcyl).mpr rfl⟩
    have hcont : Continuous (fun y : E ↦
        (e x.1 x.2).symm (WithLp.toLp 2 (g x.1 x.2 y, y))) :=
      (e x.1 x.2).symm.continuous.comp ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        ((hg_cd x.1 x.2).continuous.prodMk continuous_id))
    have hconn_lvl : IsConnected (U x ∩ {y | ρ y = t}) := by
      rw [himg]
      exact ((convex_ball (0 : E) (b x.1 x.2)).isConnected
        (Metric.nonempty_ball.mpr (hb x.1 x.2))).image _ hcont.continuousOn
    have hx_lvl : x.1 ∈ U x ∩ {y | ρ y = t} := ⟨hx_U x, hS_sub x.2⟩
    have hsub_comp : U x ∩ {y | ρ y = t} ⊆ connectedComponentIn {y | ρ y = t} x.1 :=
      hconn_lvl.isPreconnected.subset_connectedComponentIn hx_lvl inter_subset_right
    rwa [hS_mem x.1 x.2] at hsub_comp
  have hUpos_conn : ∀ x : S, IsConnected (Upos x) := fun x ↦ by
    have hpre : Upos x = (e x.1 x.2).symm ''
        {z | z ∈ normalCylinder (a x.1 x.2) (b x.1 x.2) ∧
          g x.1 x.2 (WithLp.ofLp z).2 < (WithLp.ofLp z).1} := by
      ext y; constructor
      · rintro ⟨⟨z, hz_cyl, rfl⟩, hz_gt⟩
        exact ⟨z, ⟨hz_cyl, (hgt x.1 x.2 z hz_cyl).mp hz_gt⟩, rfl⟩
      · rintro ⟨z, ⟨hz_cyl, hz_gt⟩, rfl⟩
        exact ⟨⟨z, hz_cyl, rfl⟩, (hgt x.1 x.2 z hz_cyl).mpr hz_gt⟩
    rw [hpre]
    exact (isConnected_halfCylinder_above (hg_cd x.1 x.2).continuous (ha x.1 x.2) (hb x.1 x.2)
      (hg_bd x.1 x.2)).image _ (e x.1 x.2).symm.continuous.continuousOn
  have hUneg_conn : ∀ x : S, IsConnected (Uneg x) := fun x ↦ by
    have hpre : Uneg x = (e x.1 x.2).symm ''
        {z | z ∈ normalCylinder (a x.1 x.2) (b x.1 x.2) ∧
          (WithLp.ofLp z).1 < g x.1 x.2 (WithLp.ofLp z).2} := by
      ext y; constructor
      · rintro ⟨⟨z, hz_cyl, rfl⟩, hz_lt⟩
        exact ⟨z, ⟨hz_cyl, (hlt x.1 x.2 z hz_cyl).mp hz_lt⟩, rfl⟩
      · rintro ⟨z, ⟨hz_cyl, hz_lt⟩, rfl⟩
        exact ⟨⟨z, hz_cyl, rfl⟩, (hlt x.1 x.2 z hz_cyl).mpr hz_lt⟩
    rw [hpre]
    exact (isConnected_halfCylinder_below (hg_cd x.1 x.2).continuous (ha x.1 x.2) (hb x.1 x.2)
      (hg_bd x.1 x.2)).image _ (e x.1 x.2).symm.continuous.continuousOn
  have hUpos_sub : ∀ x : S, Upos x ⊆ Sᶜ := fun _ _ hy hyS ↦
    ne_of_gt hy.2 (hS_sub hyS)
  have hUneg_sub : ∀ x : S, Uneg x ⊆ Sᶜ := fun _ _ hy hyS ↦
    ne_of_lt hy.2 (hS_sub hyS)
  -- Cover `S` by finitely many `U x` to form `W₀` with `W₀ ∩ {ρ = t} = S`.
  obtain ⟨fin, hfin⟩ := hS_cpt.elim_finite_subcover U hU_open
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hx_U ⟨y, hy⟩⟩)
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ fin, U x
  have hW₀_open : IsOpen W₀ := isOpen_biUnion fun x _ ↦ hU_open x
  have hS_W₀ : S ⊆ W₀ := hfin
  have hW₀_lvl : W₀ ∩ {y | ρ y = t} = S := by
    refine Subset.antisymm ?_ (subset_inter hS_W₀ hS_sub)
    rintro y ⟨hyW, hyt⟩
    obtain ⟨x, _, hyx⟩ := mem_iUnion₂.mp hyW
    exact hU_level_sub x ⟨hyx, hyt⟩
  -- Every connected component `V` of `Sᶜ` is open and has `frontier V = S`.
  have hSc_open : IsOpen Sᶜ := hS_cpt.isClosed.isOpen_compl
  have hcomp_fr : ∀ p ∈ Sᶜ, frontier (connectedComponentIn Sᶜ p) = S := by
    intro p hp
    let V := connectedComponentIn Sᶜ p
    have hV_open : IsOpen V := hSc_open.connectedComponentIn
    have hV_sub : V ⊆ Sᶜ := connectedComponentIn_subset _ _
    have hV_ne : V.Nonempty := ⟨p, mem_connectedComponentIn hp⟩
    have hfr_sub : frontier V ⊆ S := by
      intro y hy
      by_contra hyS
      have hySc : y ∈ Sᶜ := hyS
      -- `V` is closed in `Sᶜ`, so `y ∈ closure V ∩ Sᶜ → y ∈ V`.
      have hyV : y ∈ V := by
        by_contra hy_notV
        have hcomp_cl : IsClosed (connectedComponent (⟨p, hp⟩ : ↥(Sᶜ))) :=
          isClosed_connectedComponent
        have hmem_op :
            (⟨y, hySc⟩ : ↥(Sᶜ)) ∈ (connectedComponent (⟨p, hp⟩ : ↥(Sᶜ)))ᶜ := by
          intro hmem
          apply hy_notV
          change y ∈ connectedComponentIn Sᶜ p
          rw [connectedComponentIn_eq_image hp]
          exact ⟨⟨y, hySc⟩, hmem, rfl⟩
        have hnhds : (connectedComponent (⟨p, hp⟩ : ↥(Sᶜ)))ᶜ ∈
            𝓝 (⟨y, hySc⟩ : ↥(Sᶜ)) :=
          hcomp_cl.isOpen_compl.mem_nhds hmem_op
        rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnhds
        obtain ⟨t', ht'_nhds, ht'_sub⟩ := hnhds
        obtain ⟨O, hOt, hO_open, hyO⟩ := _root_.mem_nhds_iff.mp ht'_nhds
        obtain ⟨z, hzO, hzV⟩ := _root_.mem_closure_iff.mp hy.1 O hO_open hyO
        change z ∈ connectedComponentIn Sᶜ p at hzV
        rw [connectedComponentIn_eq_image hp] at hzV
        obtain ⟨⟨z', hz'⟩, hz'c, rfl⟩ := hzV
        exact ht'_sub (hOt hzO) hz'c
      exact hy.2 (hV_open.interior_eq.symm ▸ hyV)
    have hfr_ne : (frontier V).Nonempty := by
      refine nonempty_frontier_iff.mpr ⟨hV_ne, fun hV_univ ↦ ?_⟩
      obtain ⟨s₀, hs₀⟩ := hS_conn.nonempty
      exact absurd (hV_univ ▸ mem_univ s₀) (hV_sub · |>.elim hs₀)
    -- `frontier V` is open in `S`: if `x₀ ∈ frontier V`, then `U x₀ ∩ S ⊆ frontier V`.
    have hfr_open_S : ∃ O : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen O ∧ frontier V = S ∩ O := by
      have hloc_fr : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ frontier V),
          U ⟨x₀, hfr_sub hx₀⟩ ∩ S ⊆ frontier V := by
        intro x₀ hx₀
        set sx : S := ⟨x₀, hfr_sub hx₀⟩
        obtain ⟨q, hqU, hqV⟩ :=
          _root_.mem_closure_iff.mp hx₀.1 (U sx) (hU_open sx) (hx_U sx)
        have hq_ne : ρ q ≠ t := fun hqt ↦ hV_sub hqV (hU_level_sub sx ⟨hqU, hqt⟩)
        have hU_side_sub : U sx ∩ {y | ρ y = t} ⊆ frontier V := by
          have hside : Upos sx ⊆ V ∨ Uneg sx ⊆ V := by
            rcases lt_or_gt_of_ne hq_ne with hlt_q | hgt_q
            · right
              have hdisj := (hUneg_conn sx).isPreconnected.subset_connectedComponentIn
                ⟨hqU, hlt_q⟩ (hUneg_sub sx)
              rwa [← connectedComponentIn_eq hqV] at hdisj
            · left
              have hdisj := (hUpos_conn sx).isPreconnected.subset_connectedComponentIn
                ⟨hqU, hgt_q⟩ (hUpos_sub sx)
              rwa [← connectedComponentIn_eq hqV] at hdisj
          intro y ⟨hyU, hyt⟩
          refine ⟨?_, fun hyint ↦
            hV_sub (interior_subset hyint) (hU_level_sub sx ⟨hyU, hyt⟩)⟩
          obtain ⟨w, hw_cyl, rfl⟩ := hyU
          have hfst : (WithLp.ofLp w).1 = g sx.1 sx.2 (WithLp.ofLp w).2 :=
            (heq sx.1 sx.2 w hw_cyl).mp hyt
          rw [Metric.mem_closure_iff]
          intro ε hε
          have ha_pos := ha sx.1 sx.2
          have hgy := hg_bd sx.1 sx.2 w hw_cyl
          have hw_cyl' := mem_normalCylinder.mp hw_cyl
          dsimp only [WithLp.fst, WithLp.snd] at hw_cyl'
          rcases hside with hpos_sub | hneg_sub
          · set δ := min (ε / 2) ((a sx.1 sx.2 - (WithLp.ofLp w).1) / 2)
            have hδ : 0 < δ := lt_min (by positivity) (by linarith [hw_cyl'.2.1])
            let w' := WithLp.toLp 2 ((WithLp.ofLp w).1 + δ, (WithLp.ofLp w).2)
            have hδ_le : δ ≤ (a sx.1 sx.2 - (WithLp.ofLp w).1) / 2 := min_le_right _ _
            have hw'_cyl : w' ∈ normalCylinder (a sx.1 sx.2) (b sx.1 sx.2) :=
              mem_normalCylinder.mpr
                ⟨by dsimp only [WithLp.fst]; linarith [hw_cyl'.1, hδ],
                 by dsimp only [WithLp.fst]; linarith [hδ_le],
                 by dsimp only [WithLp.snd]; exact hw_cyl'.2.2⟩
            have hw'_pos : (e sx.1 sx.2).symm w' ∈ Upos sx :=
              ⟨⟨w', hw'_cyl, rfl⟩, (hgt sx.1 sx.2 w' hw'_cyl).mpr
                (by dsimp only [WithLp.fst, WithLp.snd, w']; linarith [hfst, hδ])⟩
            refine ⟨_, hpos_sub hw'_pos, ?_⟩
            rw [(e sx.1 sx.2).symm.dist_map, dist_eq_norm]
            have hsub : w - w' = WithLp.toLp 2 (-δ, (0 : EuclideanSpace ℝ (Fin (n - 1)))) :=
              WithLp.ofLp_injective 2 (Prod.ext (by simp [w']) (by simp [w']))
            have hnorm_sub : ‖w - w'‖ = δ := by
              rw [hsub, ← Real.sqrt_sq hδ.le, ← Real.sqrt_sq (norm_nonneg _),
                WithLp.prod_norm_sq_eq_of_L2]
              simp [Real.norm_eq_abs]
            rw [hnorm_sub]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          · set δ := min (ε / 2) (((WithLp.ofLp w).1 + a sx.1 sx.2) / 2)
            have hδ : 0 < δ := lt_min (by positivity) (by linarith [hw_cyl'.1])
            let w' := WithLp.toLp 2 ((WithLp.ofLp w).1 - δ, (WithLp.ofLp w).2)
            have hδ_le : δ ≤ ((WithLp.ofLp w).1 + a sx.1 sx.2) / 2 := min_le_right _ _
            have hw'_cyl : w' ∈ normalCylinder (a sx.1 sx.2) (b sx.1 sx.2) :=
              mem_normalCylinder.mpr
                ⟨by dsimp only [WithLp.fst]; linarith [hw_cyl'.1, hδ_le],
                 by dsimp only [WithLp.fst]; linarith [hw_cyl'.2.1, hδ],
                 by dsimp only [WithLp.snd]; exact hw_cyl'.2.2⟩
            have hw'_neg : (e sx.1 sx.2).symm w' ∈ Uneg sx :=
              ⟨⟨w', hw'_cyl, rfl⟩, (hlt sx.1 sx.2 w' hw'_cyl).mpr
                (by dsimp only [WithLp.fst, WithLp.snd, w']; linarith [hfst, hδ])⟩
            refine ⟨_, hneg_sub hw'_neg, ?_⟩
            rw [(e sx.1 sx.2).symm.dist_map, dist_eq_norm]
            have hsub : w - w' = WithLp.toLp 2 (δ, (0 : EuclideanSpace ℝ (Fin (n - 1)))) :=
              WithLp.ofLp_injective 2 (Prod.ext (by simp [w']) (by simp [w']))
            have hnorm_sub : ‖w - w'‖ = δ := by
              rw [hsub, ← Real.sqrt_sq hδ.le, ← Real.sqrt_sq (norm_nonneg _),
                WithLp.prod_norm_sq_eq_of_L2]
              simp [Real.norm_eq_abs]
            rw [hnorm_sub]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        exact fun y ⟨hyU, hyS⟩ ↦ hU_side_sub ⟨hyU, hS_sub hyS⟩
      refine ⟨⋃ (x₀ : EuclideanSpace ℝ (Fin n)) (hx : x₀ ∈ frontier V),
          U ⟨x₀, hfr_sub hx⟩,
        isOpen_iUnion fun x₀ ↦ isOpen_iUnion fun hx ↦ hU_open ⟨x₀, hfr_sub hx⟩, ?_⟩
      refine Subset.antisymm ?_ ?_
      · intro x₀ hx₀
        exact ⟨hfr_sub hx₀,
          mem_iUnion₂.mpr ⟨x₀, hx₀, hx_U ⟨x₀, hfr_sub hx₀⟩⟩⟩
      · intro y ⟨hyS, hyU⟩
        obtain ⟨x₀, hx₀, hyUx₀⟩ := mem_iUnion₂.mp hyU
        exact hloc_fr x₀ hx₀ ⟨hyUx₀, hyS⟩
    obtain ⟨O, hO_open, hfr_eq⟩ := hfr_open_S
    -- `frontier V` is nonempty, closed, and relatively open in connected `S`, so `frontier V = S`.
    refine Subset.antisymm hfr_sub ?_
    by_contra hnot_sub
    have hne1 : (S ∩ frontier V).Nonempty := by
      obtain ⟨y, hy⟩ := hfr_ne; exact ⟨y, hfr_sub hy, hy⟩
    have hne2 : (S ∩ Oᶜ).Nonempty := by
      obtain ⟨y, hyS⟩ := Set.not_subset.mp hnot_sub
      refine ⟨y, hyS.1, fun hyO ↦ hyS.2 ?_⟩
      rw [hfr_eq]; exact ⟨hyS.1, hyO⟩
    have hpre_not := hS_conn.isPreconnected
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hS_cpt.isClosed] at hpre_not
    have hdisj_fr : frontier V ∩ Oᶜ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hy1, hy2⟩
      rw [hfr_eq] at hy1
      exact hy2 hy1.2
    rcases hpre_not (frontier V) Oᶜ isClosed_frontier hO_open.isClosed_compl
        (fun y hy ↦ by
          by_cases hyO : y ∈ O
          · left; rw [hfr_eq]; exact ⟨hy, hyO⟩
          · right; exact hyO)
        (Set.disjoint_iff_inter_eq_empty.mpr hdisj_fr) with hsub1 | hsub2
    · exact absurd hne2.some_mem (fun h ↦ h.2 (by
        have := hfr_eq ▸ hsub1 h.1; exact this.2))
    · obtain ⟨y, hyS, hyfr⟩ := hne1
      have h1 := hsub2 hyS
      rw [hfr_eq] at hyfr
      exact h1 hyfr.2
  -- Fix `x₀ ∈ S` to exhibit the at-most-two components `V₊, V₋` of `Sᶜ`.
  obtain ⟨x₀, hx₀S⟩ := hS_conn.nonempty
  set sx₀ : S := ⟨x₀, hx₀S⟩
  obtain ⟨p_pos, hp_pos⟩ := (hUpos_conn sx₀).nonempty
  obtain ⟨p_neg, hp_neg⟩ := (hUneg_conn sx₀).nonempty
  let V_pos := connectedComponentIn Sᶜ p_pos
  let V_neg := connectedComponentIn Sᶜ p_neg
  have hp_pos_Sc : p_pos ∈ Sᶜ := hUpos_sub sx₀ hp_pos
  have hp_neg_Sc : p_neg ∈ Sᶜ := hUneg_sub sx₀ hp_neg
  -- Every component `V` of `Sᶜ` equals `V_pos` or `V_neg`.
  have hcover_comp : ∀ p ∈ Sᶜ,
      connectedComponentIn Sᶜ p = V_pos ∨ connectedComponentIn Sᶜ p = V_neg := by
    intro p hp
    have hfr := hcomp_fr p hp
    have hx₀_cl : x₀ ∈ closure (connectedComponentIn Sᶜ p) := (hfr ▸ hx₀S).1
    obtain ⟨q, hqU, hqV⟩ :=
      _root_.mem_closure_iff.mp hx₀_cl (U sx₀) (hU_open sx₀) (hx_U sx₀)
    have hq_ne : ρ q ≠ t := fun hqt ↦
      (connectedComponentIn_subset _ _ hqV) (hU_level_sub sx₀ ⟨hqU, hqt⟩)
    rcases lt_or_gt_of_ne hq_ne with hlt_q | hgt_q
    · right
      have hsub := (hUneg_conn sx₀).isPreconnected.subset_connectedComponentIn
        ⟨hqU, hlt_q⟩ (hUneg_sub sx₀)
      have hp_eq := connectedComponentIn_eq hqV
      have hpn_eq := connectedComponentIn_eq (hsub hp_neg)
      rw [hp_eq, hpn_eq]
    · left
      have hsub := (hUpos_conn sx₀).isPreconnected.subset_connectedComponentIn
        ⟨hqU, hgt_q⟩ (hUpos_sub sx₀)
      have hp_eq := connectedComponentIn_eq hqV
      have hpp_eq := connectedComponentIn_eq (hsub hp_pos)
      rw [hp_eq, hpp_eq]
  -- Prove `V_pos ≠ V_neg` using a smooth cutoff `ψ` on `W₀` and the radial Poincaré
  -- primitive.
  have hdisj_comp : V_pos ≠ V_neg := by
    intro heq_V
    obtain ⟨ψ, hψ_cd, hψ_cs, hψ_W₀, hψ_one⟩ :=
      exists_smooth_cutoff_of_isCompact_subset_isOpen' hS_cpt hW₀_open hS_W₀
    obtain ⟨U₁, hU₁_open, hS_U₁, hψ_eq1_U₁⟩ := mem_nhdsSet_iff_exists.mp hψ_one
    classical
    let α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun y ↦ if y ∈ W₀ ∧ t < ρ y then fderiv ℝ ψ y else 0
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ if y ∈ W₀ ∧ t < ρ y then ψ y else 0
    have hα_local : ∀ y : EuclideanSpace ℝ (Fin n),
        (α =ᶠ[𝓝 y] fderiv ℝ ψ) ∨ (α =ᶠ[𝓝 y] 0) := fun y ↦ by
      by_cases hyS : y ∈ S
      · right
        filter_upwards [hU₁_open.mem_nhds (hS_U₁ hyS)] with z hz
        have hfd0 : fderiv ℝ ψ z = 0 := by
          have hev1 : ψ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
            Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds hz) fun w hw ↦ hψ_eq1_U₁ hw
          rw [hev1.fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) z).fderiv
        by_cases hcond : z ∈ W₀ ∧ t < ρ z <;> simp [α, hcond, hfd0]
      · by_cases hyW : y ∈ W₀
        · have hy_ne : ρ y ≠ t := fun hyt ↦ hyS (hW₀_lvl ▸ ⟨hyW, hyt⟩)
          rcases lt_or_gt_of_ne hy_ne with hlt_y | hgt_y
          · right
            filter_upwards [(isOpen_lt hρ.continuous continuous_const).mem_nhds hlt_y] with z hz
            have hnot : ¬ t < ρ z := not_lt.mpr hz.le
            by_cases hW : z ∈ W₀ <;> simp [α, hW, hnot]
          · left
            filter_upwards [(hW₀_open.inter (isOpen_lt continuous_const hρ.continuous)).mem_nhds
              ⟨hyW, hgt_y⟩] with z hz
            have hz1 : z ∈ W₀ := hz.1
            have hz2 : t < ρ z := hz.2
            simp [α, hz1, hz2]
        · by_cases hysupp : y ∈ tsupport ψ
          · exact absurd (hψ_W₀ hysupp) hyW
          · right
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hysupp] with z hz
            have hfd0 : fderiv ℝ ψ z = 0 := fderiv_of_notMem_tsupport ℝ hz
            by_cases hcond : z ∈ W₀ ∧ t < ρ z <;> simp [α, hcond, hfd0]
    have hα_cd : ContDiff ℝ ∞ α :=
      contDiff_iff_contDiffAt.mpr fun y ↦ by
        rcases hα_local y with hev | hev
        · exact ((hψ_cd.fderiv_right (by simp)).contDiffAt).congr_of_eventuallyEq hev
        · exact contDiffAt_const.congr_of_eventuallyEq hev
    have hα_sym : ∀ y u v, (fderiv ℝ α y u) v = (fderiv ℝ α y v) u := fun y u v ↦ by
      rcases hα_local y with hev | hev
      · rw [hev.fderiv_eq]; exact (hψ_cd.contDiffAt.isSymmSndFDerivAt (by simp)) u v
      · have hev0 : α =ᶠ[𝓝 y] fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := hev
        rw [hev0.fderiv_eq,
          (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y).fderiv]
        simp
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ s in (0 : ℝ)..1, α (s • x) x
    have hF_fd : ∀ x, HasFDerivAt F (α x) x := hasFDerivAt_radialPoincare' hα_cd hα_sym
    have hf_fd : ∀ y ∈ Sᶜ, HasFDerivAt f (α y) y := fun y hyS ↦ by
      by_cases hyW : y ∈ W₀
      · have hy_ne : ρ y ≠ t := fun hyt ↦ hyS (hW₀_lvl ▸ ⟨hyW, hyt⟩)
        rcases lt_or_gt_of_ne hy_ne with hlt_y | hgt_y
        · have hev : f =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isOpen_lt hρ.continuous continuous_const).mem_nhds hlt_y] with z hz
            have hnot : ¬ t < ρ z := not_lt.mpr hz.le
            by_cases hW : z ∈ W₀ <;> simp [f, hW, hnot]
          have hαy : α y = 0 := by simp [α, hyW, not_lt.mpr hlt_y.le]
          rw [hαy]; exact (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
        · have hev : f =ᶠ[𝓝 y] ψ := by
            filter_upwards [(hW₀_open.inter (isOpen_lt continuous_const hρ.continuous)).mem_nhds
              ⟨hyW, hgt_y⟩] with z hz
            have hz1 : z ∈ W₀ := hz.1
            have hz2 : t < ρ z := hz.2
            simp [f, hz1, hz2]
          have hαy : α y = fderiv ℝ ψ y := by simp [α, hyW, hgt_y]
          rw [hαy]
          exact ((hψ_cd.differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq hev
      · have hnot : y ∉ tsupport ψ := fun h ↦ hyW (hψ_W₀ h)
        have hev : f =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with z hz
          have hz0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
          by_cases hcond : z ∈ W₀ ∧ t < ρ z <;> simp [f, hcond, hz0]
        have hαy : α y = 0 := by simp [α, hyW]
        rw [hαy]; exact (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
    have hV_const : ∃ c : ℝ, ∀ y ∈ V_pos, F y - f y = c := by
      have hconn_V := isConnected_connectedComponentIn_iff.mpr hp_pos_Sc
      let g_diff : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ F y - f y
      have hg_diff : DifferentiableOn ℝ g_diff V_pos := fun z hz ↦
        ((hF_fd z).sub (hf_fd z (connectedComponentIn_subset _ _ hz)))
          |>.differentiableAt.differentiableWithinAt
      have hg0 : V_pos.EqOn (fderiv ℝ g_diff) 0 := fun z hz ↦ by
        have hsub := ((hF_fd z).sub (hf_fd z (connectedComponentIn_subset _ _ hz)))
        rw [sub_self] at hsub; exact hsub.fderiv
      exact hSc_open.connectedComponentIn.exists_is_const_of_fderiv_eq_zero
        hconn_V.isPreconnected hg_diff hg0
    obtain ⟨c, hc⟩ := hV_const
    have hUpos_V : Upos sx₀ ⊆ V_pos :=
      (hUpos_conn sx₀).isPreconnected.subset_connectedComponentIn hp_pos (hUpos_sub sx₀)
    have hUneg_V : Uneg sx₀ ⊆ V_pos := by
      rw [heq_V]
      exact (hUneg_conn sx₀).isPreconnected.subset_connectedComponentIn hp_neg (hUneg_sub sx₀)
    obtain ⟨r_ball, hr_ball, hr_sub⟩ := Metric.isOpen_iff.mp hU₁_open x₀ (hS_U₁ hx₀S)
    obtain ⟨r_W, hr_W, hr_W_sub⟩ := Metric.isOpen_iff.mp hW₀_open x₀ (hS_W₀ hx₀S)
    obtain ⟨r_F, hr_F, hr_F_sub⟩ := Metric.mem_nhds_iff.mp
      ((hF_fd x₀).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (F x₀) (by norm_num : (0 : ℝ) < 1 / 4)))
    set ε := min (min r_ball r_W) r_F
    have hε : 0 < ε := lt_min (lt_min hr_ball hr_W) hr_F
    set δ := min (ε / 2) (a x₀ hx₀S / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith [ha x₀ hx₀S])
    have hg0_eq : g x₀ hx₀S 0 = 0 := hg0 x₀ hx₀S
    let w_pos : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := WithLp.toLp 2 (δ, 0)
    let w_neg : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := WithLp.toLp 2 (-δ, 0)
    have hδ_le_a : δ ≤ a x₀ hx₀S / 2 := min_le_right _ _
    have ha_x₀ := ha x₀ hx₀S; have hb_x₀ := hb x₀ hx₀S
    have hw_pos_cyl : w_pos ∈ normalCylinder (a x₀ hx₀S) (b x₀ hx₀S) :=
      mem_normalCylinder.mpr
        ⟨by dsimp only [WithLp.fst, w_pos]; linarith,
         by dsimp only [WithLp.fst, w_pos]; linarith,
         by dsimp only [WithLp.snd, w_pos]; simpa using hb_x₀⟩
    have hw_neg_cyl : w_neg ∈ normalCylinder (a x₀ hx₀S) (b x₀ hx₀S) :=
      mem_normalCylinder.mpr
        ⟨by dsimp only [WithLp.fst, w_neg]; linarith,
         by dsimp only [WithLp.fst, w_neg]; linarith,
         by dsimp only [WithLp.snd, w_neg]; simpa using hb_x₀⟩
    let q_pos := (e x₀ hx₀S).symm w_pos; let q_neg := (e x₀ hx₀S).symm w_neg
    have hq_pos_U : q_pos ∈ Upos sx₀ := ⟨⟨w_pos, hw_pos_cyl, rfl⟩,
      (hgt x₀ hx₀S w_pos hw_pos_cyl).mpr
        (by dsimp only [WithLp.fst, WithLp.snd, w_pos]; linarith [hg0_eq])⟩
    have hq_neg_U : q_neg ∈ Uneg sx₀ := ⟨⟨w_neg, hw_neg_cyl, rfl⟩,
      (hlt x₀ hx₀S w_neg hw_neg_cyl).mpr
        (by dsimp only [WithLp.fst, WithLp.snd, w_neg]; linarith [hg0_eq])⟩
    have hx_e : x₀ = (e x₀ hx₀S).symm 0 := by
      rw [← hex₀ x₀ hx₀S, (e x₀ hx₀S).symm_apply_apply]
    have hdist_pos : dist q_pos x₀ < ε := by
      conv_lhs => rw [hx_e, (e x₀ hx₀S).symm.dist_map, dist_zero_right]
      have hnorm : ‖w_pos‖ = δ := by
        rw [← Real.sqrt_sq hδ.le, ← Real.sqrt_sq (norm_nonneg w_pos),
          WithLp.prod_norm_sq_eq_of_L2]
        simp [w_pos, Real.norm_eq_abs]
      rw [hnorm]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist_neg : dist q_neg x₀ < ε := by
      conv_lhs => rw [hx_e, (e x₀ hx₀S).symm.dist_map, dist_zero_right]
      have hnorm : ‖w_neg‖ = δ := by
        rw [← Real.sqrt_sq hδ.le, ← Real.sqrt_sq (norm_nonneg w_neg),
          WithLp.prod_norm_sq_eq_of_L2]
        simp [w_neg, Real.norm_eq_abs]
      rw [hnorm]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hq_pos_U1 : q_pos ∈ U₁ := hr_sub
      (lt_of_lt_of_le hdist_pos ((min_le_left (min r_ball r_W) r_F).trans (min_le_left _ _)))
    have hq_pos_W0 : q_pos ∈ W₀ := hr_W_sub
      (lt_of_lt_of_le hdist_pos ((min_le_left (min r_ball r_W) r_F).trans (min_le_right _ _)))
    have hq_pos_F : |F q_pos - F x₀| < 1 / 4 := by
      simpa [Real.dist_eq] using hr_F_sub (lt_of_lt_of_le hdist_pos (min_le_right _ _))
    have hq_neg_F : |F q_neg - F x₀| < 1 / 4 := by
      simpa [Real.dist_eq] using hr_F_sub (lt_of_lt_of_le hdist_neg (min_le_right _ _))
    have hf_pos : f q_pos = 1 := by
      have hcond : q_pos ∈ W₀ ∧ t < ρ q_pos := ⟨hq_pos_W0, hq_pos_U.2⟩
      simp only [f, hcond]
      exact hψ_eq1_U₁ hq_pos_U1
    have hf_neg : f q_neg = 0 := by
      have hnot : ¬ (q_neg ∈ W₀ ∧ t < ρ q_neg) := fun h ↦
        absurd h.2 (not_lt.mpr hq_neg_U.2.le)
      simp only [f, hnot, ↓reduceIte]
    have hc1 := hc q_pos (hUpos_V hq_pos_U)
    have hc2 := hc q_neg (hUneg_V hq_neg_U)
    rw [hf_pos] at hc1; rw [hf_neg, sub_zero] at hc2
    have hdiff1 : F q_pos - F q_neg = 1 := by linarith
    have hdiff_lt : |F q_pos - F q_neg| < 1 / 2 := by
      calc |F q_pos - F q_neg| = |(F q_pos - F x₀) - (F q_neg - F x₀)| := by ring_nf
        _ ≤ |F q_pos - F x₀| + |F q_neg - F x₀| := abs_sub _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add hq_pos_F hq_neg_F
        _ = 1 / 2 := by norm_num
    rw [hdiff1, abs_one] at hdiff_lt; norm_num at hdiff_lt
  -- Identify the unbounded component `V_inf` and the unique bounded component `V_in`.
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall 0
  set R₀ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  have hS_ball : S ⊆ Metric.closedBall 0 R₀ :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hcompl_sub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆ Sᶜ :=
    compl_subset_compl.mpr hS_ball
  let p_inf : EuclideanSpace ℝ (Fin n) := (R₀ + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hp_inf : p_inf ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have hpos : 0 ≤ R₀ + 1 := by linarith
    have hnrm : ‖p_inf‖ = R₀ + 1 := by
      simp [p_inf, norm_smul, PiLp.norm_single, Real.norm_of_nonneg hpos]
    linarith
  have hp_inf_Sc : p_inf ∈ Sᶜ := hcompl_sub hp_inf
  let V_inf := connectedComponentIn Sᶜ p_inf
  have hcompl_Vinf : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆ V_inf :=
    (isConnected_compl_closedBall' hn 0 R₀).isPreconnected.subset_connectedComponentIn hp_inf
      hcompl_sub
  have hVinf_unbdd : ¬ Bornology.IsBounded V_inf := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    let w : EuclideanSpace ℝ (Fin n) :=
      (max R₀ M + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hpos : 0 ≤ max R₀ M + 1 := by linarith [le_max_left R₀ M]
    have hw_norm : ‖w‖ = max R₀ M + 1 := by
      simp [w, norm_smul, PiLp.norm_single, Real.norm_of_nonneg hpos]
    have hw_compl : w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hw_norm, not_le]
      linarith [le_max_left R₀ M]
    have hw_M : ‖w‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM (hcompl_Vinf hw_compl)
    linarith [le_max_right R₀ M]
  have hVinf_cases : V_inf = V_pos ∨ V_inf = V_neg := hcover_comp p_inf hp_inf_Sc
  let p_in : EuclideanSpace ℝ (Fin n) := if V_inf = V_pos then p_neg else p_pos
  let V_in : Set (EuclideanSpace ℝ (Fin n)) := if V_inf = V_pos then V_neg else V_pos
  have hp_in_Sc : p_in ∈ Sᶜ := by
    by_cases h : V_inf = V_pos <;> simp [p_in, h, hp_pos_Sc, hp_neg_Sc]
  have hVin_eq_comp : V_in = connectedComponentIn Sᶜ p_in := by
    by_cases h : V_inf = V_pos <;> simp [V_in, p_in, h, V_pos, V_neg]
  have hVin_ne_Vinf : V_in ≠ V_inf := by
    by_cases h : V_inf = V_pos
    · simp [V_in, h, hdisj_comp.symm]
    · have h2 : V_inf = V_neg := hVinf_cases.resolve_left h
      have hV : V_in = V_pos := by simp only [V_in, h, ↓reduceIte]
      rw [hV, h2]; exact hdisj_comp
  have hVin_disj_Vinf : Disjoint V_in V_inf := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨z, hz_in, hz_inf⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hz_in' : z ∈ connectedComponentIn Sᶜ p_in := hVin_eq_comp ▸ hz_in
    have hz_inf' : z ∈ connectedComponentIn Sᶜ p_inf := hz_inf
    have h1 : connectedComponentIn Sᶜ p_in = connectedComponentIn Sᶜ z :=
      connectedComponentIn_eq hz_in'
    have h2 : connectedComponentIn Sᶜ p_inf = connectedComponentIn Sᶜ z :=
      connectedComponentIn_eq hz_inf'
    exact hVin_ne_Vinf (hVin_eq_comp.trans (h1.trans h2.symm))
  have hVin_bdd : Bornology.IsBounded V_in := by
    refine (Metric.isBounded_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R₀)).subset fun z hz ↦ ?_
    by_contra hnot; exact hVin_disj_Vinf.le_bot ⟨hz, hcompl_Vinf hnot⟩
  have hVin_enc : levelSetEnclosed S = V_in := by
    rw [levelSetEnclosed_def]
    ext x; constructor
    · rintro ⟨hxS, hxbdd⟩
      rcases hcover_comp x hxS with hx_pos | hx_neg
      · have hne : connectedComponentIn Sᶜ x ≠ V_inf := fun heq ↦ hVinf_unbdd (heq ▸ hxbdd)
        by_cases h : V_inf = V_pos
        · exact absurd (hx_pos.trans h.symm) hne
        · have hx_in : connectedComponentIn Sᶜ x = V_in := by simp [V_in, h, hx_pos]
          rw [← hx_in]; exact mem_connectedComponentIn hxS
      · have hne : connectedComponentIn Sᶜ x ≠ V_inf := fun heq ↦ hVinf_unbdd (heq ▸ hxbdd)
        by_cases h : V_inf = V_pos
        · have hx_in : connectedComponentIn Sᶜ x = V_in := by simp [V_in, h, hx_neg]
          rw [← hx_in]; exact mem_connectedComponentIn hxS
        · have h2 : V_inf = V_neg := hVinf_cases.resolve_left h
          exact absurd (hx_neg.trans h2.symm) hne
    · intro hx_in
      have hx_in' : x ∈ connectedComponentIn Sᶜ p_in := hVin_eq_comp ▸ hx_in
      have hx_comp : connectedComponentIn Sᶜ x = V_in :=
        (connectedComponentIn_eq hx_in').symm.trans hVin_eq_comp.symm
      exact ⟨connectedComponentIn_subset Sᶜ p_in hx_in', hx_comp ▸ hVin_bdd⟩
  have hVin_open : IsOpen V_in := by
    rw [hVin_eq_comp]; exact hSc_open.connectedComponentIn
  have hVin_conn : IsConnected V_in := by
    rw [hVin_eq_comp]; exact isConnected_connectedComponentIn_iff.mpr hp_in_Sc
  have hVin_fr : frontier V_in = S := by
    rw [hVin_eq_comp]; exact hcomp_fr p_in hp_in_Sc
  have hVinf_fr : frontier V_inf = S := hcomp_fr p_inf hp_inf_Sc
  refine ⟨hVin_enc ▸ hVin_open, hVin_enc ▸ hVin_bdd, hVin_enc ▸ hVin_conn,
    hVin_enc ▸ hVin_fr, ?_⟩
  intro y hyS
  set sy : S := ⟨y, hyS⟩
  obtain ⟨q_in, hq_in_U, hq_in_Vin⟩ :=
    _root_.mem_closure_iff.mp (hVin_fr ▸ hyS).1 (U sy) (hU_open sy) (hx_U sy)
  obtain ⟨q_inf, hq_inf_U, hq_inf_Vinf⟩ :=
    _root_.mem_closure_iff.mp (hVinf_fr ▸ hyS).1 (U sy) (hU_open sy) (hx_U sy)
  have hq_in_ne : ρ q_in ≠ t := fun hqt ↦
    (connectedComponentIn_subset Sᶜ p_in (hVin_eq_comp ▸ hq_in_Vin))
      (hU_level_sub sy ⟨hq_in_U, hqt⟩)
  have hq_inf_ne : ρ q_inf ≠ t := fun hqt ↦
    (connectedComponentIn_subset Sᶜ p_inf hq_inf_Vinf) (hU_level_sub sy ⟨hq_inf_U, hqt⟩)
  rcases lt_or_gt_of_ne hq_in_ne with h_in_lt | h_in_gt
  · have hUneg_Vin : Uneg sy ⊆ V_in := by
      have hsub := (hUneg_conn sy).isPreconnected.subset_connectedComponentIn
        ⟨hq_in_U, h_in_lt⟩ (hUneg_sub sy)
      rwa [← connectedComponentIn_eq (hVin_eq_comp ▸ hq_in_Vin), ← hVin_eq_comp] at hsub
    have h_inf_gt : t < ρ q_inf := by
      by_contra hle
      have hlt' : ρ q_inf < t := lt_of_le_of_ne (not_lt.mp hle) hq_inf_ne
      exact hVin_disj_Vinf.le_bot ⟨hUneg_Vin ⟨hq_inf_U, hlt'⟩, hq_inf_Vinf⟩
    have hUpos_Vinf : Upos sy ⊆ V_inf := by
      have hsub := (hUpos_conn sy).isPreconnected.subset_connectedComponentIn
        ⟨hq_inf_U, h_inf_gt⟩ (hUpos_sub sy)
      rwa [← connectedComponentIn_eq hq_inf_Vinf] at hsub
    refine ⟨U sy, 1, hU_open sy, hx_U sy, Or.inl rfl, ?_⟩
    rw [hVin_enc]; ext z; simp only [mem_inter_iff, mem_ofPred_eq, one_mul, sub_neg]
    constructor
    · rintro ⟨hzU, hz_in⟩
      refine ⟨hzU, ?_⟩
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with hzt | hgt'
      · exact (connectedComponentIn_subset Sᶜ p_in (hVin_eq_comp ▸ hz_in))
          (hU_level_sub sy ⟨hzU, hzt.symm⟩)
      · exact hVin_disj_Vinf.le_bot ⟨hz_in, hUpos_Vinf ⟨hzU, hgt'⟩⟩
    · rintro ⟨hzU, hz_lt⟩; exact ⟨hzU, hUneg_Vin ⟨hzU, hz_lt⟩⟩
  · have hUpos_Vin : Upos sy ⊆ V_in := by
      have hsub := (hUpos_conn sy).isPreconnected.subset_connectedComponentIn
        ⟨hq_in_U, h_in_gt⟩ (hUpos_sub sy)
      rwa [← connectedComponentIn_eq (hVin_eq_comp ▸ hq_in_Vin), ← hVin_eq_comp] at hsub
    have h_inf_lt : ρ q_inf < t := by
      by_contra hle
      have hgt' : t < ρ q_inf := lt_of_le_of_ne (not_lt.mp hle) hq_inf_ne.symm
      exact hVin_disj_Vinf.le_bot ⟨hUpos_Vin ⟨hq_inf_U, hgt'⟩, hq_inf_Vinf⟩
    have hUneg_Vinf : Uneg sy ⊆ V_inf := by
      have hsub := (hUneg_conn sy).isPreconnected.subset_connectedComponentIn
        ⟨hq_inf_U, h_inf_lt⟩ (hUneg_sub sy)
      rwa [← connectedComponentIn_eq hq_inf_Vinf] at hsub
    refine ⟨U sy, -1, hU_open sy, hx_U sy, Or.inr rfl, ?_⟩
    rw [hVin_enc]; ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hzU, hz_in⟩
      refine ⟨hzU, ?_⟩
      have hgt' : t < ρ z := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with hzt | hlt'
        · exact (connectedComponentIn_subset Sᶜ p_in (hVin_eq_comp ▸ hz_in))
            (hU_level_sub sy ⟨hzU, hzt⟩)
        · exact hVin_disj_Vinf.le_bot ⟨hz_in, hUneg_Vinf ⟨hzU, hlt'⟩⟩
      linarith
    · rintro ⟨hzU, hz_neg⟩
      have hgt' : t < ρ z := by linarith
      exact ⟨hzU, hUpos_Vin ⟨hzU, hgt'⟩⟩

/-- For a bounded connected `C¹` regular level-set component `S` of `{ρ = t}` in `ℝⁿ`
(`n ≥ 2`), `levelSetEnclosed S` is open. -/
theorem isOpen_levelSetEnclosed (hn : 2 ≤ n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    IsOpen (levelSetEnclosed S) :=
  (levelSet_two_components hn hρ hS_bdd hS_comp hgrad).1

/-- For a bounded connected `C¹` regular level-set component `S` of `{ρ = t}` in `ℝⁿ`
(`n ≥ 2`), `levelSetEnclosed S` is bounded. -/
theorem isBounded_levelSetEnclosed (hn : 2 ≤ n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    Bornology.IsBounded (levelSetEnclosed S) :=
  (levelSet_two_components hn hρ hS_bdd hS_comp hgrad).2.1

/-- For a bounded connected `C¹` regular level-set component `S` of `{ρ = t}` in `ℝⁿ`
(`n ≥ 2`), `levelSetEnclosed S` is connected (and in particular nonempty). -/
theorem isConnected_levelSetEnclosed (hn : 2 ≤ n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    IsConnected (levelSetEnclosed S) :=
  (levelSet_two_components hn hρ hS_bdd hS_comp hgrad).2.2.1

/-- For a bounded connected `C¹` regular level-set component `S` of `{ρ = t}` in `ℝⁿ`
(`n ≥ 2`), `frontier (levelSetEnclosed S) = S`. -/
theorem frontier_levelSetEnclosed (hn : 2 ≤ n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    frontier (levelSetEnclosed S) = S :=
  (levelSet_two_components hn hρ hS_bdd hS_comp hgrad).2.2.2.1

/-- `closure (levelSetEnclosed S) = levelSetEnclosed S ∪ S`. -/
theorem closure_levelSetEnclosed (hn : 2 ≤ n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    closure (levelSetEnclosed S) = levelSetEnclosed S ∪ S := by
  have h := levelSet_two_components hn hρ hS_bdd hS_comp hgrad
  rw [closure_eq_interior_union_frontier, h.1.interior_eq, h.2.2.2.1]

/-- For a bounded connected `C¹` regular level-set component `S` of `{ρ = t}` in `ℝⁿ`
(`n ≥ 2`), `levelSetEnclosed S` is a `C¹` bounded defining domain (`IsC1DefiningDomain n`). -/
theorem isC1DefiningDomain_levelSetEnclosed (hn : 2 ≤ n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    IsC1DefiningDomain n (levelSetEnclosed S) := by
  have h := levelSet_two_components hn hρ hS_bdd hS_comp hgrad
  obtain ⟨-, hS_conn, hS_sub, -⟩ :=
    isCompact_component_of_closed_level hρ.continuous hS_bdd hS_comp
  rw [isC1DefiningDomain_iff]
  refine ⟨h.1, h.2.1, fun x₀ hx₀ ↦ ?_⟩
  rw [h.2.2.2.1] at hx₀
  obtain ⟨V, σ, hV, hx₀V, hσ, hchart⟩ := h.2.2.2.2 x₀ hx₀
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ σ * (ρ y - t)
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.mul (hρ.sub contDiff_const)
  have hφ0 : φ x₀ = 0 := by
    have hx₀t : ρ x₀ = t := hS_sub hx₀
    simp [φ, hx₀t]
  have hφ_grad : gradient φ x₀ = σ • gradient ρ x₀ := by
    have hfd : HasFDerivAt φ (σ • InnerProductSpace.toDual ℝ _ (gradient ρ x₀)) x₀ :=
      ((hasGradientAt_iff_hasFDerivAt.mp
        (hρ.differentiable (by simp) x₀).hasGradientAt).sub_const t).const_mul σ
    rw [gradient, hfd.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  exact ⟨V, φ, hV, hx₀V, hφ_cd, hφ0,
    by rw [hφ_grad]; exact smul_ne_zero hσ_ne (hgrad x₀ hx₀), hchart⟩

/-- The outward unit normal to `levelSetEnclosed S` equals
`σ • (‖gradient ρ x‖⁻¹ • gradient ρ x)` for a constant sign `σ ∈ {1, -1}`
across `S`. -/
theorem levelSetEnclosed_normal_eq_pm (hn : 2 ≤ n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ S, c1DefiningOutwardNormal (levelSetEnclosed S) x =
        σ • (‖gradient ρ x‖⁻¹ • gradient ρ x) := by
  have h := levelSet_two_components hn hρ hS_bdd hS_comp hgrad
  obtain ⟨-, hS_conn, hS_sub, -⟩ :=
    isCompact_component_of_closed_level hρ.continuous hS_bdd hS_comp
  have hΩ : IsC1DefiningDomain n (levelSetEnclosed S) :=
    isC1DefiningDomain_levelSetEnclosed hn hρ hS_bdd hS_comp hgrad
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ‖gradient ρ x‖⁻¹ • gradient ρ x
  have hu_norm : ∀ x ∈ S, ‖u x‖ = 1 := fun x hx ↦ norm_inv_smul_self' (hgrad x hx)
  have hloc : ∀ x ∈ S, ∃ σ_x : ℝ, (σ_x = 1 ∨ σ_x = -1) ∧
      c1DefiningOutwardNormal (levelSetEnclosed S) x = σ_x • u x := by
    intro x hx
    obtain ⟨V, σ_x, hV, hxV, hσ_x, hchart⟩ := h.2.2.2.2 x hx
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ σ_x * (ρ y - t)
    have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.mul (hρ.sub contDiff_const)
    have hφ0 : φ x = 0 := by
      have hxt : ρ x = t := hS_sub hx
      simp [φ, hxt]
    have hφ_grad : gradient φ x = σ_x • gradient ρ x := by
      have hfd : HasFDerivAt φ (σ_x • InnerProductSpace.toDual ℝ _ (gradient ρ x)) x :=
        ((hasGradientAt_iff_hasFDerivAt.mp
          (hρ.differentiable (by simp) x).hasGradientAt).sub_const t).const_mul σ_x
      rw [gradient, hfd.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]
    have hσ_ne : σ_x ≠ 0 := by rcases hσ_x with rfl | rfl <;> norm_num
    have hgrad_ne : gradient φ x ≠ 0 := by
      rw [hφ_grad]; exact smul_ne_zero hσ_ne (hgrad x hx)
    have hx_fr : x ∈ frontier (levelSetEnclosed S) := h.2.2.2.1.symm ▸ hx
    have hout := c1DefiningOutwardNormal_eq_of_defining hn h.1 hx_fr hV hxV
      hφ_cd hφ0 hgrad_ne hchart
    have habs : |σ_x| = 1 := by rcases hσ_x with rfl | rfl <;> norm_num
    refine ⟨σ_x, hσ_x, ?_⟩
    rw [hout, hφ_grad, norm_smul, Real.norm_eq_abs, habs, one_mul, smul_comm]
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ⟪c1DefiningOutwardNormal (levelSetEnclosed S) x, u x⟫_ℝ
  have hf_pm : ∀ x ∈ S, f x = 1 ∨ f x = -1 := fun x hx ↦ by
    obtain ⟨σ_x, hσ_x, heq⟩ := hloc x hx
    have hfx : f x = σ_x := by
      simp only [f, heq, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm x hx, one_pow,
        mul_one]
    rwa [hfx]
  have hf_cont : ContinuousOn f S := by
    have hcontN : ContinuousOn (c1DefiningOutwardNormal (levelSetEnclosed S)) S := by
      have hc := continuousOn_c1DefiningOutwardNormal hn hΩ
      rwa [h.2.2.2.1] at hc
    have hgrad_cont : Continuous (gradient ρ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hρ.continuous_fderiv (by simp))
    have hu_cont : ContinuousOn u S :=
      (continuousOn_inv₀.comp (hgrad_cont.norm.continuousOn)
        (fun x hx ↦ norm_ne_zero_iff.mpr (hgrad x hx))).smul hgrad_cont.continuousOn
    exact hcontN.inner hu_cont
  obtain ⟨x₁, hx₁S⟩ := hS_conn.nonempty
  set σ := f x₁
  have hσ_pm : σ = 1 ∨ σ = -1 := hf_pm x₁ hx₁S
  have hf_const : ∀ x ∈ S, f x = σ := by
    have himg_conn : IsConnected (f '' S) := hS_conn.image f hf_cont
    intro y hy
    by_contra hne
    have hfy_pm := hf_pm y hy
    have hopen1 : IsOpen ({z : ℝ | z < 0}) := isOpen_gt' 0
    have hopen2 : IsOpen ({z : ℝ | 0 < z}) := isOpen_lt' 0
    have hdisj : Disjoint ({z : ℝ | z < 0}) ({z : ℝ | 0 < z}) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
        change z < 0 at hz1; change 0 < z at hz2; linarith
    have hcov : f '' S ⊆ {z : ℝ | z < 0} ∪ {z : ℝ | 0 < z} := by
      rintro z ⟨w, hw, rfl⟩
      rcases hf_pm w hw with h1 | hm1
      · right; change 0 < f w; linarith
      · left; change f w < 0; linarith
    rcases himg_conn.isPreconnected.subset_or_subset hopen1 hopen2 hdisj hcov with hsubL | hsubR
    · rcases hσ_pm with h1 | hm1 <;> rcases hfy_pm with h2 | hm2
      · exact hne (h2.trans h1.symm)
      · have h : f x₁ < 0 := hsubL ⟨x₁, hx₁S, rfl⟩; linarith
      · have h : f y < 0 := hsubL ⟨y, hy, rfl⟩; linarith
      · exact hne (hm2.trans hm1.symm)
    · rcases hσ_pm with h1 | hm1 <;> rcases hfy_pm with h2 | hm2
      · exact hne (h2.trans h1.symm)
      · have h : 0 < f y := hsubR ⟨y, hy, rfl⟩; linarith
      · have h : 0 < f x₁ := hsubR ⟨x₁, hx₁S, rfl⟩; linarith
      · exact hne (hm2.trans hm1.symm)
  refine ⟨σ, hσ_pm, fun x hx ↦ ?_⟩
  obtain ⟨σ_x, _, heq⟩ := hloc x hx
  have hfx : f x = σ_x := by
    simp only [f, heq, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm x hx, one_pow,
      mul_one]
  rw [heq, ← hfx, hf_const x hx]

/-- Any bounded connected `C¹` regular level-set component `S` of `{ρ = t}` in `ℝⁿ`
(`n ≥ 2`) encloses a critical point `x₀ ∈ levelSetEnclosed S` with `gradient ρ x₀ = 0`. -/
theorem exists_levelSetEnclosed_mem_extremum (hn : 2 ≤ n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ) {t : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0) :
    ∃ x₀ ∈ levelSetEnclosed S, gradient ρ x₀ = 0 := by
  have h := levelSet_two_components hn hρ hS_bdd hS_comp hgrad
  obtain ⟨-, -, hS_sub, -⟩ := isCompact_component_of_closed_level hρ.continuous hS_bdd hS_comp
  let Ω := levelSetEnclosed S
  have hΩ_open : IsOpen Ω := h.1
  have hΩ_ne : Ω.Nonempty := h.2.2.1.nonempty
  have hcl_cpt : IsCompact (closure Ω) := h.2.1.isCompact_closure
  have hcl_ne : (closure Ω).Nonempty := hΩ_ne.closure
  have hcl_eq : closure Ω = Ω ∪ S := by
    rw [closure_eq_interior_union_frontier, hΩ_open.interior_eq, h.2.2.2.1]
  obtain ⟨x_max, hx_max_cl, hx_max⟩ := hcl_cpt.exists_isMaxOn hcl_ne hρ.continuous.continuousOn
  obtain ⟨x_min, hx_min_cl, hx_min⟩ := hcl_cpt.exists_isMinOn hcl_ne hρ.continuous.continuousOn
  by_cases hmax_t : ρ x_max = t
  · by_cases hmin_t : ρ x_min = t
    · obtain ⟨x₀, hx₀⟩ := hΩ_ne
      have hconst : ρ =ᶠ[𝓝 x₀] fun _ ↦ t := by
        filter_upwards [hΩ_open.mem_nhds hx₀] with y hy
        exact le_antisymm (hmax_t ▸ hx_max (subset_closure hy))
          (hmin_t ▸ hx_min (subset_closure hy))
      refine ⟨x₀, hx₀, ?_⟩
      rw [gradient, hconst.fderiv_eq, (hasFDerivAt_const t x₀).fderiv, map_zero]
    · have hx_min_Ω : x_min ∈ Ω := by
        rcases (hcl_eq ▸ hx_min_cl) with h1 | h2
        · exact h1
        · exact absurd (hS_sub h2) hmin_t
      have hloc_min : IsLocalMin ρ x_min :=
        Filter.Eventually.mono (hΩ_open.mem_nhds hx_min_Ω) fun y hy ↦ hx_min (subset_closure hy)
      refine ⟨x_min, hx_min_Ω, ?_⟩
      rw [gradient, hloc_min.fderiv_eq_zero, map_zero]
  · have hx_max_Ω : x_max ∈ Ω := by
      rcases (hcl_eq ▸ hx_max_cl) with h1 | h2
      · exact h1
      · exact absurd (hS_sub h2) hmax_t
    have hloc_max : IsLocalMax ρ x_max :=
      Filter.Eventually.mono (hΩ_open.mem_nhds hx_max_Ω) fun y hy ↦ hx_max (subset_closure hy)
    refine ⟨x_max, hx_max_Ω, ?_⟩
    rw [gradient, hloc_max.fderiv_eq_zero, map_zero]

/-- Uniqueness of the bounded interior domain: any nonempty bounded connected open set `V` with
`frontier V = S` equals `levelSetEnclosed S`. -/
theorem levelSetEnclosed_eq_of_bounded_component (hn : 2 ≤ n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ) {t : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_bdd : Bornology.IsBounded S)
    (hS_comp : ∃ x₀, ρ x₀ = t ∧ S = connectedComponentIn {y | ρ y = t} x₀)
    (hgrad : ∀ x ∈ S, gradient ρ x ≠ 0)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hV_conn : IsConnected V) (hV_fr : frontier V = S) :
    V = levelSetEnclosed S := by
  have h := levelSet_two_components hn hρ hS_bdd hS_comp hgrad
  have hV_sub_Sc : V ⊆ Sᶜ := fun x hxV hxS ↦
    (hV_fr ▸ hxS).2 (hV_open.interior_eq.symm ▸ hxV)
  obtain ⟨p, hpV⟩ := hV_conn.nonempty
  have hV_sub_comp : V ⊆ connectedComponentIn Sᶜ p :=
    hV_conn.isPreconnected.subset_connectedComponentIn hpV hV_sub_Sc
  have hV_clopen : V = connectedComponentIn Sᶜ p := by
    refine Subset.antisymm hV_sub_comp ?_
    have hcomp_conn := isConnected_connectedComponentIn_iff.mpr (hV_sub_Sc hpV)
    have hsub_union : connectedComponentIn Sᶜ p ⊆ V ∪ (closure V)ᶜ := fun z hz ↦ by
      by_cases hz_cl : z ∈ closure V
      · left
        rcases ((closure_eq_interior_union_frontier V).subset hz_cl) with hz_int | hz_fr
        · rwa [hV_open.interior_eq] at hz_int
        · exact absurd (hV_fr ▸ hz_fr) (connectedComponentIn_subset Sᶜ p hz)
      · right; exact hz_cl
    have hdisj : Disjoint V (closure V)ᶜ :=
      disjoint_compl_right.mono_left subset_closure
    rcases hcomp_conn.isPreconnected.subset_or_subset hV_open
        isClosed_closure.isOpen_compl hdisj hsub_union with hL | hR
    · exact hL
    · exact absurd (hR (mem_connectedComponentIn (hV_sub_Sc hpV)))
        (fun hnot ↦ hnot (subset_closure hpV))
  have hp_mem : p ∈ levelSetEnclosed S := by
    rw [levelSetEnclosed_def]; exact ⟨hV_sub_Sc hpV, hV_clopen ▸ hV_bdd⟩
  have hcomp_sub_enc : connectedComponentIn Sᶜ p ⊆ levelSetEnclosed S := fun x hx ↦
    ⟨connectedComponentIn_subset Sᶜ p hx,
      (connectedComponentIn_eq hx).symm ▸ (hV_clopen ▸ hV_bdd)⟩
  have henc_sub_comp : levelSetEnclosed S ⊆ connectedComponentIn Sᶜ p :=
    h.2.2.1.isPreconnected.subset_connectedComponentIn hp_mem fun z hz ↦ hz.1
  rw [hV_clopen]; exact Subset.antisymm hcomp_sub_enc henc_sub_comp

end SeparationTheorem

end SmoothBoundary
