module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates

import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalBarrier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Ancient Cylindrical Comparison Principle

Pure-proof under standard Lean axioms of the Berestycki–Hamel–Matano ancient cylindrical
comparison principle
(`TauCeti.PDE.bhm_ancientCylindrical_comparison_proof`), unifying comparison of a `[0, 1]`-valued
ancient subsolution `u` against:
1. any `[0, 1]`-valued ancient supersolution `v` on `ℝ × D(Ω)`, and
2. any `[0, 1]`-valued `a`-interface stationary supersolution `W` on `D(Ω)` with axial derivative
   jump `d_plus ≤ d_minus` across `{x₁ = a}`.

The proof combines the unified interface-corner barrier from `CylindricalBarrier` with a single
finite-time comparison principle on `[T₁, T₂] × D(Ω)`, followed by the sliding-in-time argument
`u_τ(t, x) = u(t - τ, x)` using the bistable tail monotonicity of `f` near `0` and `1`.

## Main declarations

* `TauCeti.PDE.bhm_ancientCylindrical_comparison_proof`: proved under standard Lean axioms,
  comparison for `[0, 1]`-valued
  ancient cylindrical subsolutions against both entire and `a`-interface stationary supersolutions.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped ContDiff

section UnifiedFiniteTimeComparison

variable {n : ℕ}

/-- Unified parabolic supersolution predicate on `ℝ × D(Ω)` allowing a stationary or parabolic
interface across `{axialCoord x = a}` with one-sided axial derivative jump `d_plus ≤ d_minus`. -/
private def IsCylInterfaceParabolicSupersol
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (a : ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (f : ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (univ ×ˢ closure (cylDomain Ω)) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, axialCoord x ≠ a →
    DifferentiableAt ℝ (fun s ↦ v s x) t ∧ ContDiffAt ℝ 2 (v t) x ∧
      f (v t x) ≤ deriv (fun s ↦ v s x) t + stationaryDriftOp k (v t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, axialCoord x ≠ a →
    ContDiffAt ℝ 1 (v t) x ∧ ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (v t) x) (cylLiftNormal ν') ≤ 0) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, axialCoord x = a → ∃ d_minus d_plus : ℝ,
    HasDerivWithinAt (fun s : ℝ ↦ v t (x + cylCoordInsert 0 s)) d_minus (Iic 0) 0 ∧
    HasDerivWithinAt (fun s : ℝ ↦ v t (x + cylCoordInsert 0 s)) d_plus (Ici 0) 0 ∧
    d_plus ≤ d_minus)

private lemma isCylInterfaceParabolicSupersol_of_isEntireCylSupersol (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsEntireCylSupersol Ω k f v) :
    IsCylInterfaceParabolicSupersol Ω 0 k f v := by
  obtain ⟨hv_cont, hv_tdiff, hv_c1, hv_c2, hv_pde, hv_lat⟩ := isEntireCylSupersol_iff.mp hv
  refine ⟨hv_cont,
    fun t x hx _ ↦ ⟨hv_tdiff t x (subset_closure hx), hv_c2 t x hx, hv_pde t x hx⟩,
    fun t x hx _ ↦ ⟨hv_c1 t x (by
      rw [closure_cylDomain hn]
      exact (mem_cylLateralBoundary_iff.mp hx).2.1), hv_lat t x hx⟩,
    fun t x hx _ ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (v t) x :=
    (hv_c1 t x (subset_closure hx)).differentiableAt one_ne_zero
  have h0 : x + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) (0 : ℝ) = x := by
    rw [cylCoordInsert_zero_left hn, zero_smul, add_zero]
  have hline : HasDerivAt (fun s : ℝ ↦ x + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) s)
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) 0 := by
    have heq : (fun s : ℝ ↦ x + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) s) =
        fun s : ℝ ↦ x + s • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) :=
      funext fun s ↦ by rw [cylCoordInsert_zero_left hn]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))).const_add x
  have hdiff' : HasFDerivAt (v t) (fderiv ℝ (v t) x)
      (x + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) (0 : ℝ)) := by
    rw [h0]; exact hdiff.hasFDerivAt
  have hcomp := hdiff'.comp_hasDerivAt 0 hline
  exact ⟨fderiv ℝ (v t) x (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)),
    fderiv ℝ (v t) x (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)),
    hcomp.hasDerivWithinAt, hcomp.hasDerivWithinAt, le_rfl⟩

private lemma isCylInterfaceParabolicSupersol_of_isInterfaceStationarySupersol
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {a : ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : IsInterfaceStationarySupersol Ω a k f W) :
    IsCylInterfaceParabolicSupersol Ω a k f (fun _ x ↦ W x) := by
  obtain ⟨hW_cont, hW_left, hW_right, hW_iface⟩ := isInterfaceStationarySupersol_iff.mp hW
  obtain ⟨hL_c2, hL_c1, hL_pde, hL_lat⟩ := isStationaryCylSupersol_iff.mp hW_left
  obtain ⟨hR_c2, hR_c1, hR_pde, hR_lat⟩ := isStationaryCylSupersol_iff.mp hW_right
  refine ⟨?_, ?_, ?_, fun _ x hx hax ↦ hW_iface x hx hax⟩
  · have heq : Function.uncurry (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ W x) =
        W ∘ Prod.snd := rfl
    rw [heq]
    exact hW_cont.comp continuous_snd.continuousOn (fun p hp ↦ hp.2)
  · intro t x hx hne
    refine ⟨differentiableAt_const _, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hL_c2 x (mem_cylSlice_iff.mpr ⟨hx, hlt⟩)
      · exact hR_c2 x (mem_cylSlice_iff.mpr ⟨hx, hgt⟩)
    · rw [deriv_const, zero_add]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hL_pde x (mem_cylSlice_iff.mpr ⟨hx, hlt⟩)
      · exact hR_pde x (mem_cylSlice_iff.mpr ⟨hx, hgt⟩)
  · intro _ x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : x ∈ cylLateralSlice Ω (Iio a) := mem_cylLateralSlice_iff.mpr ⟨hx, hlt⟩
      exact ⟨hL_c1 x hmem, hL_lat x hmem⟩
    · have hmem : x ∈ cylLateralSlice Ω (Ioi a) := mem_cylLateralSlice_iff.mpr ⟨hx, hgt⟩
      exact ⟨hR_c1 x hmem, hR_lat x hmem⟩

private lemma stationaryDriftOp_linear_comb
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u v h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (α β M : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hh : ContDiffAt ℝ 2 h x) :
    stationaryDriftOp k (fun z ↦ α * (u z - v z) - M - β * h z) x =
      α * (stationaryDriftOp k u x - stationaryDriftOp k v x) - β * stationaryDriftOp k h x := by
  have huv : ContDiffAt ℝ 2 (fun z ↦ u z - v z) x := hu.sub hv
  have h1 : ContDiffAt ℝ 2 (fun z ↦ α * (u z - v z)) x := contDiffAt_const.mul huv
  have h1m : ContDiffAt ℝ 2 (fun z ↦ α * (u z - v z) - M) x := h1.sub contDiffAt_const
  have h2 : ContDiffAt ℝ 2 (fun z ↦ β * h z) x := contDiffAt_const.mul hh
  have hlap : Laplacian.laplacian (fun z ↦ α * (u z - v z) - M - β * h z) x =
      α * (Laplacian.laplacian u x - Laplacian.laplacian v x) - β * Laplacian.laplacian h x := by
    have hs1 := h1m.laplacian_sub h2
    have hs2 := h1.laplacian_sub (contDiffAt_const (c := M))
    have hs3 := InnerProductSpace.laplacian_smul α huv
    have hs4 := hu.laplacian_sub hv
    have hs5 := InnerProductSpace.laplacian_smul β hh
    change Laplacian.laplacian
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ α * (u z - v z) - M) -
        fun z : EuclideanSpace ℝ (Fin n) ↦ β * h z) x = _
    rw [hs1]
    change Laplacian.laplacian
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ α * (u z - v z)) -
        fun _ : EuclideanSpace ℝ (Fin n) ↦ M) x -
      Laplacian.laplacian (β • h) x = _
    rw [hs2, InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero, hs5, smul_eq_mul]
    change Laplacian.laplacian (α • fun z ↦ u z - v z) x - β * Laplacian.laplacian h x = _
    rw [hs3, smul_eq_mul]
    change α * Laplacian.laplacian (u - v) x - β * Laplacian.laplacian h x = _
    rw [hs4]
  have hgrad : gradient (fun z ↦ α * (u z - v z) - M - β * h z) x =
      α • (gradient u x - gradient v x) - β • gradient h x := by
    have hdu : DifferentiableAt ℝ u x := hu.differentiableAt (by decide)
    have hdv : DifferentiableAt ℝ v x := hv.differentiableAt (by decide)
    have hdh : DifferentiableAt ℝ h x := hh.differentiableAt (by decide)
    have hfd := (((hdu.hasFDerivAt.fun_sub hdv.hasFDerivAt).const_mul α).sub_const M).fun_sub
      (hdh.hasFDerivAt.const_mul β)
    apply ext_inner_right ℝ; intro y
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    simp only [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
    rfl
  rw [stationaryDriftOp_apply, stationaryDriftOp_apply, stationaryDriftOp_apply,
    stationaryDriftOp_apply, hlap, hgrad, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_sub_right]
  ring

private def cylTestFn (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (L M₀ ε Λ T₁ : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-L * (t - T₁)) * (u t x - v t x) - M₀ - ε * (Real.exp (Λ * (t - T₁)) * h x)

private lemma cylTestFn_not_lateral (hn_pos : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {h q : EuclideanSpace ℝ (Fin n) → ℝ}
    {a L M₀ ε Λ T₁ T₂ t_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    (hε_pos : 0 < ε) (ht_star : t_star ∈ Icc T₁ T₂) (hstar_cl : x_star ∈ closure (cylDomain Ω))
    (hstar_q_pos : 0 < q x_star)
    (hq_nonneg : ∀ x ∈ closure (cylDomain Ω), 0 ≤ q x)
    (hq_zero_iff : ∀ x ∈ closure (cylDomain Ω),
      q x = 0 ↔ x ∈ cylLateralBoundary Ω ∧ axialCoord x = a)
    (hglobal_max : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), 0 < q x →
      cylTestFn u v h L M₀ ε Λ T₁ t x ≤ cylTestFn u v h L M₀ ε Λ T₁ t_star x_star)
    (hu_c1 : ContDiffAt ℝ 1 (u t_star) x_star)
    (hu_lat : x_star ∈ cylLateralBoundary Ω → ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x_star) →
        0 ≤ inner ℝ (gradient (u t_star) x_star) (cylLiftNormal ν'))
    (hv_lat : x_star ∈ cylLateralBoundary Ω → axialCoord x_star ≠ a →
      ContDiffAt ℝ 1 (v t_star) x_star ∧ ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
        HasInwardUnitNormalAt Ω ν' (cylCrossProj x_star) →
          inner ℝ (gradient (v t_star) x_star) (cylLiftNormal ν') ≤ 0)
    (hh_lat : x_star ∈ cylLateralBoundary Ω → axialCoord x_star ≠ a →
      ContDiffAt ℝ 1 h x_star ∧ ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
        HasInwardUnitNormalAt Ω ν' (cylCrossProj x_star) →
          inner ℝ (gradient h x_star) (cylLiftNormal ν') = -1) :
    x_star ∉ cylLateralBoundary Ω := by
  intro hlat
  have hax_ne : axialCoord x_star ≠ a := fun hax ↦
    hstar_q_pos.ne' ((hq_zero_iff x_star hstar_cl).mpr ⟨hlat, hax⟩)
  have hx_fr : cylCrossProj x_star ∈ frontier Ω := (mem_cylLateralBoundary_iff.mp hlat).2
  obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ hx_fr
  obtain ⟨_, _, ⟨ε₁, hε₁_pos, hray⟩, _⟩ := hasInwardUnitNormalAt_iff.mp hν'
  obtain ⟨hv_c1, hv_neum⟩ := hv_lat hlat hax_ne
  obtain ⟨hh_c1, hh_neum⟩ := hh_lat hlat hax_ne
  have hu_neum := hu_lat hlat ν' hν'
  have hmax_ray : IsLocalMaxOn
      (fun r : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t_star (x_star + r • cylLiftNormal ν'))
      (Ici 0) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter]
    have hmem_nhds : Ico (0 : ℝ) ε₁ ∈ 𝓝[≥] (0 : ℝ) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε₁_pos))
    filter_upwards [hmem_nhds] with r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp
    · have hcross_mem : cylCrossProj (x_star + r • cylLiftNormal ν') ∈ Ω := by
        rw [cylCrossProj_add, cylCrossProj_smul, cylCrossProj_cylLiftNormal hn_pos]
        exact hray r ⟨hr_pos, hr.2⟩
      have hmem_D : x_star + r • cylLiftNormal ν' ∈ cylDomain Ω :=
        mem_cylDomain_iff.mpr ⟨hn_pos, hcross_mem⟩
      have hax_eq : axialCoord (x_star + r • cylLiftNormal ν') = axialCoord x_star := by
        rw [axialCoord_add, axialCoord_smul, axialCoord_cylLiftNormal, mul_zero, add_zero]
      have hq_r_pos : 0 < q (x_star + r • cylLiftNormal ν') := by
        rcases lt_or_eq_of_le (hq_nonneg _ (subset_closure hmem_D)) with hpos | heq
        · exact hpos
        · exfalso
          have hax_r := ((hq_zero_iff _ (subset_closure hmem_D)).mp heq.symm).2
          rw [hax_eq] at hax_r
          exact hax_ne hax_r
      simpa using hglobal_max t_star ht_star _ (subset_closure hmem_D) hq_r_pos
  have hu_d : DifferentiableAt ℝ (u t_star) x_star := hu_c1.differentiableAt one_ne_zero
  have hv_d : DifferentiableAt ℝ (v t_star) x_star := hv_c1.differentiableAt one_ne_zero
  have hh_d : DifferentiableAt ℝ h x_star := hh_c1.differentiableAt one_ne_zero
  have hw_fd : HasFDerivAt (cylTestFn u v h L M₀ ε Λ T₁ t_star)
      (Real.exp (-L * (t_star - T₁)) •
          (fderiv ℝ (u t_star) x_star - fderiv ℝ (v t_star) x_star) -
        (ε * Real.exp (Λ * (t_star - T₁))) • fderiv ℝ h x_star) x_star := by
    have h1 := ((hu_d.hasFDerivAt.fun_sub hv_d.hasFDerivAt).const_mul
      (Real.exp (-L * (t_star - T₁)))).sub_const M₀
    have h2 := hh_d.hasFDerivAt.const_mul (ε * Real.exp (Λ * (t_star - T₁)))
    have hw_eq : cylTestFn u v h L M₀ ε Λ T₁ t_star = fun z ↦
        Real.exp (-L * (t_star - T₁)) * (u t_star z - v t_star z) - M₀ -
          (ε * Real.exp (Λ * (t_star - T₁))) * h z :=
      funext fun z ↦ by dsimp [cylTestFn]; ring
    rw [hw_eq]
    exact h1.fun_sub h2
  have hlin : HasDerivAt (fun r : ℝ ↦ x_star + r • cylLiftNormal ν') (cylLiftNormal ν') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (cylLiftNormal ν')).const_add x_star
  have hw_fd0 : HasFDerivAt (cylTestFn u v h L M₀ ε Λ T₁ t_star)
      (Real.exp (-L * (t_star - T₁)) •
          (fderiv ℝ (u t_star) x_star - fderiv ℝ (v t_star) x_star) -
        (ε * Real.exp (Λ * (t_star - T₁))) • fderiv ℝ h x_star)
      (x_star + (0 : ℝ) • cylLiftNormal ν') := by
    simpa using hw_fd
  have hray_d : HasDerivAt
      (fun r : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t_star (x_star + r • cylLiftNormal ν'))
      (Real.exp (-L * (t_star - T₁)) *
          (inner ℝ (gradient (u t_star) x_star) (cylLiftNormal ν') -
            inner ℝ (gradient (v t_star) x_star) (cylLiftNormal ν')) -
        ε * Real.exp (Λ * (t_star - T₁)) *
          inner ℝ (gradient h x_star) (cylLiftNormal ν')) 0 := by
    refine (hw_fd0.comp_hasDerivAt 0 hlin).congr_deriv ?_
    simp only [sub_apply, smul_apply, smul_eq_mul]
    simp only [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
    rfl
  have hnonpos := hmax_ray.hasDerivWithinAt_Ici_nonpos hray_d.hasDerivWithinAt
  rw [hh_neum ν' hν'] at hnonpos
  have hpos1 : 0 < Real.exp (-L * (t_star - T₁)) := Real.exp_pos _
  have hpos2 : 0 < ε * Real.exp (Λ * (t_star - T₁)) := mul_pos hε_pos (Real.exp_pos _)
  have hv_le : inner ℝ (gradient (v t_star) x_star) (cylLiftNormal ν') ≤ 0 := hv_neum ν' hν'
  nlinarith only [hnonpos, hpos1, hpos2, hu_neum, hv_le]

private lemma cylTestFn_not_interface (hn_pos : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {h q : EuclideanSpace ℝ (Fin n) → ℝ}
    {a L M₀ ε Λ T₁ T₂ t_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    (hε_pos : 0 < ε) (ht_star : t_star ∈ Icc T₁ T₂) (hx_star_D : x_star ∈ cylDomain Ω)
    (hq_nonneg : ∀ x ∈ closure (cylDomain Ω), 0 ≤ q x)
    (hq_zero_iff : ∀ x ∈ closure (cylDomain Ω),
      q x = 0 ↔ x ∈ cylLateralBoundary Ω ∧ axialCoord x = a)
    (hglobal_max : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), 0 < q x →
      cylTestFn u v h L M₀ ε Λ T₁ t x ≤ cylTestFn u v h L M₀ ε Λ T₁ t_star x_star)
    (hu_c1 : ContDiffAt ℝ 1 (u t_star) x_star)
    (hv_iface : axialCoord x_star = a → ∃ d_minus d_plus : ℝ,
      HasDerivWithinAt (fun s : ℝ ↦ v t_star (x_star + cylCoordInsert 0 s)) d_minus (Iic 0) 0 ∧
      HasDerivWithinAt (fun s : ℝ ↦ v t_star (x_star + cylCoordInsert 0 s)) d_plus (Ici 0) 0 ∧
      d_plus ≤ d_minus)
    (hh_iface : axialCoord x_star = a →
      HasDerivWithinAt (fun s : ℝ ↦ h (x_star + cylCoordInsert 0 s)) 1 (Iic 0) 0 ∧
      HasDerivWithinAt (fun s : ℝ ↦ h (x_star + cylCoordInsert 0 s)) (-1) (Ici 0) 0) :
    axialCoord x_star ≠ a := by
  intro hax
  obtain ⟨d_minus, d_plus, hv_left, hv_right, hjump⟩ := hv_iface hax
  obtain ⟨hh_left, hh_right⟩ := hh_iface hax
  have h0_eq : x_star + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) (0 : ℝ) = x_star := by
    rw [cylCoordInsert_zero_left hn_pos, zero_smul, add_zero]
  have hline_cont : Continuous (fun s : ℝ ↦
      x_star + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) s) :=
    continuous_const.add
      (continuous_cylCoordInsert.comp (continuous_const.prodMk continuous_id))
  have hD_ev : ∀ᶠ s in 𝓝 (0 : ℝ), x_star + cylCoordInsert 0 s ∈ cylDomain Ω :=
    hline_cont.continuousAt.preimage_mem_nhds (by
      rw [h0_eq]; exact (isOpen_cylDomain hΩ.isOpen).mem_nhds hx_star_D)
  have hmax_line : IsLocalMax
      (fun s : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t_star (x_star + cylCoordInsert 0 s)) 0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [hD_ev] with s hsD
    have hq_s_pos : 0 < q (x_star + cylCoordInsert 0 s) := by
      rcases lt_or_eq_of_le (hq_nonneg _ (subset_closure hsD)) with hpos | heq
      · exact hpos
      · exfalso
        have hlat := (mem_cylLateralBoundary_iff.mp
          ((hq_zero_iff _ (subset_closure hsD)).mp heq.symm).1).2.2
        rw [hΩ.isOpen.interior_eq] at hlat
        exact hlat (mem_cylDomain_iff.mp hsD).2
    rw [h0_eq]
    exact hglobal_max t_star ht_star _ (subset_closure hsD) hq_s_pos
  have hu_d : DifferentiableAt ℝ (u t_star) x_star := hu_c1.differentiableAt one_ne_zero
  have hline_d : HasDerivAt (fun s : ℝ ↦
      x_star + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) s)
      (EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ)) 0 := by
    have heq : (fun s : ℝ ↦ x_star + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) s) =
        fun s : ℝ ↦ x_star + s • EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ) :=
      funext fun s ↦ by rw [cylCoordInsert_zero_left hn_pos]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ))).const_add x_star
  set d_u : ℝ := fderiv ℝ (u t_star) x_star (EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ))
  have hu_d0 : HasFDerivAt (u t_star) (fderiv ℝ (u t_star) x_star)
      (x_star + cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) (0 : ℝ)) := by
    rw [h0_eq]; exact hu_d.hasFDerivAt
  have hu_line : HasDerivAt (fun s : ℝ ↦ u t_star (x_star + cylCoordInsert 0 s)) d_u 0 :=
    hu_d0.comp_hasDerivAt 0 hline_d
  have hw_eq : (fun s : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t_star (x_star + cylCoordInsert 0 s)) =
      fun s ↦ Real.exp (-L * (t_star - T₁)) *
          (u t_star (x_star + cylCoordInsert 0 s) - v t_star (x_star + cylCoordInsert 0 s)) -
        M₀ - (ε * Real.exp (Λ * (t_star - T₁))) * h (x_star + cylCoordInsert 0 s) :=
    funext fun s ↦ by dsimp [cylTestFn]; ring
  have hw_left : HasDerivWithinAt
      (fun s : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t_star (x_star + cylCoordInsert 0 s))
      (Real.exp (-L * (t_star - T₁)) * (d_u - d_minus) -
        ε * Real.exp (Λ * (t_star - T₁)) * 1) (Iic 0) 0 := by
    have h1 := ((hu_line.hasDerivWithinAt.fun_sub hv_left).const_mul
      (Real.exp (-L * (t_star - T₁)))).sub_const M₀
    have h2 := hh_left.const_mul (ε * Real.exp (Λ * (t_star - T₁)))
    rw [hw_eq]
    exact h1.fun_sub h2
  have hw_right : HasDerivWithinAt
      (fun s : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t_star (x_star + cylCoordInsert 0 s))
      (Real.exp (-L * (t_star - T₁)) * (d_u - d_plus) -
        ε * Real.exp (Λ * (t_star - T₁)) * (-1)) (Ici 0) 0 := by
    have h1 := ((hu_line.hasDerivWithinAt.fun_sub hv_right).const_mul
      (Real.exp (-L * (t_star - T₁)))).sub_const M₀
    have h2 := hh_right.const_mul (ε * Real.exp (Λ * (t_star - T₁)))
    rw [hw_eq]
    exact h1.fun_sub h2
  have hge0 := (hmax_line.isLocalMaxOn (Iic 0)).hasDerivWithinAt_Iic_nonneg hw_left
  have hle0 := (hmax_line.isLocalMaxOn (Ici 0)).hasDerivWithinAt_Ici_nonpos hw_right
  have hpos1 : 0 < Real.exp (-L * (t_star - T₁)) := Real.exp_pos _
  have hpos2 : 0 < ε * Real.exp (Λ * (t_star - T₁)) := mul_pos hε_pos (Real.exp_pos _)
  nlinarith only [hge0, hle0, hjump, hpos1, hpos2]

private lemma cylTestFn_interior_contra
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {h q : EuclideanSpace ℝ (Fin n) → ℝ}
    {a L M₀ ε Λ T₁ T₂ t_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    (hM₀ : 0 ≤ M₀) (hε_pos : 0 < ε) (ht_star_gt : T₁ < t_star) (ht_star_le : t_star ≤ T₂)
    (hx_star_D : x_star ∈ cylDomain Ω) (hstar_q_pos : 0 < q x_star)
    (hw_star_pos : 0 < cylTestFn u v h L M₀ ε Λ T₁ t_star x_star) (hh_ge1 : 1 ≤ h x_star)
    (hq_nonneg : ∀ x ∈ closure (cylDomain Ω), 0 ≤ q x)
    (hq_zero_iff : ∀ x ∈ closure (cylDomain Ω),
      q x = 0 ↔ x ∈ cylLateralBoundary Ω ∧ axialCoord x = a)
    (hglobal_max : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), 0 < q x →
      cylTestFn u v h L M₀ ε Λ T₁ t x ≤ cylTestFn u v h L M₀ ε Λ T₁ t_star x_star)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x_star) t_star)
    (hu_c2 : ContDiffAt ℝ 2 (u t_star) x_star)
    (hu_pde : deriv (fun s ↦ u s x_star) t_star + stationaryDriftOp k (u t_star) x_star ≤
      f (u t_star x_star))
    (hv_t : DifferentiableAt ℝ (fun s ↦ v s x_star) t_star)
    (hv_c2 : ContDiffAt ℝ 2 (v t_star) x_star)
    (hv_pde : f (v t_star x_star) ≤
      deriv (fun s ↦ v s x_star) t_star + stationaryDriftOp k (v t_star) x_star)
    (hh_c2 : ContDiffAt ℝ 2 h x_star)
    (hh_pde : 0 < Λ * h x_star + stationaryDriftOp k h x_star)
    (hreact : v t_star x_star < u t_star x_star →
      f (u t_star x_star) - f (v t_star x_star) ≤ L * (u t_star x_star - v t_star x_star)) :
    False := by
  have hstar_cl : x_star ∈ closure (cylDomain Ω) := subset_closure hx_star_D
  have huv_lt : v t_star x_star < u t_star x_star := by
    have hB_pos : 0 < Real.exp (Λ * (t_star - T₁)) * h x_star :=
      mul_pos (Real.exp_pos _) (by linarith only [hh_ge1])
    have hexp_pos : 0 < Real.exp (-L * (t_star - T₁)) := Real.exp_pos _
    dsimp [cylTestFn] at hw_star_pos
    nlinarith only [hw_star_pos, hM₀, hε_pos, hB_pos, hexp_pos]
  have hmax_time : IsLocalMaxOn
      (fun t : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t x_star) (Iic t_star) t_star := by
    rw [IsLocalMaxOn, IsMaxFilter]
    have hmem : Ioc T₁ t_star ∈ 𝓝[≤] t_star :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht_star_gt)) self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    exact hglobal_max t ⟨ht.1.le, ht.2.trans ht_star_le⟩ x_star hstar_cl hstar_q_pos
  have hwt_deriv : HasDerivAt (fun t : ℝ ↦ cylTestFn u v h L M₀ ε Λ T₁ t x_star)
      (Real.exp (-L * (t_star - T₁)) *
          (deriv (fun s ↦ u s x_star) t_star - deriv (fun s ↦ v s x_star) t_star -
            L * (u t_star x_star - v t_star x_star)) -
        ε * Real.exp (Λ * (t_star - T₁)) * (Λ * h x_star)) t_star := by
    have hexpL_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-L * (t - T₁)))
        (Real.exp (-L * (t_star - T₁)) * (-L)) t_star := by
      simpa using (((hasDerivAt_id t_star).sub_const T₁).const_mul (-L)).exp
    have huv_d : HasDerivAt (fun t : ℝ ↦ u t x_star - v t x_star)
        (deriv (fun s ↦ u s x_star) t_star - deriv (fun s ↦ v s x_star) t_star) t_star :=
      hu_t.hasDerivAt.fun_sub hv_t.hasDerivAt
    have hexpΛ_d : HasDerivAt (fun t : ℝ ↦ Real.exp (Λ * (t - T₁)))
        (Real.exp (Λ * (t_star - T₁)) * Λ) t_star := by
      simpa using (((hasDerivAt_id t_star).sub_const T₁).const_mul Λ).exp
    have h1 := ((hexpL_d.fun_mul huv_d).sub_const M₀).fun_sub
      ((hexpΛ_d.mul_const (h x_star)).const_mul ε)
    refine h1.congr_deriv ?_
    ring
  have hdt_nonneg : 0 ≤ Real.exp (-L * (t_star - T₁)) *
      (deriv (fun s ↦ u s x_star) t_star - deriv (fun s ↦ v s x_star) t_star -
        L * (u t_star x_star - v t_star x_star)) -
      ε * Real.exp (Λ * (t_star - T₁)) * (Λ * h x_star) :=
    hmax_time.hasDerivWithinAt_Iic_nonneg hwt_deriv.hasDerivWithinAt
  have hmax_space : IsLocalMax (cylTestFn u v h L M₀ ε Λ T₁ t_star) x_star := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [(isOpen_cylDomain hΩ.isOpen).mem_nhds hx_star_D] with z hzD
    have hq_z_pos : 0 < q z := by
      rcases lt_or_eq_of_le (hq_nonneg z (subset_closure hzD)) with hpos | heq
      · exact hpos
      · exfalso
        have hlat := (mem_cylLateralBoundary_iff.mp
          ((hq_zero_iff z (subset_closure hzD)).mp heq.symm).1).2.2
        rw [hΩ.isOpen.interior_eq] at hlat
        exact hlat (mem_cylDomain_iff.mp hzD).2
    exact hglobal_max t_star ⟨ht_star_gt.le, ht_star_le⟩ z (subset_closure hzD) hq_z_pos
  have hw_eq : cylTestFn u v h L M₀ ε Λ T₁ t_star = fun z ↦
      Real.exp (-L * (t_star - T₁)) * (u t_star z - v t_star z) - M₀ -
        (ε * Real.exp (Λ * (t_star - T₁))) * h z :=
    funext fun z ↦ by dsimp [cylTestFn]; ring
  have hw_c2 : ContDiffAt ℝ 2 (cylTestFn u v h L M₀ ε Λ T₁ t_star) x_star := by
    rw [hw_eq]
    exact ((contDiffAt_const.mul (hu_c2.sub hv_c2)).sub contDiffAt_const).sub
      (contDiffAt_const.mul hh_c2)
  have hgrad_zero : gradient (cylTestFn u v h L M₀ ε Λ T₁ t_star) x_star = 0 := by
    rw [gradient, hmax_space.fderiv_eq_zero, map_zero]
  have hlap_nonpos : Laplacian.laplacian (cylTestFn u v h L M₀ ε Λ T₁ t_star) x_star ≤ 0 :=
    TauCeti.laplacian_nonpos_of_isLocalMax hw_c2 hmax_space
  have hstat_nonneg : 0 ≤ stationaryDriftOp k (cylTestFn u v h L M₀ ε Λ T₁ t_star) x_star := by
    rw [stationaryDriftOp_apply, hgrad_zero, inner_zero_right, add_zero]
    linarith only [hlap_nonpos]
  have hstat_expand : stationaryDriftOp k (cylTestFn u v h L M₀ ε Λ T₁ t_star) x_star =
      Real.exp (-L * (t_star - T₁)) *
          (stationaryDriftOp k (u t_star) x_star - stationaryDriftOp k (v t_star) x_star) -
        (ε * Real.exp (Λ * (t_star - T₁))) * stationaryDriftOp k h x_star := by
    rw [hw_eq]
    exact stationaryDriftOp_linear_comb (Real.exp (-L * (t_star - T₁)))
      (ε * Real.exp (Λ * (t_star - T₁))) M₀ hu_c2 hv_c2 hh_c2
  rw [hstat_expand] at hstat_nonneg
  have hreact_star := hreact huv_lt
  have hpos1 : 0 < Real.exp (-L * (t_star - T₁)) := Real.exp_pos _
  have hpos2 : 0 < ε * Real.exp (Λ * (t_star - T₁)) := mul_pos hε_pos (Real.exp_pos _)
  have hcomb_le :
      (deriv (fun s ↦ u s x_star) t_star + stationaryDriftOp k (u t_star) x_star) -
        (deriv (fun s ↦ v s x_star) t_star + stationaryDriftOp k (v t_star) x_star) -
        L * (u t_star x_star - v t_star x_star) ≤ 0 := by
    linarith only [hu_pde, hv_pde, hreact_star]
  nlinarith only [hdt_nonneg, hstat_nonneg, hcomb_le, hh_pde, hpos1, hpos2]

private lemma finiteTime_cyl_comparison (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀_drift : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀_drift) {a : ℝ} {f : ℝ → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSubsol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hv : IsCylInterfaceParabolicSupersol Ω a k f v)
    (hb_v : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v t x ∈ Icc 0 1)
    {T₁ T₂ L M₀ : ℝ} (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀)
    (hinit : ∀ x ∈ closure (cylDomain Ω), u T₁ x - v T₁ x ≤ M₀)
    (hreact : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ cylDomain Ω,
      v t x < u t x → f (u t x) - f (v t x) ≤ L * (u t x - v t x)) :
    ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω),
      u t x - v t x ≤ Real.exp (L * (t - T₁)) * M₀ := by
  have hn_pos : 0 < n := by omega
  obtain ⟨hu_cont, hu_tdiff, hu_c1, hu_c2, hu_pde, hu_lat⟩ := isEntireCylSubsol_iff.mp hu
  obtain ⟨hv_cont, hv_int, hv_lat, hv_iface⟩ := hv
  obtain ⟨h, q, Λ, hΛ_pos, hq_cont, hq_nonneg, hq_zero_iff, hh_cont, hh_coercive, hh_blowup,
    hh_int, hh_lat, hh_iface⟩ := exists_cylInterfaceBarrier hn hΩ hk a
  -- Step 1: prove the bound on the open cylinder `cylDomain Ω`
  have hint_bound : ∀ t₀ ∈ Icc T₁ T₂, ∀ x₀ ∈ cylDomain Ω,
      u t₀ x₀ - v t₀ x₀ ≤ Real.exp (L * (t₀ - T₁)) * M₀ := by
    intro t₀ ht₀ x₀ hx₀
    have hx₀_cl : x₀ ∈ closure (cylDomain Ω) := subset_closure hx₀
    have hq_x₀_pos : 0 < q x₀ := by
      rcases lt_or_eq_of_le (hq_nonneg x₀ hx₀_cl) with hpos | heq
      · exact hpos
      · exfalso
        have hnotΩ := (mem_cylLateralBoundary_iff.mp ((hq_zero_iff x₀ hx₀_cl).mp heq.symm).1).2.2
        rw [hΩ.isOpen.interior_eq] at hnotΩ
        exact hnotΩ (mem_cylDomain_iff.mp hx₀).2
    have hgoal_iff : u t₀ x₀ - v t₀ x₀ ≤ Real.exp (L * (t₀ - T₁)) * M₀ ↔
        Real.exp (-L * (t₀ - T₁)) * (u t₀ x₀ - v t₀ x₀) ≤ M₀ := by
      have hexp_pos : 0 < Real.exp (L * (t₀ - T₁)) := Real.exp_pos _
      constructor
      · intro hle
        have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-L * (t₀ - T₁))).le
        have hmul : Real.exp (-L * (t₀ - T₁)) * Real.exp (L * (t₀ - T₁)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        rwa [← mul_assoc, hmul, one_mul] at h1
      · intro hle
        have h1 := mul_le_mul_of_nonneg_left hle hexp_pos.le
        have hmul : Real.exp (L * (t₀ - T₁)) * Real.exp (-L * (t₀ - T₁)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        rwa [← mul_assoc, hmul, one_mul] at h1
    rw [hgoal_iff]
    by_contra hcontra
    push Not at hcontra
    have hh_x₀_ge1 : 1 ≤ h x₀ := by
      have := hh_coercive x₀ hx₀_cl hq_x₀_pos
      nlinarith only [this, sq_nonneg (axialCoord x₀ - a)]
    have hB_x₀_pos : 0 < Real.exp (Λ * (t₀ - T₁)) * h x₀ :=
      mul_pos (Real.exp_pos _) (by linarith only [hh_x₀_ge1])
    set ε : ℝ := (Real.exp (-L * (t₀ - T₁)) * (u t₀ x₀ - v t₀ x₀) - M₀) /
      (2 * (Real.exp (Λ * (t₀ - T₁)) * h x₀))
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hcontra) (by positivity)
    let w := cylTestFn u v h L M₀ ε Λ T₁
    have hw_t₀_pos : 0 < w t₀ x₀ := by
      have hmul : ε * (Real.exp (Λ * (t₀ - T₁)) * h x₀) =
          (Real.exp (-L * (t₀ - T₁)) * (u t₀ x₀ - v t₀ x₀) - M₀) / 2 := by
        dsimp [ε]; field_simp [hB_x₀_pos.ne']
      dsimp [w, cylTestFn]; linarith only [hmul, hcontra]
    have hw_ub : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), 0 < q x →
        w t x ≤ 1 - ε * h x := by
      intro t ht x hx hqx
      have hexpL_le : Real.exp (-L * (t - T₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hL, ht.1])
      have hexpL_pos : 0 < Real.exp (-L * (t - T₁)) := Real.exp_pos _
      have hexpΛ_ge : 1 ≤ Real.exp (Λ * (t - T₁)) :=
        Real.one_le_exp (by nlinarith only [hΛ_pos, ht.1])
      have hh_ge1 : 1 ≤ h x := by
        have := hh_coercive x hx hqx; nlinarith only [this, sq_nonneg (axialCoord x - a)]
      have hB_ge : h x ≤ Real.exp (Λ * (t - T₁)) * h x := by nlinarith only [hexpΛ_ge, hh_ge1]
      have hfirst : Real.exp (-L * (t - T₁)) * (u t x - v t x) ≤ 1 := by
        by_cases hdiff : 0 ≤ u t x - v t x
        · nlinarith only [hexpL_le, (hb_u t x hx).2, (hb_v t x hx).1, hdiff]
        · nlinarith only [hexpL_pos, hdiff]
      dsimp [w, cylTestFn]
      nlinarith only [hfirst, hM₀, hB_ge, hε_pos]
    set R_ε : ℝ := max (|axialCoord x₀ - a| + 1) (Real.sqrt (2 / ε) + 1)
    obtain ⟨δ_ε, hδ_ε_pos, hδ_ε⟩ := hh_blowup (1 / ε)
    set r_ε : ℝ := min (δ_ε / 2) (q x₀ / 2)
    have hr_ε_pos : 0 < r_ε := lt_min (half_pos hδ_ε_pos) (half_pos hq_x₀_pos)
    have hw_outside_ax : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), 0 < q x →
        R_ε ≤ |axialCoord x - a| → w t x ≤ 0 := by
      intro t ht x hx hqx hax_ge
      have hsqrt_le : Real.sqrt (2 / ε) ≤ |axialCoord x - a| := by
        have : Real.sqrt (2 / ε) + 1 ≤ R_ε := le_max_right _ _
        linarith only [this, hax_ge]
      have hsq_ge : 2 / ε ≤ (axialCoord x - a) ^ 2 := by
        have h1 : (Real.sqrt (2 / ε)) ^ 2 ≤ |axialCoord x - a| ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rwa [Real.sq_sqrt (by positivity), sq_abs] at h1
      have hh_ge : 1 / ε ≤ h x := by
        have hcoerc := hh_coercive x hx hqx
        have hmul_half := mul_le_mul_of_nonneg_left hsq_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hhalf_eq : (1 : ℝ) / 2 * (2 / ε) = 1 / ε := by ring
        linarith only [hcoerc, hmul_half, hhalf_eq]
      have hεh : 1 ≤ ε * h x := by
        have := mul_le_mul_of_nonneg_left hh_ge hε_pos.le
        rwa [mul_one_div_cancel hε_pos.ne'] at this
      linarith only [hw_ub t ht x hx hqx, hεh]
    have hw_outside_q : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), 0 < q x →
        q x ≤ r_ε → w t x ≤ 0 := by
      intro t ht x hx hqx hq_le
      have hq_lt : q x < δ_ε := by
        have : r_ε ≤ δ_ε / 2 := min_le_left _ _
        linarith only [this, hq_le, hδ_ε_pos]
      have hεh : 1 ≤ ε * h x := by
        have := mul_le_mul_of_nonneg_left (hδ_ε x hx hqx hq_lt) hε_pos.le
        rwa [mul_one_div_cancel hε_pos.ne'] at this
      linarith only [hw_ub t ht x hx hqx, hεh]
    let S_box : Set (EuclideanSpace ℝ (Fin n)) :=
      (cylSplitEquiv hn_pos).symm '' (closure Ω ×ˢ Icc (a - R_ε) (a + R_ε))
    have hS_box_compact : IsCompact S_box :=
      (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn_pos).symm.continuous
    have hS_box_eq : S_box = {x ∈ closure (cylDomain Ω) | |axialCoord x - a| ≤ R_ε} := by
      ext x; constructor
      · rintro ⟨⟨y, s⟩, ⟨hy_cl, hs_lo, hs_hi⟩, rfl⟩
        simp only [cylSplitEquiv_symm_apply, mem_ofPred_eq, closure_cylDomain hn_pos,
          mem_preimage, cylCrossProj_cylCoordInsert hn_pos, axialCoord_cylCoordInsert hn_pos]
        exact ⟨hy_cl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨hx_cl, hax_le⟩
        rw [closure_cylDomain hn_pos] at hx_cl
        obtain ⟨hlo, hhi⟩ := abs_le.mp hax_le
        refine ⟨(cylCrossProj x, axialCoord x), ⟨hx_cl, by linarith, by linarith⟩, ?_⟩
        simp [cylCoordInsert_cylCrossProj_axialCoord hn_pos]
    let S_ε : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ closure (cylDomain Ω) | |axialCoord x - a| ≤ R_ε ∧ r_ε ≤ q x}
    have hS_ε_compact : IsCompact S_ε := by
      have hq_cont_box : ContinuousOn q S_box :=
        hq_cont.mono (by rw [hS_box_eq]; exact fun _ hx ↦ hx.1)
      have hclosed_sub : IsClosed {x : S_box | r_ε ≤ q x.1} :=
        isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hq_cont_box)
      have hS_ε_eq : S_ε = Subtype.val '' {x : S_box | r_ε ≤ q x.1} := by
        ext x; simp only [S_ε, hS_box_eq, mem_image, mem_ofPred_eq, Subtype.exists]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3, rfl⟩
        · rintro ⟨_, ⟨h1, h2⟩, h3, rfl⟩; exact ⟨h1, h2, h3⟩
      rw [hS_ε_eq]
      exact ((isCompact_iff_isCompact_univ.mp hS_box_compact).of_isClosed_subset
        hclosed_sub (subset_univ _)).image continuous_subtype_val
    let K_ε : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc T₁ T₂ ×ˢ S_ε
    have hK_ε_compact : IsCompact K_ε := isCompact_Icc.prod hS_ε_compact
    have hK_ε_mem : (t₀, x₀) ∈ K_ε := by
      refine ⟨ht₀, hx₀_cl, ?_, ?_⟩
      · have : |axialCoord x₀ - a| + 1 ≤ R_ε := le_max_left _ _; linarith
      · have : r_ε ≤ q x₀ / 2 := min_le_right _ _; linarith
    have hw_cont_K : ContinuousOn (Function.uncurry w) K_ε := by
      have hsub1 : K_ε ⊆ univ ×ˢ closure (cylDomain Ω) := fun p hp ↦ ⟨trivial, hp.2.1⟩
      have hsub2 : Prod.snd '' K_ε ⊆ {x ∈ closure (cylDomain Ω) | 0 < q x} := by
        rintro _ ⟨p, hp, rfl⟩; exact ⟨hp.2.1, lt_of_lt_of_le hr_ε_pos hp.2.2.2⟩
      have h_expL : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-L * (p.1 - T₁))) K_ε :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn
      have h_uv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          Function.uncurry u p - Function.uncurry v p) K_ε :=
        (hu_cont.mono hsub1).sub (hv_cont.mono hsub1)
      have h_expΛ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (Λ * (p.1 - T₁))) K_ε :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn
      have h_h : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ h p.2) K_ε :=
        hh_cont.comp continuous_snd.continuousOn (fun p hp ↦ hsub2 ⟨p, hp, rfl⟩)
      exact ((h_expL.mul h_uv).sub continuousOn_const).sub
        (continuousOn_const.mul (h_expΛ.mul h_h))
    obtain ⟨⟨t_star, x_star⟩, hstar_K, hstar_max⟩ :=
      hK_ε_compact.exists_isMaxOn ⟨(t₀, x₀), hK_ε_mem⟩ hw_cont_K
    have hw_star_pos : 0 < w t_star x_star := lt_of_lt_of_le hw_t₀_pos (hstar_max hK_ε_mem)
    have hstar_cl : x_star ∈ closure (cylDomain Ω) := hstar_K.2.1
    have hstar_q_pos : 0 < q x_star := lt_of_lt_of_le hr_ε_pos hstar_K.2.2.2
    have hglobal_max : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), 0 < q x →
        w t x ≤ w t_star x_star := by
      intro t ht x hx hqx
      by_cases hax : |axialCoord x - a| ≤ R_ε
      · by_cases hqr : r_ε ≤ q x
        · exact hstar_max (show (t, x) ∈ K_ε from ⟨ht, hx, hax, hqr⟩)
        · exact (hw_outside_q t ht x hx hqx (le_of_not_ge hqr)).trans hw_star_pos.le
      · exact (hw_outside_ax t ht x hx hqx (le_of_not_ge hax)).trans hw_star_pos.le
    have hh_star_ge1 : 1 ≤ h x_star := by
      have := hh_coercive x_star hstar_cl hstar_q_pos
      nlinarith only [this, sq_nonneg (axialCoord x_star - a)]
    -- Case 1: rule out `t_star = T₁`
    have ht_star_gt : T₁ < t_star := by
      have hstar_t1 : T₁ ≤ t_star := hstar_K.1.1
      rcases eq_or_lt_of_le hstar_t1 with heq | hlt
      · exfalso
        have hwT1 : w T₁ x_star ≤ -ε * h x_star := by
          have hinit_star := hinit x_star hstar_cl
          dsimp [w, cylTestFn]
          simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
          linarith only [hinit_star]
        rw [← heq] at hw_star_pos
        nlinarith only [hwT1, hw_star_pos, hh_star_ge1, hε_pos]
      · exact hlt
    -- Case 2: rule out lateral boundary
    have hx_star_not_lat : x_star ∉ cylLateralBoundary Ω :=
      cylTestFn_not_lateral hn_pos hΩ hε_pos hstar_K.1 hstar_cl hstar_q_pos hq_nonneg
        hq_zero_iff hglobal_max (hu_c1 t_star x_star hstar_cl) (hu_lat t_star x_star)
        (hv_lat t_star x_star) (hh_lat x_star)
    have hx_star_D : x_star ∈ cylDomain Ω := by
      have hx_clΩ : cylCrossProj x_star ∈ closure Ω := by rwa [closure_cylDomain hn_pos] at hstar_cl
      have hx_Ω : cylCrossProj x_star ∈ Ω := by
        by_contra hnot
        have hfr : cylCrossProj x_star ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx_clΩ, hnot⟩
        exact hx_star_not_lat (mem_cylLateralBoundary_iff.mpr ⟨hn_pos, hfr⟩)
      exact mem_cylDomain_iff.mpr ⟨hn_pos, hx_Ω⟩
    -- Case 3: rule out interface `{axialCoord x = a}`
    have hax_star_ne : axialCoord x_star ≠ a :=
      cylTestFn_not_interface hn_pos hΩ hε_pos hstar_K.1 hx_star_D hq_nonneg hq_zero_iff
        hglobal_max (hu_c1 t_star x_star hstar_cl) (hv_iface t_star x_star hx_star_D)
        (hh_iface x_star hx_star_D)
    -- Case 4: interior PDE contradiction
    obtain ⟨hv_t, hv_c2, hv_pde⟩ := hv_int t_star x_star hx_star_D hax_star_ne
    obtain ⟨hh_c2, hh_pde⟩ := hh_int x_star hx_star_D hax_star_ne
    exact cylTestFn_interior_contra hΩ hM₀ hε_pos ht_star_gt hstar_K.1.2 hx_star_D hstar_q_pos
      hw_star_pos hh_star_ge1 hq_nonneg hq_zero_iff hglobal_max
      (hu_tdiff t_star x_star hstar_cl) (hu_c2 t_star x_star hx_star_D)
      (hu_pde t_star x_star hx_star_D) hv_t hv_c2 hv_pde hh_c2 hh_pde
      (hreact t_star hstar_K.1 x_star hx_star_D)
  -- Step 2: extend from `cylDomain Ω` to `closure (cylDomain Ω)` by continuity
  intro t ht x hx
  set C_bd : ℝ := Real.exp (L * (t - T₁)) * M₀
  by_contra hlt
  push Not at hlt
  have hg_cont : ContinuousOn (fun z ↦ u t z - v t z) (closure (cylDomain Ω)) := by
    have h1 : ContinuousOn (fun z ↦ Function.uncurry u (t, z)) (closure (cylDomain Ω)) :=
      hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz ↦ ⟨trivial, hz⟩)
    have h2 : ContinuousOn (fun z ↦ Function.uncurry v (t, z)) (closure (cylDomain Ω)) :=
      hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz ↦ ⟨trivial, hz⟩)
    exact h1.sub h2
  have hnhds : ∀ᶠ z in 𝓝[closure (cylDomain Ω)] x, C_bd < u t z - v t z :=
    (hg_cont.continuousWithinAt hx).eventually (lt_mem_nhds hlt)
  obtain ⟨U, hU_open, hxU, hU_sub⟩ := mem_nhdsWithin.mp hnhds
  obtain ⟨z, hzU, hzD⟩ := mem_closure_iff_nhds.mp hx U (hU_open.mem_nhds hxU)
  have hgt : C_bd < u t z - v t z := hU_sub ⟨hzU, subset_closure hzD⟩
  linarith [hint_bound t ht z hzD]

end UnifiedFiniteTimeComparison

section BistableReactionProperties

private lemma bistable_tail_antitone_and_lipschitz {f : ℝ → ℝ} {θ : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) :
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      AntitoneOn f (Icc 0 (2 * δ)) ∧ AntitoneOn f (Icc (1 - 2 * δ) 1)) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → b ≤ a →
      f a - f b ≤ L * (a - b)) := by
  obtain ⟨_, _, hf_c2, _, _, hd0, hd1, _, _, _⟩ := isAdmissibleInvadingBistable_iff.mp hf
  have hf_c1 : ContDiffOn ℝ 1 f (Icc 0 1) := hf_c2.of_le one_le_two
  have hcont_d : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hf_diff_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f s ∧
      deriv f s = derivWithin f (Icc 0 1) s := fun s hs ↦ by
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hd := (hf_c1.differentiableOn one_ne_zero).differentiableAt hnhds
    exact ⟨hd, (derivWithin_of_mem_nhds hnhds).symm⟩
  constructor
  · have hev0 : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, derivWithin f (Icc 0 1) s < 0 :=
      (hcont_d.continuousWithinAt ⟨le_rfl, zero_le_one⟩).eventually (gt_mem_nhds hd0)
    have hev1 : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 1, derivWithin f (Icc 0 1) s < 0 :=
      (hcont_d.continuousWithinAt ⟨zero_le_one, le_rfl⟩).eventually (gt_mem_nhds hd1)
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhdsWithin_iff.mp hev0
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp hev1
    set δ : ℝ := min (1 / 8 : ℝ) (min (r₀ / 4) (r₁ / 4))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h2δ_le_r0 : 2 * δ < r₀ := by
      have : δ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have h2δ_le_r1 : 2 * δ < r₁ := by
      have : δ ≤ r₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hanti0 : AntitoneOn f (Icc 0 (2 * δ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 * δ))
        (hf_c1.continuousOn.mono fun s hs ↦ ⟨hs.1, by linarith [hs.2, hδ_lt]⟩)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hf_diff_Ioo s ⟨hs.1, by linarith [hs.2, hδ_lt]⟩).1.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hmem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, hδ_lt]⟩
          rw [(hf_diff_Ioo s hmem).2]
          have hball : s ∈ ball (0 : ℝ) r₀ := by
            rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
            linarith [hs.2, h2δ_le_r0]
          exact (hr₀ ⟨hball, hmem.1.le, hmem.2.le⟩).le)
    have hanti1 : AntitoneOn f (Icc (1 - 2 * δ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (1 - 2 * δ) 1)
        (hf_c1.continuousOn.mono fun s hs ↦ ⟨by linarith [hs.1, hδ_lt], hs.2⟩)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hf_diff_Ioo s ⟨by linarith [hs.1, hδ_lt], hs.2⟩).1.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hmem : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1, hδ_lt], hs.2⟩
          rw [(hf_diff_Ioo s hmem).2]
          have hball : s ∈ ball (1 : ℝ) r₁ := by
            rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
            linarith [hs.1, h2δ_le_r1]
          exact (hr₁ ⟨hball, hmem.1.le, hmem.2.le⟩).le)
    exact ⟨δ, hδ_pos, hδ_lt, hanti0, hanti1⟩
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
    refine ⟨max B 0, le_max_right B 0, fun a b ha hb hba ↦ ?_⟩
    set L : ℝ := max B 0
    have hanti : AntitoneOn (fun s : ℝ ↦ f s - L * s) (Icc b a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc b a)
        ((hf_c1.continuousOn.mono fun s (hs : s ∈ Icc b a) ↦
          ⟨hb.1.trans hs.1, hs.2.trans ha.2⟩).sub (continuous_const.mul continuous_id).continuousOn)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hmem : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hb.1 hs.1, lt_of_lt_of_le hs.2 ha.2⟩
          exact ((hf_diff_Ioo s hmem).1.sub
            ((differentiableAt_id).const_mul L)).differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hmem : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hb.1 hs.1, lt_of_lt_of_le hs.2 ha.2⟩
          have hd_sub : HasDerivAt (fun t : ℝ ↦ f t - L * t) (deriv f s - L) s := by
            simpa using (hf_diff_Ioo s hmem).1.hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul L)
          rw [hd_sub.deriv, (hf_diff_Ioo s hmem).2]
          have hbd : |derivWithin f (Icc 0 1) s| ≤ B := by
            simpa [Real.norm_eq_abs] using hB s ⟨hmem.1.le, hmem.2.le⟩
          linarith [le_abs_self (derivWithin f (Icc 0 1) s), le_max_left B 0])
    have hle := hanti ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
    dsimp at hle
    linarith

private lemma isEntireCylSubsol_timeShift {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireCylSubsol Ω k f u) (τ : ℝ) :
    IsEntireCylSubsol Ω k f (fun t x ↦ u (t - τ) x) := by
  obtain ⟨hu_cont, hu_tdiff, hu_c1, hu_c2, hu_pde, hu_lat⟩ := isEntireCylSubsol_iff.mp hu
  refine isEntireCylSubsol_iff.mpr ⟨?_, ?_, fun t x hx ↦ hu_c1 (t - τ) x hx,
    fun t x hx ↦ hu_c2 (t - τ) x hx, ?_, fun t x hx ν' hν' ↦ hu_lat (t - τ) x hx ν' hν'⟩
  · have hshift : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1 - τ, p.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    exact hu_cont.comp hshift.continuousOn (fun p hp ↦ ⟨trivial, hp.2⟩)
  · intro t x hx
    exact ((hu_tdiff (t - τ) x hx).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const τ)).differentiableAt
  · intro t x hx
    have hdt : HasDerivAt (fun s : ℝ ↦ u (s - τ) x) (deriv (fun s ↦ u s x) (t - τ)) t := by
      simpa [Function.comp_def] using (hu_tdiff (t - τ) x (subset_closure hx)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const τ)
    rw [hdt.deriv]
    exact hu_pde (t - τ) x hx

end BistableReactionProperties

section AncientComparisonAssembly

variable {n : ℕ}

private lemma ancient_cyl_comparison_unified (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {a : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSubsol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hdom_u : AsymptoticallyDominatedByWave Ω φ c u)
    (hv : IsCylInterfaceParabolicSupersol Ω a k f v)
    (hb_v : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v t x ∈ Icc 0 1)
    (hdom_v : AsymptoticallyDominatesWave Ω φ c v) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ v t x := by
  obtain ⟨⟨δ, hδ_pos, _, hanti0, hanti1⟩, ⟨L, hL_nonneg, hLip⟩⟩ :=
    bistable_tail_antitone_and_lipschitz hf
  obtain ⟨hc_pos, hφ_diff, _, _, _, hφ_dpos, hφ_bot, hφ_top⟩ :=
    isPosInvadingBistableWave_iff.mp hφ
  have hφ_smono : StrictMono φ := strictMono_of_deriv_pos hφ_dpos
  have hdom_u' := asymptoticallyDominatedByWave_iff.mp hdom_u
  have hdom_v' := asymptoticallyDominatesWave_iff.mp hdom_v
  -- First prove `u (t - τ) x ≤ v t x` for every positive time shift `τ > 0`
  have hshift_le : ∀ τ : ℝ, 0 < τ →
      ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u (t - τ) x ≤ v t x := by
    intro τ hτ_pos
    let u_τ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ u (t - τ) x
    have hu_τ : IsEntireCylSubsol Ω k f u_τ := isEntireCylSubsol_timeShift hu τ
    have hb_uτ : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u_τ t x ∈ Icc 0 1 :=
      fun t x hx ↦ hb_u (t - τ) x hx
    have hback_sup : ∀ η : ℝ, 0 < η →
        ∃ T_η : ℝ, ∀ t ≤ T_η, ∀ x ∈ closure (cylDomain Ω), u_τ t x - v t x ≤ η := by
      intro η hη
      obtain ⟨T₁, hT₁⟩ := hdom_u' (η / 2) (half_pos hη)
      obtain ⟨T₂, hT₂⟩ := hdom_v' (η / 2) (half_pos hη)
      refine ⟨min (T₁ + τ) T₂, fun t ht x hx ↦ ?_⟩
      have hu_le := hT₁ (t - τ) (by linarith [min_le_left (T₁ + τ) T₂]) x hx
      have hv_ge := hT₂ t (ht.trans (min_le_right _ _)) x hx
      have hφ_le : φ (axialCoord x + c * (t - τ)) ≤ φ (axialCoord x + c * t) :=
        hφ_smono.monotone (by nlinarith [hc_pos, hτ_pos])
      dsimp [u_τ]
      linarith
    have hback_mono : ∃ T₀ : ℝ, ∀ t ≤ T₀, ∀ x ∈ closure (cylDomain Ω),
        v t x < u_τ t x → f (u_τ t x) ≤ f (v t x) := by
      obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp (hφ_bot.eventually (gt_mem_nhds hδ_pos))
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
        (hφ_top.eventually (lt_mem_nhds (by linarith : (1 - δ : ℝ) < 1)))
      set M : ℝ := max (|M₁| + 1) (|M₂| + 1)
      have hnegM_le : -M ≤ M₁ := by
        have : |M₁| + 1 ≤ M := le_max_left _ _; linarith [neg_abs_le M₁]
      have hM₂_le : M₂ ≤ M := by
        have : |M₂| + 1 ≤ M := le_max_right _ _; linarith [le_abs_self M₂]
      let gap : ℝ → ℝ := fun z ↦ φ z - φ (z - c * τ)
      have hgap_cont : Continuous gap :=
        hφ_diff.continuous.sub (hφ_diff.continuous.comp (continuous_id.sub continuous_const))
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      obtain ⟨z_min, _, hz_min_le⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr (by linarith : -M ≤ M)) hgap_cont.continuousOn
      set m_τ : ℝ := gap z_min
      have hm_τ_pos : 0 < m_τ :=
        sub_pos.mpr (hφ_smono (by nlinarith [hc_pos, hτ_pos]))
      set ε₀ : ℝ := min (δ / 2) (m_τ / 4)
      have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ_pos) (by positivity)
      obtain ⟨T₁, hT₁⟩ := hdom_u' ε₀ hε₀_pos
      obtain ⟨T₂, hT₂⟩ := hdom_v' ε₀ hε₀_pos
      refine ⟨min (T₁ + τ) T₂, fun t ht x hx hlt ↦ ?_⟩
      have hu_le := hT₁ (t - τ) (by linarith [min_le_left (T₁ + τ) T₂]) x hx
      have hv_ge := hT₂ t (ht.trans (min_le_right _ _)) x hx
      set z : ℝ := axialCoord x + c * t
      have hshift_z : axialCoord x + c * (t - τ) = z - c * τ := by dsimp [z]; ring
      rw [hshift_z] at hu_le
      have hε₀_δ : ε₀ ≤ δ / 2 := min_le_left _ _
      have hε₀_m : ε₀ ≤ m_τ / 4 := min_le_right _ _
      by_cases hz_low : z < -M
      · have hφz : φ z < δ := hM₁ z (by linarith)
        have hφ_shift : φ (z - c * τ) < δ :=
          (hφ_smono (by nlinarith [hc_pos, hτ_pos])).trans hφz
        have hu_ub : u_τ t x ≤ 2 * δ := by dsimp [u_τ]; linarith
        exact hanti0 ⟨(hb_v t x hx).1, by linarith⟩ ⟨(hb_uτ t x hx).1, hu_ub⟩ hlt.le
      · by_cases hz_high : M < z
        · have hφz : 1 - δ < φ z := hM₂ z (by linarith)
          have hv_lb : 1 - 2 * δ ≤ v t x := by linarith
          exact hanti1 ⟨hv_lb, (hb_v t x hx).2⟩ ⟨by linarith, (hb_uτ t x hx).2⟩ hlt.le
        · exfalso
          have hgap_ge : m_τ ≤ φ z - φ (z - c * τ) :=
            hz_min_le ⟨le_of_not_gt hz_low, le_of_not_gt hz_high⟩
          dsimp [u_τ] at hlt
          linarith
    obtain ⟨T₀, hT₀⟩ := hback_mono
    have hback_le : ∀ s ≤ T₀, ∀ x ∈ closure (cylDomain Ω), u_τ s x ≤ v s x := by
      intro s hs x hx
      by_contra hgt
      push Not at hgt
      set η : ℝ := (u_τ s x - v s x) / 2
      have hη_pos : 0 < η := half_pos (sub_pos.mpr hgt)
      obtain ⟨T_η, hT_η⟩ := hback_sup η hη_pos
      set T₁ : ℝ := min T_η s
      have hcomp := finiteTime_cyl_comparison hn hΩ hk hu_τ hb_uτ hv hb_v
        le_rfl hη_pos.le
        (fun y hy ↦ hT_η T₁ (min_le_left _ _) y hy)
        (fun t' ht' y hy hlt ↦ by linarith [hT₀ t' ht'.2 y (subset_closure hy) hlt])
        s ⟨min_le_right _ _, hs⟩ x hx
      simp only [zero_mul, Real.exp_zero, one_mul] at hcomp
      dsimp [η] at hcomp
      linarith
    intro t x hx
    by_cases ht : t ≤ T₀
    · exact hback_le t ht x hx
    · push Not at ht
      have hcomp := finiteTime_cyl_comparison hn hΩ hk hu_τ hb_uτ hv hb_v
        hL_nonneg le_rfl
        (fun y hy ↦ sub_nonpos.mpr (hback_le T₀ le_rfl y hy))
        (fun t' _ y hy hlt ↦ hLip _ _ (hb_uτ t' y (subset_closure hy))
          (hb_v t' y (subset_closure hy)) hlt.le)
        t ⟨ht.le, le_rfl⟩ x hx
      simp only [mul_zero] at hcomp
      linarith
  -- Send `τ → 0⁺` using time continuity of `u`
  intro t x hx
  have hu_tdiff := (isEntireCylSubsol_iff.mp hu).2.1 t x hx
  have htend : Tendsto (fun τ : ℝ ↦ u (t - τ) x) (𝓝[>] (0 : ℝ)) (𝓝 (u t x)) := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ u (t - τ) x) 0 := by
      have h1 : ContinuousAt (fun s : ℝ ↦ u s x) (t - 0) := by
        simpa using hu_tdiff.continuousAt
      exact h1.comp (continuous_const.sub continuous_id).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun τ hτ ↦ hshift_le τ hτ t x hx)

/-- **Berestycki–Hamel–Matano ancient cylindrical comparison principle (in Lean with standard
axioms):** for `n ≥ 2`,
a smooth connected cross-section `Ω`, an admissible invading bistable nonlinearity `f`, a positive
invading bistable wave `(φ, c)`, and a localized `C¹` cylindrical drift `k`, any `[0, 1]`-valued
entire cylindrical subsolution `u` asymptotically dominated by `(φ, c)` as `t → -∞` satisfies
`u t x ≤ v t x` for every `[0, 1]`-valued entire cylindrical supersolution `v` and `u t x ≤ W x`
for every `[0, 1]`-valued `a`-interface stationary supersolution `W` that asymptotically dominates
`(φ, c)` as `t → -∞`. -/
theorem bhm_ancientCylindrical_comparison_proof
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSubsol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hdom_u : AsymptoticallyDominatedByWave Ω φ c u) :
    (∀ v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      IsEntireCylSupersol Ω k f v →
      (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v t x ∈ Icc 0 1) →
      AsymptoticallyDominatesWave Ω φ c v →
      ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ v t x) ∧
    (∀ (a : ℝ) (W : EuclideanSpace ℝ (Fin n) → ℝ),
      IsInterfaceStationarySupersol Ω a k f W →
      (∀ x ∈ closure (cylDomain Ω), W x ∈ Icc 0 1) →
      AsymptoticallyDominatesWave Ω φ c (fun _ x ↦ W x) →
      ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ W x) := by
  have hn_pos : 0 < n := by omega
  have hΩ_bdd : IsSmoothBoundedDomain Ω := (isSmoothConnectedDomain_iff.mp hΩ).1
  refine ⟨fun v hv hb_v hdom_v ↦ ?_, fun a W hW hb_W hdom_W ↦ ?_⟩
  · exact ancient_cyl_comparison_unified hn hΩ_bdd hf hφ hk hu hb_u hdom_u
      (isCylInterfaceParabolicSupersol_of_isEntireCylSupersol hn_pos hv) hb_v hdom_v
  · exact ancient_cyl_comparison_unified hn hΩ_bdd hf hφ hk hu hb_u hdom_u
      (isCylInterfaceParabolicSupersol_of_isInterfaceStationarySupersol hW)
      (fun _ x hx ↦ hb_W x hx) hdom_W

end AncientComparisonAssembly

end TauCeti.PDE

end
