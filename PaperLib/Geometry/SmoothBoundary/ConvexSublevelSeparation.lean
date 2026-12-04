module

public import PaperLib.Geometry.SmoothBoundary.LevelSetSeparation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Convex Sublevel Separation and Radial Sphere Homeomorphism

This module establishes topological and differential-geometric properties of convex sets and
regular sublevel sets of $C^1$/$C^2$ convex functions in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`):

1. **Boundary sphere homeomorphism (`SmoothBoundary.convex_frontier_homeomorph_sphere`,
   `SmoothBoundary.isConnected_frontier_of_convex`)**: for any nonempty bounded open convex set
   `U ⊆ ℝⁿ` (`n ≥ 2`), radial projection from any `x₀ ∈ U` is a homeomorphism
   `frontier U ≃ₜ Metric.sphere 0 1`, making `frontier U` compact and connected.
2. **Hessian positivity and strict convexity (`SmoothBoundary.strictConvexOn_of_hessianBilin_pos`,
   `SmoothBoundary.critical_unique_of_hessianBilin_pos`)**: positive definiteness of the
   second Fréchet derivative on a convex set implies strict convexity and uniqueness of critical
   points.
3. **Convex sublevel separation (`SmoothBoundary.convex_sublevel_separation`)**: a bounded open
   convex domain `M` and a convex `C¹` function `q` whose boundary values strictly exceed `t`
   and interior minimum is `< t` determine a regular level hypersurface `S = M ∩ {q = t}`
   equal to a connected component of `{q = t}` with `levelSetEnclosed S = M ∩ {q < t}`.
4. **Sphere witness (`SmoothBoundary.levelSetEnclosed_sphere`)**: non-vacuity computation
   showing `levelSetEnclosed (Metric.sphere 0 1) = Metric.ball 0 1` in `ℝ²`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace SmoothBoundary

section ConvexGeometry

variable {n : ℕ}

private lemma combo_mem_open_convex {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {x₀ y : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ U) (hy : y ∈ closure U) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) • x₀ + θ • y ∈ U := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simpa using hx₀
  · obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
    have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
    set δ : ℝ := ((1 - θ) / θ) * r
    have hδ : 0 < δ := by positivity
    obtain ⟨w, hw_ball, hw_U⟩ := _root_.mem_closure_iff.mp hy (Metric.ball y δ)
      Metric.isOpen_ball (Metric.mem_ball_self hδ)
    have hz_ball : x₀ + (θ / (1 - θ)) • (y - w) ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hwy : ‖y - w‖ < δ := by
        rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw_ball
      calc (θ / (1 - θ)) * ‖y - w‖
          < (θ / (1 - θ)) * δ := mul_lt_mul_of_pos_left hwy (by positivity)
        _ = r := by dsimp [δ]; field_simp [h1mθ.ne', hθ_pos.ne']
    have hz_U : x₀ + (θ / (1 - θ)) • (y - w) ∈ U := hr_sub hz_ball
    have hcombo : (1 - θ) • x₀ + θ • y =
        (1 - θ) • (x₀ + (θ / (1 - θ)) • (y - w)) + θ • w := by
      rw [smul_add, smul_smul]
      have hmul : (1 - θ) * (θ / (1 - θ)) = θ := by field_simp [h1mθ.ne']
      rw [hmul, smul_sub]
      abel
    rw [hcombo]
    exact hU_conv hz_U hw_U h1mθ.le hθ_pos.le (by ring)

/-- Radial projection from any interior point `x₀ ∈ U` of a nonempty bounded open convex set
`U ⊆ ℝⁿ` gives a homeomorphism `frontier U ≃ₜ Metric.sphere (0 : ℝⁿ) 1`. -/
theorem convex_frontier_homeomorph_sphere {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) :
    Nonempty (frontier U ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall x₀
  set R : ℝ := max R₀ r + 1
  have hU_sub_R : U ⊆ Metric.ball x₀ R := fun y hy ↦ by
    have h1 : dist y x₀ ≤ R₀ := by simpa [Metric.mem_closedBall] using hR₀ hy
    rw [Metric.mem_ball]
    linarith [le_max_left R₀ r]
  have hfr_dist_ge : ∀ y ∈ frontier U, r ≤ ‖y - x₀‖ := fun y hy ↦ by
    by_contra! hlt
    have hyU : y ∈ U := hr_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    exact hy.2 (hU_open.interior_eq.symm ▸ hyU)
  let f : frontier U → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y ↦
    ⟨‖(y : EuclideanSpace ℝ (Fin n)) - x₀‖⁻¹ •
        ((y : EuclideanSpace ℝ (Fin n)) - x₀), by
      have hpos : 0 < ‖(y : EuclideanSpace ℝ (Fin n)) - x₀‖ :=
        lt_of_lt_of_le hr_pos (hfr_dist_ge y.1 y.2)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hpos.le), inv_mul_cancel₀ hpos.ne']⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hval : Continuous (fun y : frontier U ↦ (y : EuclideanSpace ℝ (Fin n)) - x₀) :=
      continuous_subtype_val.sub continuous_const
    have hnorm_inv :
        Continuous (fun y : frontier U ↦ ‖(y : EuclideanSpace ℝ (Fin n)) - x₀‖⁻¹) := by
      refine Continuous.inv₀ hval.norm fun y ↦ ?_
      exact (lt_of_lt_of_le hr_pos (hfr_dist_ge y.1 y.2)).ne'
    exact hnorm_inv.smul hval
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hfeq
    have hdir :
        ‖y₁.1 - x₀‖⁻¹ • (y₁.1 - x₀) =
          ‖y₂.1 - x₀‖⁻¹ • (y₂.1 - x₀) :=
      congrArg Subtype.val hfeq
    set t₁ : ℝ := ‖y₁.1 - x₀‖
    set t₂ : ℝ := ‖y₂.1 - x₀‖
    have ht₁ : 0 < t₁ := lt_of_lt_of_le hr_pos (hfr_dist_ge y₁.1 y₁.2)
    have ht₂ : 0 < t₂ := lt_of_lt_of_le hr_pos (hfr_dist_ge y₂.1 y₂.2)
    have heq_ray :
        ∀ y ∈ frontier U,
          y = x₀ + ‖y - x₀‖ • (‖y - x₀‖⁻¹ • (y - x₀)) := by
      intro y hy
      have hpos : 0 < ‖y - x₀‖ := lt_of_lt_of_le hr_pos (hfr_dist_ge y hy)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      abel
    have hcombo_eq : ∀ a b u : EuclideanSpace ℝ (Fin n), ∀ sa sb : ℝ,
        0 < sb → a = x₀ + sa • u → b = x₀ + sb • u →
        a = (1 - sa / sb) • x₀ + (sa / sb) • b := by
      intro a b u sa sb hsb ha hb
      have hsub_b : b - x₀ = sb • u := by rw [hb, add_sub_cancel_left]
      have hu : u = sb⁻¹ • (b - x₀) := by
        rw [hsub_b, smul_smul, inv_mul_cancel₀ hsb.ne', one_smul]
      have hsmul : sa • u = (sa / sb) • (b - x₀) := by
        rw [hu, smul_smul, div_eq_mul_inv]
      rw [ha, hsmul, smul_sub, sub_smul, one_smul]
      abel
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hy₁_eq := hcombo_eq y₁.1 y₂.1
          (‖y₂.1 - x₀‖⁻¹ • (y₂.1 - x₀)) t₁ t₂ ht₂
          (by rw [← hdir]; exact heq_ray y₁.1 y₁.2) (heq_ray y₂.1 y₂.2)
        have hy₁_U : y₁.1 ∈ U := by
          rw [hy₁_eq]
          exact combo_mem_open_convex hU_open hU_conv hx₀ y₂.2.1 (div_nonneg ht₁.le ht₂.le)
            ((div_lt_one ht₂).mpr hlt)
        exact y₁.2.2 (hU_open.interior_eq.symm ▸ hy₁_U)
      · have hy₂_eq := hcombo_eq y₂.1 y₁.1
          (‖y₁.1 - x₀‖⁻¹ • (y₁.1 - x₀)) t₂ t₁ ht₁
          (by rw [hdir]; exact heq_ray y₂.1 y₂.2) (heq_ray y₁.1 y₁.2)
        have hy₂_U : y₂.1 ∈ U := by
          rw [hy₂_eq]
          exact combo_mem_open_convex hU_open hU_conv hx₀ y₁.2.1 (div_nonneg ht₂.le ht₁.le)
            ((div_lt_one ht₁).mpr hgt)
        exact y₂.2.2 (hU_open.interior_eq.symm ▸ hy₂_U)
    apply Subtype.ext
    have heq_y1 := heq_ray y₁.1 y₁.2
    have heq_y2 := heq_ray y₂.1 y₂.2
    change y₁.1 = x₀ + t₁ • (‖y₁.1 - x₀‖⁻¹ • (y₁.1 - x₀)) at heq_y1
    change y₂.1 = x₀ + t₂ • (‖y₂.1 - x₀‖⁻¹ • (y₂.1 - x₀)) at heq_y2
    rw [heq_y1, heq_y2, hdir, ht_eq]
  have hf_surj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ x₀ + t • u ∈ U}
    have hA_ne : A.Nonempty := ⟨0, le_rfl, by simpa using hx₀⟩
    have hA_bdd : BddAbove A := ⟨R, fun t ⟨ht0, htu⟩ ↦ by
      have hdist : dist (x₀ + t • u) x₀ < R := hU_sub_R htu
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, hu_norm,
        mul_one] at hdist
      exact hdist.le⟩
    set ρ_u : ℝ := sSup A
    have hρ_ge : r / 2 ≤ ρ_u := by
      refine le_csSup hA_bdd ⟨by positivity, hr_sub ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
      linarith
    have hρ_pos : 0 < ρ_u := lt_of_lt_of_le (by positivity) hρ_ge
    have hpt_not_U : x₀ + ρ_u • u ∉ U := by
      intro hmem
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open (x₀ + ρ_u • u) hmem
      have hmem2 : x₀ + (ρ_u + δ / 2) • u ∈ U := by
        refine hδ_sub ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff :
            (x₀ + (ρ_u + δ / 2) • u) - (x₀ + ρ_u • u) = (δ / 2) • u := by module
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
        linarith
      have hle : ρ_u + δ / 2 ≤ ρ_u := le_csSup hA_bdd ⟨by linarith, hmem2⟩
      linarith
    have hpt_cl : x₀ + ρ_u • u ∈ closure U := by
      rw [_root_.mem_closure_iff]
      intro V hV_open hV_mem
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hV_open (x₀ + ρ_u • u) hV_mem
      obtain ⟨s, hsA, hs_gt⟩ :=
        exists_lt_of_lt_csSup hA_ne (sub_lt_self ρ_u (half_pos hε_pos))
      refine ⟨x₀ + s • u, hε_sub ?_, hsA.2⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (x₀ + s • u) - (x₀ + ρ_u • u) = (s - ρ_u) • u := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
      have hs_le : s ≤ ρ_u := le_csSup hA_bdd hsA
      rw [abs_of_nonpos (sub_nonpos.mpr hs_le)]
      linarith
    have hpt_fr : x₀ + ρ_u • u ∈ frontier U :=
      ⟨hpt_cl, fun h ↦ hpt_not_U (hU_open.interior_eq ▸ h)⟩
    refine ⟨⟨x₀ + ρ_u • u, hpt_fr⟩, Subtype.ext ?_⟩
    dsimp [f]
    have hsub : (x₀ + ρ_u • u) - x₀ = ρ_u • u := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hρ_pos.le, hu_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hρ_pos.ne', one_smul]
  have : CompactSpace (frontier U) :=
    isCompact_iff_compactSpace.mp
      (hU_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  exact ⟨(hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩))⟩

/-- The frontier of any nonempty bounded open convex set `U ⊆ ℝⁿ` (`n ≥ 2`) is compact and
connected. -/
theorem isConnected_frontier_of_convex (hn : 2 ≤ n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) :
    IsCompact (frontier U) ∧ IsConnected (frontier U) := by
  have hfr_cpt : IsCompact (frontier U) :=
    hU_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨e⟩ := convex_frontier_homeomorph_sphere hU_open hU_bdd hU_conv hx₀
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : Cardinal) =
        Module.rank ℝ (EuclideanSpace ℝ (Fin n)) :=
      Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin n))
    rw [← hfr, hfin]
    exact_mod_cast (by omega : 1 < n)
  have hsphere_conn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isConnected_iff_connectedSpace.mp hsphere_conn
  have : ConnectedSpace (frontier U) := e.symm.surjective.connectedSpace e.symm.continuous
  exact ⟨hfr_cpt, isConnected_iff_connectedSpace.mpr inferInstance⟩

/-- Positive definiteness of the Hessian bilinear form of a `C²` function `q` on a convex set `M`
implies `StrictConvexOn ℝ M q`. -/
theorem strictConvexOn_of_hessianBilin_pos {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_conv : Convex ℝ M) {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContDiff ℝ 2 q)
    (hpos : ∀ x ∈ M, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ q) x v v) :
    StrictConvexOn ℝ M q := by
  rw [StrictConvexOn]
  refine ⟨hM_conv, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • y
  let g : ℝ → ℝ := fun t ↦ q (γ t)
  have hγ_cd : ContDiff ℝ 2 γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ 2 g := hq.comp hγ_cd
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M := fun t ht ↦
    hM_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have hfun : γ = fun s : ℝ ↦ x + s • (y - x) := by
      funext s; dsimp [γ]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [hfun]
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hg_deriv1 : ∀ t : ℝ, deriv g t = fderiv ℝ q (γ t) (y - x) := fun t ↦
    ((hq.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hg_deriv2 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv g) t := fun t ht ↦ by
    have hfun : deriv g = fun s ↦ fderiv ℝ q (γ s) (y - x) := funext hg_deriv1
    have hq1 : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (m := 1) (by norm_num)
    have hfd_at : HasDerivAt (fun s ↦ fderiv ℝ q (γ s))
        (fderiv ℝ (fderiv ℝ q) (γ t) (y - x)) t :=
      (hq1.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hclm := hfd_at.clm_apply (hasDerivAt_const t (y - x))
    rw [hfun, hclm.deriv]
    simp only [map_zero, add_zero]
    exact hpos (γ t) (hγ_mem t (Ioo_subset_Icc_self ht)) (y - x) (sub_ne_zero.mpr hxy.symm)
  have hderiv_mono : StrictMonoOn (deriv g) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · exact (hg_cd.continuous_deriv (by simp)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact hg_deriv2 t ht
  have hg_strict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine (hderiv_mono.mono fun _ ht ↦ ?_).strictConvexOn_of_deriv
      (convex_Icc 0 1) hg_cd.continuous.continuousOn
    rw [interior_Icc] at ht
    exact Ioo_subset_Icc_self ht
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hineq := hg_strict.2 h0_mem h1_mem (by norm_num) ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hγ_arg : γ (a * (0 : ℝ) + b * (1 : ℝ)) = a • x + b • y := by
    simp only [γ, mul_zero, mul_one, zero_add, ha_eq]
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  simpa only [g, hγ_arg, hγ0, hγ1, smul_eq_mul] using hineq

/-- On a convex set `M`, if `q ∈ C²` has positive definite Hessian bilinear form everywhere on
`M` and `gradient q x₀ = 0` at `x₀ ∈ M`, then `x₀` is the unique critical point and strict
global minimum of `q` on `M`. -/
theorem critical_unique_of_hessianBilin_pos {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_conv : Convex ℝ M) {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContDiff ℝ 2 q)
    (hpos : ∀ x ∈ M, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ q) x v v)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ M) (hgrad0 : gradient q x₀ = 0) :
    ∀ x ∈ M, x ≠ x₀ → q x₀ < q x ∧ gradient q x ≠ 0 := by
  intro x hx hxne
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x₀ + t • x
  let g : ℝ → ℝ := fun t ↦ q (γ t)
  have hγ_cd : ContDiff ℝ 2 γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ 2 g := hq.comp hγ_cd
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M := fun t ht ↦
    hM_conv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - x₀) t := fun t ↦ by
    have hfun : γ = fun s : ℝ ↦ x₀ + s • (x - x₀) := by
      funext s; dsimp [γ]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [hfun]
    simpa using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
  have hg_deriv1 : ∀ t : ℝ, deriv g t = fderiv ℝ q (γ t) (x - x₀) := fun t ↦
    ((hq.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hderiv_mono : StrictMonoOn (deriv g) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (hg_cd.continuous_deriv (by simp)).continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hfun : deriv g = fun s ↦ fderiv ℝ q (γ s) (x - x₀) := funext hg_deriv1
    have hq1 : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (m := 1) (by norm_num)
    have hfd_at : HasDerivAt (fun s ↦ fderiv ℝ q (γ s))
        (fderiv ℝ (fderiv ℝ q) (γ t) (x - x₀)) t :=
      (hq1.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hclm := hfd_at.clm_apply (hasDerivAt_const t (x - x₀))
    rw [hfun, hclm.deriv]
    simp only [map_zero, add_zero]
    exact hpos (γ t) (hγ_mem t (Ioo_subset_Icc_self ht)) (x - x₀) (sub_ne_zero.mpr hxne)
  have hg_deriv_0 : deriv g 0 = 0 := by
    rw [hg_deriv1 0]
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hfd0 := (hasGradientAt_iff_hasFDerivAt.mp
      (hq.differentiable (by simp) x₀).hasGradientAt).fderiv
    rw [hγ0, hfd0, hgrad0, map_zero, zero_apply]
  have hderiv_pos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < deriv g t := fun t ht ↦ by
    rw [← hg_deriv_0]
    exact hderiv_mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hg_mono : StrictMonoOn g (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg_cd.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hderiv_pos t ⟨ht.1, ht.2.le⟩
  have hlt_q : q x₀ < q x := by
    have h := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
    simpa [g, γ] using h
  have hgrad_ne : gradient q x ≠ 0 := by
    intro hgx0
    have hderiv1 : deriv g 1 = 0 := by
      rw [hg_deriv1 1]
      have hγ1 : γ 1 = x := by simp [γ]
      have hfd1 := (hasGradientAt_iff_hasFDerivAt.mp
        (hq.differentiable (by simp) x).hasGradientAt).fderiv
      rw [hγ1, hfd1, hgx0, map_zero, zero_apply]
    have hpos1 := hderiv_pos 1 ⟨zero_lt_one, le_rfl⟩
    linarith
  exact ⟨hlt_q, hgrad_ne⟩

end ConvexGeometry

section ConvexSublevel

variable {n : ℕ}

/-- **Convex sublevel separation**: given a bounded open convex domain `M ⊆ ℝⁿ` (`n ≥ 2`),
`x₀ ∈ M`, a convex `C¹` function `q` on `M`, and a level `t` with `q x₀ < t`, `t < q` on
`frontier M`, and `∇q ≠ 0` on `S := M ∩ {q = t}`:
1. `U := M ∩ {q < t}` is nonempty, open, bounded, convex, and connected, with `closure U ⊆ M`
   and `frontier U = S`;
2. `S` is nonempty, compact, and connected, and for every `y₀ ∈ S`,
   `S = connectedComponentIn {z | q z = t} y₀`;
3. `U = levelSetEnclosed S`. -/
theorem convex_sublevel_separation (hn : 2 ≤ n) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ M)
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContDiff ℝ 1 q) (hq_conv : ConvexOn ℝ M q)
    {t : ℝ} (hq_min : q x₀ < t) (hq_bd : ∀ y ∈ frontier M, t < q y)
    (hq_grad : ∀ x ∈ M ∩ {z | q z = t}, gradient q x ≠ 0) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := M ∩ {z | q z < t}
    let S : Set (EuclideanSpace ℝ (Fin n)) := M ∩ {z | q z = t}
    x₀ ∈ U ∧ IsOpen U ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧ IsConnected U ∧
      closure U ⊆ M ∧ frontier U = S ∧ S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧
      (∀ y₀ ∈ S, S = connectedComponentIn {z | q z = t} y₀) ∧ U = levelSetEnclosed S := by
  intro U S
  have hx₀_U : x₀ ∈ U := ⟨hx₀, hq_min⟩
  have hU_open : IsOpen U := hM_open.inter (isOpen_lt hq.continuous continuous_const)
  have hU_bdd : Bornology.IsBounded U := hM_bdd.subset inter_subset_left
  have hU_conv : Convex ℝ U := by
    have hlt := hq_conv.convex_lt t
    change Convex ℝ ({x ∈ M | q x < t}) at hlt
    exact hlt
  have hU_conn : IsConnected U := ⟨⟨x₀, hx₀_U⟩, hU_conv.isPreconnected⟩
  have hcl_le : ∀ y ∈ closure U, q y ≤ t := fun y hy ↦ by
    by_contra! hgt
    obtain ⟨w, hw1, hw2⟩ := _root_.mem_closure_iff.mp hy {z | t < q z}
      (isOpen_lt continuous_const hq.continuous) hgt
    change t < q w at hw1
    have hw2' : q w < t := hw2.2
    linarith
  have hcl_sub_M : closure U ⊆ M := by
    intro y hy
    have hy_clM : y ∈ closure M := closure_mono (inter_subset_left : U ⊆ M) hy
    have hy_le : q y ≤ t := hcl_le y hy
    rcases (closure_eq_interior_union_frontier M).subset hy_clM with hy_int | hy_fr
    · rwa [hM_open.interior_eq] at hy_int
    · exact absurd (hq_bd y hy_fr) (not_lt.mpr hy_le)
  have hfr_eq : frontier U = S := by
    ext x
    constructor
    · intro hxfr
      have hx_cl : x ∈ closure U := hxfr.1
      have hx_M : x ∈ M := hcl_sub_M hx_cl
      have hx_le : q x ≤ t := hcl_le x hx_cl
      have hx_not_U : x ∉ U := fun h ↦ hxfr.2 (hU_open.interior_eq.symm ▸ h)
      have hx_nlt : ¬ q x < t := fun hlt ↦ hx_not_U ⟨hx_M, hlt⟩
      exact ⟨hx_M, le_antisymm hx_le (not_lt.mp hx_nlt)⟩
    · rintro ⟨hxM, hqt⟩
      change q x = t at hqt
      refine ⟨?_, fun hxint ↦ ?_⟩
      · rw [_root_.mem_closure_iff]
        intro V hV_open hxV
        have htend : Tendsto
            (fun θ : ℝ ↦ (1 - θ) • x₀ + θ • x) (𝓝[<] (1 : ℝ)) (𝓝 x) := by
          have hcont : Continuous (fun θ : ℝ ↦ (1 - θ) • x₀ + θ • x) :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have hlim : Tendsto
              (fun θ : ℝ ↦ (1 - θ) • x₀ + θ • x) (𝓝 (1 : ℝ)) (𝓝 x) := by
            have hcat : ((1 - (1 : ℝ)) • x₀ + (1 : ℝ) • x) = x := by simp
            simpa only [hcat] using (hcont.continuousAt (x := (1 : ℝ))).tendsto
          exact hlim.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ θ in 𝓝[<] (1 : ℝ),
            (1 - θ) • x₀ + θ • x ∈ V ∧ θ ∈ Ico (0 : ℝ) 1 :=
          (htend.eventually (hV_open.mem_nhds hxV)).and (Ico_mem_nhdsLT one_pos)
        obtain ⟨θ, hθ_V, hθ_mem⟩ := hev.exists
        refine ⟨(1 - θ) • x₀ + θ • x, hθ_V, ?_⟩
        have h1mθ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_mem.2.le
        have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_mem.2
        have hz_M : (1 - θ) • x₀ + θ • x ∈ M :=
          hM_conv hx₀ hxM h1mθ_nn hθ_mem.1 (by ring)
        have hz_q : q ((1 - θ) • x₀ + θ • x) < t := by
          have hcv := hq_conv.2 hx₀ hxM h1mθ_nn hθ_mem.1 (by ring)
          simp only [smul_eq_mul] at hcv
          have h1 : (1 - θ) * q x₀ < (1 - θ) * t := mul_lt_mul_of_pos_left hq_min h1mθ_pos
          have h2 : θ * q x = θ * t := by rw [hqt]
          change q ((1 - θ) • x₀ + θ • x) < t
          linarith
        exact ⟨hz_M, hz_q⟩
      · rw [hU_open.interior_eq] at hxint
        have hqx_lt : q x < t := hxint.2
        linarith
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty, ← hfr_eq] at hS_empty
    have hU_closed : IsClosed U := isClosed_of_closure_subset fun y hy ↦ by
      by_contra hyU
      have hy_fr : y ∈ frontier U := ⟨hy, by rwa [hU_open.interior_eq]⟩
      rw [hS_empty] at hy_fr
      exact hy_fr
    have hU_univ : U = univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ ⟨x₀, hx₀_U⟩
    obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let p : EuclideanSpace ℝ (Fin n) :=
      (max R 0 + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hp_dist : dist p 0 = max R 0 + 1 := by
      have hpos : 0 ≤ max R 0 + 1 := by positivity
      simp [p, dist_zero_right, norm_smul, PiLp.norm_single, Real.norm_of_nonneg hpos]
    have hp_le : dist p 0 ≤ R := by
      simpa [Metric.mem_closedBall] using hR (hU_univ ▸ mem_univ p)
    linarith [le_max_left R 0]
  obtain ⟨hfr_cpt, hfr_conn⟩ :=
    isConnected_frontier_of_convex hn hU_open hU_bdd hU_conv ⟨x₀, hx₀_U⟩
  have hS_cpt : IsCompact S := hfr_eq ▸ hfr_cpt
  have hS_conn : IsConnected S := hfr_eq ▸ hfr_conn
  have hS_comp : ∀ y₀ ∈ S, S = connectedComponentIn {z | q z = t} y₀ := by
    intro y₀ hy₀
    have hsub_lvl : S ⊆ {z | q z = t} := inter_subset_right
    have hsub_comp : S ⊆ connectedComponentIn {z | q z = t} y₀ :=
      hS_conn.isPreconnected.subset_connectedComponentIn hy₀ hsub_lvl
    refine Subset.antisymm hsub_comp ?_
    have hcomp_conn : IsConnected (connectedComponentIn {z | q z = t} y₀) :=
      isConnected_connectedComponentIn_iff.mpr (hsub_lvl hy₀)
    have hcov : connectedComponentIn {z | q z = t} y₀ ⊆ M ∪ (closure U)ᶜ := fun z _ ↦ by
      by_cases hzM : z ∈ M
      · exact Or.inl hzM
      · exact Or.inr fun hz_cl ↦ hzM (hcl_sub_M hz_cl)
    have hdisj_comp : connectedComponentIn {z | q z = t} y₀ ∩ (M ∩ (closure U)ᶜ) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hz hzM hnot
      have hqz : q z = t := connectedComponentIn_subset {z | q z = t} y₀ hz
      exact hnot (frontier_subset_closure (hfr_eq ▸ ⟨hzM, hqz⟩))
    have hno_compl : ¬ (connectedComponentIn {z | q z = t} y₀ ∩ (closure U)ᶜ).Nonempty := by
      intro hne_c
      have hne_M : (connectedComponentIn {z | q z = t} y₀ ∩ M).Nonempty :=
        ⟨y₀, mem_connectedComponentIn (hsub_lvl hy₀), hy₀.1⟩
      have hinter := hcomp_conn.isPreconnected M (closure U)ᶜ hM_open
        isClosed_closure.isOpen_compl hcov hne_M hne_c
      rw [hdisj_comp] at hinter
      exact hinter.ne_empty rfl
    intro z hz
    have hz_cl : z ∈ closure U := by
      by_contra hnot
      exact hno_compl ⟨z, hz, hnot⟩
    exact ⟨hcl_sub_M hz_cl, connectedComponentIn_subset {z | q z = t} y₀ hz⟩
  rcases hS_ne with ⟨y₀, hy₀⟩
  have hU_enc : U = levelSetEnclosed S :=
    levelSetEnclosed_eq_of_bounded_component hn hq hS_cpt.isBounded
      ⟨y₀, hy₀.2, hS_comp y₀ hy₀⟩ hq_grad hU_open hU_bdd hU_conn hfr_eq
  exact ⟨hx₀_U, hU_open, hU_bdd, hU_conv, hU_conn, hcl_sub_M, hfr_eq, ⟨y₀, hy₀⟩, hS_cpt,
    hS_conn, hS_comp, hU_enc⟩

/-- Non-vacuity witness for `convex_sublevel_separation`: on the unit sphere in `ℝ²`,
`levelSetEnclosed (Metric.sphere 0 1) = Metric.ball 0 1`. -/
theorem levelSetEnclosed_sphere :
    levelSetEnclosed (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let M : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  have hq_grad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient q x = (2 : ℝ) • x := fun x ↦ by
    have hfd : HasFDerivAt q ((2 : ℝ) • InnerProductSpace.toDual ℝ _ x) x := by
      have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      have hfun : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ⟪id t, id t⟫_ℝ) = q := by
        funext y; exact real_inner_self_eq_norm_sq y
      rw [hfun] at h
      refine h.congr_fderiv ?_
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        InnerProductSpace.toDual_apply_apply, id_eq, smul_apply, smul_eq_mul,
        real_inner_comm x u]
      ring
    rw [gradient, hfd.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hq_hess : ∀ x ∈ M, ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ q) x v v := fun x _ v hv ↦ by
    have hfd1 : fderiv ℝ q = fun y ↦ (2 : ℝ) • InnerProductSpace.toDual ℝ _ y := by
      funext y
      have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
      have hfun : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ⟪id t, id t⟫_ℝ) = q := by
        funext z; exact real_inner_self_eq_norm_sq z
      rw [hfun] at h
      rw [h.fderiv]
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        InnerProductSpace.toDual_apply_apply, id_eq, smul_apply, smul_eq_mul,
        real_inner_comm y u]
      ring
    let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y)
        ((2 : ℝ) • D) x := ((2 : ℝ) • D).hasFDerivAt
    rw [hfd1, hlin.fderiv]
    have hval : ((2 : ℝ) • D) v v = 2 * ‖v‖ ^ 2 := by
      change (2 : ℝ) * ⟪v, v⟫_ℝ = 2 * ‖v‖ ^ 2
      rw [real_inner_self_eq_norm_sq]
    rw [hval]
    exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hq_conv : ConvexOn ℝ M q :=
    (strictConvexOn_of_hessianBilin_pos (convex_ball 0 2) hq_cd hq_hess).convexOn
  have hbd : ∀ y ∈ frontier M, (1 : ℝ) < q y := fun y hy ↦ by
    have hnorm : ‖y‖ = 2 := by
      simpa [M, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0),
        dist_zero_right] using hy
    simp [q, hnorm]
  have hg : ∀ x ∈ M ∩ {z | q z = 1}, gradient q x ≠ 0 := fun x hx ↦ by
    have hnorm : ‖x‖ ^ 2 = 1 := hx.2
    rw [hq_grad]
    intro hzero
    have hx0 : x = 0 := (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hzero
    simp [hx0] at hnorm
  have hsep := convex_sublevel_separation (n := 2) le_rfl Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball 0 2) (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))
    (hq_cd.of_le (by simp)) hq_conv (by simp [q] : q 0 < 1) hbd hg
  have hU_eq : M ∩ {z | q z < 1} = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq, M, q]
    constructor
    · rintro ⟨_, hx⟩
      have hsq : ‖x‖ ^ 2 < 1 := hx
      rwa [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg x)] at hsq
    · intro hx
      refine ⟨by linarith, ?_⟩
      rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg x)]
      exact hx
  have hS_eq : M ∩ {z | q z = 1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_inter_iff, Metric.mem_ball, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq,
      M, q]
    constructor
    · rintro ⟨_, hx⟩
      have h1 : ‖x‖ ^ 2 = 1 ^ 2 := by simpa using hx
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp h1
    · intro hx
      refine ⟨by linarith, by simp [hx]⟩
  rw [← hU_eq, ← hS_eq]
  exact hsep.2.2.2.2.2.2.2.2.2.2.2.symm

end ConvexSublevel

end SmoothBoundary
