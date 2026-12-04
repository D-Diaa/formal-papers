module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothBoundaryBarrier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Truncated Ancient Cylindrical Comparison Principle

Pure-proof under standard Lean axioms of the Fife–McLeod / Berestycki–Hamel–Matano truncated
ancient cylindrical
comparison principle on unbounded cylinders `D(Ω) = ℝ × Ω ⊆ ℝⁿ` (`n ≥ 2`).

## Main declarations

* `TauCeti.PDE.exists_lateralNeumannBarrier_of_isSmoothBoundedDomain`: every smooth bounded
  Euclidean domain admits a nonnegative global `C²` barrier with strictly negative inward normal
  derivative along `frontier Ω` (using `exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain`,
  re-exported from `SmoothBoundaryBarrier`).
* `TauCeti.PDE.truncatedAncientCylindrical_comparison_subsol`: positive-locus subsolution branch
  of the Fife–McLeod truncated ancient cylindrical comparison principle.
* `TauCeti.PDE.truncatedAncientCylindrical_comparison_supersol`: sub-unit-locus supersolution
  branch of the Fife–McLeod truncated ancient cylindrical comparison principle.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped ContDiff

/-! ### Smooth bounded domain inward normals and lateral Neumann barriers -/

section SmoothDomainNormals

variable {m : ℕ}

private lemma definingFn_eq_zero_of_mem_frontier
    {Ω V : Set (EuclideanSpace ℝ (Fin m))} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hψ : Continuous ψ)
    (hchart : V ∩ Ω = V ∩ {z | ψ z < 0})
    {y : EuclideanSpace ℝ (Fin m)} (hyV : y ∈ V) (hy_fr : y ∈ frontier Ω) :
    ψ y = 0 := by
  rcases lt_trichotomy (ψ y) 0 with hlt | heq | hgt
  · have hyΩ : y ∈ Ω := (show y ∈ V ∩ Ω by rw [hchart]; exact ⟨hyV, hlt⟩).2
    exact (hy_fr.2 (by rwa [hΩ.interior_eq])).elim
  · exact heq
  · have hopen : IsOpen (V ∩ {z | 0 < ψ z}) := hV.inter (isOpen_lt continuous_const hψ)
    have hdisj : Disjoint (V ∩ {z | 0 < ψ z}) Ω := by
      rw [Set.disjoint_left]; intro z hz hzΩ
      have hz_lt : ψ z < 0 :=
        (show z ∈ V ∩ {w | ψ w < 0} by rw [← hchart]; exact ⟨hz.1, hzΩ⟩).2
      linarith [show 0 < ψ z from hz.2]
    have hnot : y ∉ closure Ω := by
      rw [_root_.mem_closure_iff]; push Not
      exact ⟨V ∩ {z | 0 < ψ z}, hopen, ⟨hyV, hgt⟩, hdisj.inter_eq⟩
    exact (hnot hy_fr.1).elim

private lemma hasDerivAt_ray_comp {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    {y v : EuclideanSpace ℝ (Fin m)} (hψ : DifferentiableAt ℝ ψ y) :
    HasDerivAt (fun r : ℝ ↦ ψ (y + r • v)) (inner ℝ (gradient ψ y) v) 0 := by
  have hlin : HasDerivAt (fun r : ℝ ↦ y + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hcomp : HasDerivAt (fun r : ℝ ↦ ψ (y + r • v)) (fderiv ℝ ψ y v) 0 := by
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ y) (y + (0 : ℝ) • v) := by
      simpa using hψ.hasFDerivAt
    exact hψ'.comp_hasDerivAt 0 hlin
  rwa [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)] at hcomp

private lemma inner_gradient_definingFn_nonpos_and_neg
    {Ω V : Set (EuclideanSpace ℝ (Fin m))} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hψ : ContDiff ℝ 1 ψ)
    (hchart : V ∩ Ω = V ∩ {z | ψ z < 0})
    {y ν : EuclideanSpace ℝ (Fin m)} (hyV : y ∈ V) (hν : HasInwardUnitNormalAt Ω ν y) :
    inner ℝ (gradient ψ y) ν ≤ 0 ∧
      (gradient ψ y ≠ 0 → inner ℝ (gradient ψ y) ν < 0) := by
  obtain ⟨hy_fr, -, ⟨ε, hε_pos, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hν
  have hψy : ψ y = 0 := definingFn_eq_zero_of_mem_frontier hΩ hV hψ.continuous hchart hyV hy_fr
  have hd := hasDerivAt_ray_comp (v := ν) (hψ.differentiable one_ne_zero y)
  have htend : Tendsto (fun r : ℝ ↦ (ψ (y + r • ν) - 0) / r) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient ψ y) ν)) := by
    have hsub := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r (hr : 0 < r) ↦ hr.ne'))
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [slope_def_field, hψy]
  have hcont_ray : ContinuousAt (fun r : ℝ ↦ y + r • ν) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hnonpos : inner ℝ (gradient ψ y) ν ≤ 0 := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hε_pos),
      (hcont_ray.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (hV.mem_nhds (by simpa using hyV))] with r (hr0 : 0 < r) (hrε : r < ε) hrV
    have hmem : y + r • ν ∈ V ∩ {z | ψ z < 0} := by
      rw [← hchart]; exact ⟨hrV, hray r ⟨hr0, hrε⟩⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [show ψ (y + r • ν) < 0 from hmem.2]) hr0.le
  refine ⟨hnonpos, fun hgrad_ne ↦ lt_of_le_of_ne hnonpos fun heq ↦ ?_⟩
  obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan (gradient ψ y) heq
  have hγV : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
    hγd.continuousAt.tendsto.eventually (hV.mem_nhds (by rwa [hγ0]))
  have hψγ_zero : (fun r ↦ ψ (γ r)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hγV, hγfr] with r hrV hrfr
    exact definingFn_eq_zero_of_mem_frontier hΩ hV hψ.continuous hchart hrV hrfr
  have hd_zero : HasDerivAt (fun r ↦ ψ (γ r)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hψγ_zero
  have hd_comp : HasDerivAt (fun r ↦ ψ (γ r)) (‖gradient ψ y‖ ^ 2) 0 := by
    have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ y) (γ 0) := by
      simpa [hγ0] using (hψ.differentiable one_ne_zero y).hasFDerivAt
    have h := hψ_fd.comp_hasDerivAt 0 hγd
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)] at h
    change HasDerivAt (fun r ↦ ψ (γ r)) (inner ℝ (gradient ψ y) (gradient ψ y)) 0 at h
    rwa [real_inner_self_eq_norm_sq] at h
  have hsq0 : ‖gradient ψ y‖ ^ 2 = 0 := hd_comp.unique hd_zero
  exact hgrad_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Every smooth bounded Euclidean domain admits a global `C²` barrier `d` that is nonnegative on
`closure Ω` and has strictly negative inward normal derivative `⟪∇ d y, ν⟫ < 0` at every
frontier point `y ∈ frontier Ω` with inward unit normal `ν`. -/
theorem exists_lateralNeumannBarrier_of_isSmoothBoundedDomain
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ d : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ 2 d ∧
      (∀ y ∈ closure Ω, 0 ≤ d y) ∧
      ∀ y ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin m),
        HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient d y) ν < 0 := by
  obtain ⟨hΩ_open, -, hcharts⟩ := isSmoothBoundedDomain_iff.mp hΩ
  have hloc : ∀ y₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin m))) (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
        (r : ℝ), IsOpen V ∧ ContDiff ℝ ∞ ψ ∧ V ∩ Ω = V ∩ {z | ψ z < 0} ∧
        0 < r ∧ closedBall y₀ r ⊆ V ∧ ∀ z ∈ closedBall y₀ r, gradient ψ z ≠ 0 := by
    intro y₀ hy₀
    obtain ⟨V, ψ, hV_open, hy₀V, hψ_sm, -, hgrad_ne, hchart⟩ := hcharts y₀ hy₀
    have hψ_c1 : ContDiff ℝ 1 ψ := hψ_sm.of_le (by simp)
    have hopen : IsOpen (V ∩ {z | gradient ψ z ≠ 0}) :=
      hV_open.inter (isOpen_ne.preimage (hψ_c1.continuous_gradient one_ne_zero))
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hy₀V, hgrad_ne⟩
    refine ⟨V, ψ, R / 2, hV_open, hψ_sm, hchart, half_pos hR_pos,
      fun z hz ↦ (hR_sub (closedBall_subset_ball (by linarith) hz)).1,
      fun z hz ↦ (hR_sub (closedBall_subset_ball (by linarith) hz)).2⟩
  choose! V_fn ψ_fn r_fn hV_open hψ_sm hchart hr_pos hcl_sub hgrad_ne using hloc
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t_fin, ht_cov⟩ := hfr_cpt.elim_nhds_subcover'
    (fun y₀ _ ↦ ball y₀ (r_fn y₀ / 2))
    (fun y₀ hy₀ ↦ ball_mem_nhds _ (half_pos (hr_pos y₀ hy₀)))
  let bump : frontier Ω → ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := fun y₀ ↦
    ⟨r_fn y₀ / 2, r_fn y₀, half_pos (hr_pos y₀ y₀.2), by linarith [hr_pos y₀ y₀.2]⟩
  let χ : frontier Ω → EuclideanSpace ℝ (Fin m) → ℝ := fun y₀ z ↦ bump y₀ (z - y₀)
  let d₀ : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ ∑ y₀ ∈ t_fin, χ y₀ z * ψ_fn y₀ z
  have hχ_cd : ∀ y₀ : frontier Ω, ContDiff ℝ 2 (χ y₀) := fun y₀ ↦
    (bump y₀).contDiff.comp (contDiff_id.sub contDiff_const)
  have hd₀_cd : ContDiff ℝ 2 d₀ :=
    ContDiff.sum fun y₀ _ ↦ (hχ_cd y₀).mul ((hψ_sm y₀ y₀.2).of_le (by simp))
  have hterm_grad : ∀ y₀ ∈ t_fin, ∀ y ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin m),
      HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (fun z ↦ χ y₀ z * ψ_fn y₀ z) y) ν ≤ 0 ∧
        (y ∈ ball (y₀ : EuclideanSpace ℝ (Fin m)) (r_fn y₀ / 2) →
          inner ℝ (gradient (fun z ↦ χ y₀ z * ψ_fn y₀ z) y) ν < 0) := by
    intro y₀ _ y hy_fr ν hν
    by_cases hyV : y ∈ V_fn y₀
    · have hψ_c1 : ContDiff ℝ 1 (ψ_fn y₀) := (hψ_sm y₀ y₀.2).of_le (by simp)
      have hψy0 : ψ_fn y₀ y = 0 := definingFn_eq_zero_of_mem_frontier
        hΩ_open (hV_open y₀ y₀.2) hψ_c1.continuous (hchart y₀ y₀.2) hyV hy_fr
      have hfd : HasFDerivAt (fun z ↦ χ y₀ z * ψ_fn y₀ z)
          (χ y₀ y • fderiv ℝ (ψ_fn y₀) y + ψ_fn y₀ y • fderiv ℝ (χ y₀) y) y :=
        ((hχ_cd y₀).differentiable (by decide) y).hasFDerivAt.mul
          (hψ_c1.differentiable one_ne_zero y).hasFDerivAt
      have hinner_eq : inner ℝ (gradient (fun z ↦ χ y₀ z * ψ_fn y₀ z) y) ν =
          χ y₀ y * inner ℝ (gradient (ψ_fn y₀) y) ν := by
        rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, hψy0, zero_smul, add_zero,
          smul_apply, smul_eq_mul, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
        rfl
      have hle_neg := inner_gradient_definingFn_nonpos_and_neg hΩ_open (hV_open y₀ y₀.2) hψ_c1
        (hchart y₀ y₀.2) hyV hν
      rw [hinner_eq]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos (bump y₀).nonneg hle_neg.1, fun hy_ball ↦ ?_⟩
      have hχ1 : χ y₀ y = 1 := (bump y₀).one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact (mem_ball.mp hy_ball).le)
      have hy_cl : y ∈ closedBall (y₀ : EuclideanSpace ℝ (Fin m)) (r_fn y₀) := by
        rw [mem_closedBall]; linarith [mem_ball.mp hy_ball, hr_pos y₀ y₀.2]
      rw [hχ1, one_mul]; exact hle_neg.2 (hgrad_ne y₀ y₀.2 y hy_cl)
    · have hy_not_cl : y ∉ closedBall (y₀ : EuclideanSpace ℝ (Fin m)) (r_fn y₀) :=
        fun h ↦ hyV (hcl_sub y₀ y₀.2 h)
      have hnot_mem : y - (y₀ : EuclideanSpace ℝ (Fin m)) ∉ tsupport (bump y₀) := by
        rw [(bump y₀).tsupport_eq, mem_closedBall, dist_zero_right, ← dist_eq_norm]
        simpa [mem_closedBall] using hy_not_cl
      have hev0 : χ y₀ =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen (tsupport (bump y₀))ᶜ := isClosed_tsupport _ |>.isOpen_compl
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z - y₀) :=
          continuous_id.sub continuous_const
        filter_upwards [(hcont.tendsto y).eventually (hopen.mem_nhds hnot_mem)] with z hz
        change (bump y₀) (z - y₀) = 0
        exact image_eq_zero_of_notMem_tsupport hz
      have hprod0 : (fun z ↦ χ y₀ z * ψ_fn y₀ z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev0] with z hz; simp [hz]
      have hgrad0 : gradient (fun z ↦ χ y₀ z * ψ_fn y₀ z) y = 0 := by
        rw [gradient, hprod0.fderiv_eq]; simp
      refine ⟨by simp [hgrad0], fun hy_ball ↦ ?_⟩
      have hcl : y ∈ closedBall (y₀ : EuclideanSpace ℝ (Fin m)) (r_fn y₀) := by
        rw [mem_closedBall]; linarith [mem_ball.mp hy_ball, hr_pos y₀ y₀.2]
      exact (hy_not_cl hcl).elim
  have hC_ex : ∃ C_d : ℝ, ∀ y ∈ closure Ω, 0 ≤ d₀ y + C_d := by
    by_cases hne : (closure Ω).Nonempty
    · obtain ⟨y_min, -, hy_min⟩ :=
        hΩ.isCompact_closure.exists_isMinOn hne hd₀_cd.continuous.continuousOn
      exact ⟨-d₀ y_min, fun y hy ↦ by linarith [show d₀ y_min ≤ d₀ y from hy_min hy]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun y hy ↦ by simp [hne] at hy⟩
  obtain ⟨C_d, hCd⟩ := hC_ex
  refine ⟨fun z ↦ d₀ z + C_d, hd₀_cd.add contDiff_const, hCd, fun y hy_fr ν hν ↦ ?_⟩
  have hgrad_add : gradient (fun z ↦ d₀ z + C_d) y = gradient d₀ y := by
    simp [gradient]
  rw [hgrad_add]
  have hfderiv_sum :
      fderiv ℝ d₀ y = ∑ i ∈ t_fin, fderiv ℝ (fun z ↦ χ i z * ψ_fn i z) y := by
    have hsum :
        HasFDerivAt d₀ (∑ i ∈ t_fin, fderiv ℝ (fun z ↦ χ i z * ψ_fn i z) y) y :=
      HasFDerivAt.fun_sum fun y₀ _ ↦
        (((hχ_cd y₀).mul ((hψ_sm y₀ y₀.2).of_le (by simp))).differentiable
          (by decide) y).hasFDerivAt
    exact hsum.fderiv
  have hinner_sum : inner ℝ (gradient d₀ y) ν =
      ∑ y₀ ∈ t_fin, inner ℝ (gradient (fun z ↦ χ y₀ z * ψ_fn y₀ z) y) ν := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfderiv_sum, sum_apply]
    refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hinner_sum]
  obtain ⟨y₀, hy₀_mem, hy_ball⟩ := mem_iUnion₂.mp (ht_cov hy_fr)
  have hlt_sum : ∑ i ∈ t_fin, inner ℝ (gradient (fun z ↦ χ i z * ψ_fn i z) y) ν <
      ∑ _i ∈ t_fin, (0 : ℝ) :=
    Finset.sum_lt_sum (fun i hi ↦ (hterm_grad i hi y hy_fr ν hν).1)
      ⟨y₀, hy₀_mem, (hterm_grad y₀ hy₀_mem y hy_fr ν hν).2 hy_ball⟩
  simpa using hlt_sum

end SmoothDomainNormals

/-! ### Axial and cylindrical barriers and dissipative parabolic comparison -/

section ParabolicCylComparison

private def axBar (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)

private lemma one_le_axBar (s : ℝ) : 1 ≤ axBar s := by
  dsimp [axBar]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

private lemma abs_le_axBar (s : ℝ) : |s| ≤ axBar s := by
  dsimp [axBar]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma hasDerivAt_axBar (s : ℝ) :
    HasDerivAt axBar (s / Real.sqrt (1 + s ^ 2)) s := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).pow 2).const_add (1 : ℝ)
  refine (h1.sqrt hpos.ne').congr_deriv ?_
  have hsq : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq]

private lemma hasDerivAt_deriv_axBar (s : ℝ) :
    HasDerivAt (deriv axBar) (1 / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) s := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr hpos
  have hdeq : deriv axBar = fun r ↦ r / axBar r := funext fun r ↦ (hasDerivAt_axBar r).deriv
  rw [hdeq]
  refine ((hasDerivAt_id s).div (hasDerivAt_axBar s) hsq_pos.ne').congr_deriv ?_
  dsimp [axBar]
  have hsq2 : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hsq_pos.ne']
  nlinarith [hsq2]

private lemma contDiff_two_axBar : ContDiff ℝ 2 axBar := by
  have h1 : ContDiff ℝ 2 (fun s : ℝ ↦ 1 + s ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_iff_contDiffAt.mpr fun s ↦
    (Real.contDiffAt_sqrt (by positivity : (1 + s ^ 2 : ℝ) ≠ 0)).comp s h1.contDiffAt

private lemma abs_deriv_axBar_le_one (s : ℝ) : |deriv axBar s| ≤ 1 := by
  rw [(hasDerivAt_axBar s).deriv, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (abs_le_axBar s)

private lemma abs_deriv_deriv_axBar_le_one (s : ℝ) : |deriv (deriv axBar) s| ≤ 1 := by
  rw [(hasDerivAt_deriv_axBar s).deriv]
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hsq : 1 ≤ Real.sqrt (1 + s ^ 2) := one_le_axBar s
  have hden : 1 ≤ (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) := by nlinarith [sq_nonneg s]
  rw [abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr hden

private lemma hasFDerivAt_cylBar {n : ℕ} (hn : 0 < n)
    {d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hd : ContDiff ℝ 2 d)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ axBar (axialCoord z) + d (cylCrossProj z))
      (deriv axBar (axialCoord x) •
          ((ContinuousLinearMap.snd ℝ _ _).comp (cylSplitEquiv hn).toContinuousLinearMap) +
        (fderiv ℝ d (cylCrossProj x)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (cylSplitEquiv hn).toContinuousLinearMap)) x := by
  let L_ax : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (cylSplitEquiv hn).toContinuousLinearMap
  let L_cr : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (cylSplitEquiv hn).toContinuousLinearMap
  have hax_eq :
      (fun z : EuclideanSpace ℝ (Fin n) ↦ axBar (axialCoord z)) = fun z ↦ axBar (L_ax z) :=
    funext fun z ↦ by simp [L_ax, hn]
  have hcr_eq :
      (fun z : EuclideanSpace ℝ (Fin n) ↦ d (cylCrossProj z)) = fun z ↦ d (L_cr z) :=
    funext fun z ↦ by simp [L_cr, hn]
  have h1 :
      HasFDerivAt (fun z ↦ axBar (axialCoord z)) (deriv axBar (axialCoord x) • L_ax) x := by
    rw [hax_eq]
    have hLx : L_ax x = axialCoord x := by simp [L_ax, hn]
    have hd1 : HasDerivAt axBar (deriv axBar (axialCoord x)) (L_ax x) := by
      rw [hLx]; exact (hasDerivAt_axBar (axialCoord x)).differentiableAt.hasDerivAt
    exact hd1.comp_hasFDerivAt x L_ax.hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ d (cylCrossProj z))
      ((fderiv ℝ d (cylCrossProj x)).comp L_cr) x := by
    rw [hcr_eq]
    have hLx : L_cr x = cylCrossProj x := by simp [L_cr, hn]
    have hd2 : HasFDerivAt d (fderiv ℝ d (cylCrossProj x)) (L_cr x) := by
      rw [hLx]; exact (hd.differentiable (by decide) (cylCrossProj x)).hasFDerivAt
    exact hd2.comp x L_cr.hasFDerivAt
  exact h1.add h2

private lemma gradient_cylBar {n : ℕ} (hn : 0 < n)
    {d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hd : ContDiff ℝ 2 d)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ axBar (axialCoord z) + d (cylCrossProj z)) x =
      cylCoordInsert (gradient d (cylCrossProj x)) (deriv axBar (axialCoord x)) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_cylBar hn hd x).fderiv]
  change deriv axBar (axialCoord x) * ((cylSplitEquiv hn) v).2 +
      fderiv ℝ d (cylCrossProj x) ((cylSplitEquiv hn) v).1 = _
  rw [cylSplitEquiv_apply, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
  conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn v]
  rw [inner_cylCoordInsert hn]
  change deriv axBar (axialCoord x) * axialCoord v +
      inner ℝ (gradient d (cylCrossProj x)) (cylCrossProj v) = _
  ring

private lemma laplacian_cylBar {n : ℕ} (hn : 0 < n)
    {d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hd : ContDiff ℝ 2 d)
    (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian
        (fun z : EuclideanSpace ℝ (Fin n) ↦ axBar (axialCoord z) + d (cylCrossProj z)) x =
      deriv (deriv axBar) (axialCoord x) + Laplacian.laplacian d (cylCrossProj x) := by
  let L_ax : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (cylSplitEquiv hn).toContinuousLinearMap
  let L_cr : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (cylSplitEquiv hn).toContinuousLinearMap
  let φ_bar : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ axBar (axialCoord z) + d (cylCrossProj z)
  have hfd_eq : fderiv ℝ φ_bar = fun z ↦
      deriv axBar (L_ax z) • L_ax + (fderiv ℝ d (L_cr z)).comp L_cr :=
    funext fun z ↦ by simpa [φ_bar, L_ax, L_cr, hn] using (hasFDerivAt_cylBar hn hd z).fderiv
  have hfd1 : HasFDerivAt (fun z ↦ deriv axBar (L_ax z) • L_ax)
      ((deriv (deriv axBar) (L_ax x) • L_ax).smulRight L_ax) x :=
    (((hasDerivAt_deriv_axBar (L_ax x)).differentiableAt.hasDerivAt).comp_hasFDerivAt x
      L_ax.hasFDerivAt).smul_const L_ax
  have hd_fd2 : DifferentiableAt ℝ (fderiv ℝ d) (L_cr x) :=
    (hd.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let compR : (EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (n - 1))) ℝ |>.flip L_cr
  have hfd2 : HasFDerivAt (fun z ↦ (fderiv ℝ d (L_cr z)).comp L_cr)
      (compR.comp ((fderiv ℝ (fderiv ℝ d) (L_cr x)).comp L_cr)) x :=
    compR.hasFDerivAt.comp x (hd_fd2.hasFDerivAt.comp x L_cr.hasFDerivAt)
  have h2 : fderiv ℝ (fderiv ℝ φ_bar) x =
      (deriv (deriv axBar) (L_ax x) • L_ax).smulRight L_ax +
        compR.comp ((fderiv ℝ (fderiv ℝ d) (L_cr x)).comp L_cr) := by
    rw [hfd_eq]; exact (hfd1.add hfd2).fderiv
  rw [← sum_diag_hessianMatrix_eq_laplacian, ← sum_diag_hessianMatrix_eq_laplacian]
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have he0 : e 0 = ⟨0, hn⟩ := Fin.ext rfl
  have hes : ∀ j : Fin (n - 1), e j.succ = ⟨j.1 + 1, by omega⟩ := fun _ ↦ Fin.ext rfl
  have hcr_e0 : L_cr (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 0 := by
    ext j; simp [L_cr, hn]
  have hax_e0 : L_ax (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 1 := by
    simp [L_ax, hn]
  have hax_es : ∀ j : Fin (n - 1),
      L_ax (EuclideanSpace.single (⟨j.1 + 1, by omega⟩ : Fin n) (1 : ℝ)) = 0 := fun j ↦ by
    have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [L_ax, hn, hne]
  have hcr_es : ∀ j : Fin (n - 1),
      L_cr (EuclideanSpace.single (⟨j.1 + 1, by omega⟩ : Fin n) (1 : ℝ)) =
        EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
    ext k
    have hL : L_cr (EuclideanSpace.single (⟨j.1 + 1, by omega⟩ : Fin n) (1 : ℝ)) =
        cylCrossProj (EuclideanSpace.single (⟨j.1 + 1, by omega⟩ : Fin n) (1 : ℝ)) := by
      simp [L_cr]
    rw [hL, cylCrossProj_apply hn]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦
        hkj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hkj, hne]
  congr 1
  · rw [he0, hessianMatrix_apply, h2]
    simp [hcr_e0, hax_e0, L_ax, hn]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hes j, hessianMatrix_apply, hessianMatrix_apply, h2]
    simp [compR, hax_es j, hcr_es j, L_cr, hn]

private lemma exists_bound_cylDrift_norm {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ K₀ := by
  obtain ⟨hx₀_pos, hk_c1, hk_supp⟩ := hasLocalizedCylDrift_iff.mp hk
  let K_slab : Set (EuclideanSpace ℝ (Fin n)) := closure (cylSlab Ω (-x₀) 0)
  have hK_eq : K_slab = (cylSplitEquiv hn).symm '' (closure Ω ×ˢ Icc (-x₀) 0) := by
    rw [show K_slab = closure (cylSlab Ω (-x₀) 0) from rfl,
      closure_cylSlab hn Ω (neg_lt_zero.mpr hx₀_pos), closure_cylDomain hn]
    ext x; constructor
    · rintro ⟨hxΩ, hx1, hx2⟩
      exact ⟨(cylCrossProj x, axialCoord x), ⟨hxΩ, hx1, hx2⟩,
        by rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn]⟩
    · rintro ⟨⟨y, s⟩, ⟨hy, hs1, hs2⟩, rfl⟩
      simp [hn, hy, hs1, hs2]
  have hK_cpt : IsCompact K_slab := by
    rw [hK_eq]
    exact (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn).symm.continuous
  obtain ⟨K₀, hK₀⟩ := hK_cpt.exists_bound_of_continuousOn hk_c1.continuous.continuousOn
  refine ⟨max K₀ 0, le_max_right K₀ 0, fun x hx ↦ ?_⟩
  by_cases hmem : -x₀ ≤ axialCoord x ∧ axialCoord x ≤ 0
  · have hxK : x ∈ K_slab := by
      rw [show K_slab = closure (cylSlab Ω (-x₀) 0) from rfl,
        closure_cylSlab hn Ω (neg_lt_zero.mpr hx₀_pos)]
      exact ⟨hx, hmem.1, hmem.2⟩
    exact (hK₀ x hxK).trans (le_max_left K₀ 0)
  · have hout : axialCoord x < -x₀ ∨ 0 < axialCoord x := by
      by_cases h1 : -x₀ ≤ axialCoord x
      · exact Or.inr (lt_of_not_ge fun h2 ↦ hmem ⟨h1, h2⟩)
      · exact Or.inl (lt_of_not_ge h1)
    rw [hk_supp x hx hout, norm_zero]; exact le_max_right K₀ 0

private lemma exists_bound_stationaryDriftOp_cylBar {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀)
    {d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hd : ContDiff ℝ 2 d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cylDomain Ω,
      |stationaryDriftOp k (fun z ↦ axBar (axialCoord z) + d (cylCrossProj z)) x| ≤ B := by
  obtain ⟨K₀, hK₀_nonneg, hK₀⟩ := exists_bound_cylDrift_norm hn hΩ hk
  have hgrad_cont : Continuous (gradient d) := (hd.of_le one_le_two).continuous_gradient one_ne_zero
  have hlap_cont : Continuous (Laplacian.laplacian d) := by
    have hsum : Laplacian.laplacian d = fun y ↦ ∑ i : Fin (n - 1), hessianMatrix d y i i :=
      funext fun y ↦ (sum_diag_hessianMatrix_eq_laplacian d y).symm
    rw [hsum]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ d)) :=
      (hd.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero
    simpa only [hessianMatrix_apply] using
      (hfd2_cont.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨G_d, hGd⟩ :=
    hΩ.isCompact_closure.exists_bound_of_continuousOn hgrad_cont.continuousOn
  obtain ⟨L_d, hLd⟩ :=
    hΩ.isCompact_closure.exists_bound_of_continuousOn hlap_cont.continuousOn
  let G : ℝ := max G_d 0
  let L : ℝ := max L_d 0
  have hG_nonneg : 0 ≤ G := le_max_right G_d 0
  refine ⟨1 + L + K₀ * (G + 1), by positivity, fun x hx ↦ ?_⟩
  have hy_cl : cylCrossProj x ∈ closure Ω := subset_closure (mem_cylDomain_iff.mp hx).2
  have hlap := laplacian_cylBar hn hd x
  have hgrad := gradient_cylBar hn hd x
  have hgrad_norm :
      ‖gradient (fun z ↦ axBar (axialCoord z) + d (cylCrossProj z)) x‖ ≤ G + 1 := by
    rw [hgrad]
    have hsq := norm_cylCoordInsert_sq hn (gradient d (cylCrossProj x)) (deriv axBar (axialCoord x))
    have h1 : ‖gradient d (cylCrossProj x)‖ ≤ G := (hGd _ hy_cl).trans (le_max_left G_d 0)
    have h2 : |deriv axBar (axialCoord x)| ≤ 1 := abs_deriv_axBar_le_one (axialCoord x)
    have h2sq : deriv axBar (axialCoord x) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (deriv axBar (axialCoord x)), abs_nonneg (deriv axBar (axialCoord x))]
    have hsq_le :
        ‖cylCoordInsert (gradient d (cylCrossProj x)) (deriv axBar (axialCoord x))‖ ^ 2 ≤
          (G + 1) ^ 2 := by
      nlinarith [hsq, h1, h2sq, norm_nonneg (gradient d (cylCrossProj x)), hG_nonneg]
    have hnn :=
      norm_nonneg (cylCoordInsert (gradient d (cylCrossProj x)) (deriv axBar (axialCoord x)))
    nlinarith [hnn, hG_nonneg]
  have hdrift_le :
      |inner ℝ (k x) (gradient (fun z ↦ axBar (axialCoord z) + d (cylCrossProj z)) x)| ≤
        K₀ * (G + 1) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hK₀ x (subset_closure hx)) hgrad_norm
      (norm_nonneg _) hK₀_nonneg)
  have hlap_le : |Laplacian.laplacian (fun z ↦ axBar (axialCoord z) + d (cylCrossProj z)) x| ≤
      1 + L := by
    rw [hlap]
    refine (abs_add_le _ _).trans (add_le_add (abs_deriv_deriv_axBar_le_one _) ?_)
    have hLd_abs : |Laplacian.laplacian d (cylCrossProj x)| ≤ L_d := by
      simpa [Real.norm_eq_abs] using hLd _ hy_cl
    exact hLd_abs.trans (le_max_left L_d 0)
  rw [stationaryDriftOp_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

private lemma deriv_nonneg_of_isMaxOn_Icc {g : ℝ → ℝ} {a b t₀ : ℝ}
    (hat : a < t₀) (htb : t₀ ≤ b) (hdiff : DifferentiableAt ℝ g t₀)
    (hmax : IsMaxOn g (Icc a b) t₀) :
    0 ≤ deriv g t₀ := by
  have htend : Tendsto (fun s : ℝ ↦ slope g t₀ s) (𝓝[<] t₀) (𝓝 (deriv g t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono t₀
        (show Iio t₀ ⊆ {t₀}ᶜ from fun s (hs : s < t₀) ↦ ne_of_lt hs))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hat)] with s
    (hs_lt : s < t₀) (hs_gt : a < s)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos
    (sub_nonpos.mpr (hmax ⟨hs_gt.le, hs_lt.le.trans htb⟩)) (by linarith)

private lemma inner_gradient_nonpos_of_isMaxOn_ray {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ ν : EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ g x₀)
    (hray : ∃ ε > 0, ∀ r ∈ Ioo (0 : ℝ) ε, g (x₀ + r • ν) ≤ g x₀) :
    inner ℝ (gradient g x₀) ν ≤ 0 := by
  obtain ⟨ε, hε_pos, hle⟩ := hray
  have hd := hasDerivAt_ray_comp (v := ν) hdiff
  have htend : Tendsto (fun r : ℝ ↦ slope (fun s ↦ g (x₀ + s • ν)) 0 r) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient g x₀) ν)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r (hr : 0 < r) ↦ hr.ne'))
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε_pos)] with r
    (hr0 : 0 < r) (hrε : r < ε)
  rw [slope_def_field]; simp only [zero_smul, add_zero, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle r ⟨hr0, hrε⟩)) hr0.le

private lemma stationaryDriftOp_nonneg_of_isLocalMax {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g x₀) (hmax : IsLocalMax g x₀) :
    0 ≤ stationaryDriftOp k g x₀ := by
  have hgrad : gradient g x₀ = 0 := TauCeti.gradient_eq_zero_iff.mpr hmax.fderiv_eq_zero
  have hlap : Laplacian.laplacian g x₀ ≤ 0 := TauCeti.laplacian_nonpos_of_isLocalMax hg hmax
  rw [stationaryDriftOp_apply, hgrad, inner_zero_right, add_zero]
  linarith

private lemma stationaryDriftOp_sub_const_mul {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    stationaryDriftOp k (fun y ↦ f y - σ * g y) x =
      stationaryDriftOp k f x - σ * stationaryDriftOp k g x := by
  have hfn : (fun y ↦ f y - σ * g y) = f + (-σ) • g := by
    ext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlap : Laplacian.laplacian (fun y ↦ f y - σ * g y) x =
      Laplacian.laplacian f x - σ * Laplacian.laplacian g x := by
    rw [hfn, ← sum_diag_hessianMatrix_eq_laplacian, ← sum_diag_hessianMatrix_eq_laplacian,
      ← sum_diag_hessianMatrix_eq_laplacian,
      hessianMatrix_add hf (show ContDiffAt ℝ 2 ((-σ) • g) x from hg.const_smul (-σ)),
      hessianMatrix_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]; ring
  have hgrad : gradient (fun y ↦ f y - σ * g y) x = gradient f x - σ • gradient g x := by
    have hsub : (fun y ↦ f y - σ * g y) = f - σ • g := rfl
    rw [hsub, TauCeti.gradient_sub (hf.differentiableAt (by decide))
      (show DifferentiableAt ℝ (σ • g) x from (hg.differentiableAt (by decide)).const_mul σ)]
    simp [TauCeti.gradient_const_smul]
  rw [stationaryDriftOp_apply, stationaryDriftOp_apply, stationaryDriftOp_apply, hlap, hgrad,
    inner_sub_right, inner_smul_right]; ring

private lemma stationaryDriftOp_const_mul {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    stationaryDriftOp k (fun y ↦ c * f y) x = c * stationaryDriftOp k f x := by
  have hfn : (fun y ↦ c * f y) = c • f := rfl
  have hlap : Laplacian.laplacian (fun y ↦ c * f y) x = c * Laplacian.laplacian f x := by
    rw [hfn, ← sum_diag_hessianMatrix_eq_laplacian, ← sum_diag_hessianMatrix_eq_laplacian,
      hessianMatrix_smul]
    simp [Finset.mul_sum]
  have hgrad : gradient (fun y ↦ c * f y) x = c • gradient f x := by
    rw [hfn]; simp [TauCeti.gradient_const_smul]
  rw [stationaryDriftOp_apply, stationaryDriftOp_apply, hlap, hgrad, inner_smul_right]; ring

private lemma le_of_parabolic_dissipative_cyl
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀)
    {a b γ η M_w : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ closure (cylDomain Ω)))
    (hbdd : ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω), w t x ≤ M_w)
    (hinit : ∀ x ∈ closure (cylDomain Ω), w a x ≤ η)
    (hpde : ∀ t ∈ Ioc a b, ∀ x ∈ cylDomain Ω, 0 < w t x →
      DifferentiableAt ℝ (fun s ↦ w s x) t ∧ ContDiffAt ℝ 2 (w t) x ∧
      deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x ≤ -γ * w t x)
    (hbc : ∀ t ∈ Ioc a b, ∀ x ∈ cylLateralBoundary Ω, 0 < w t x →
      ContDiffAt ℝ 1 (w t) x ∧
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
        HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
          0 ≤ inner ℝ (gradient (w t) x) (cylLiftNormal ν')) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω), w t x ≤ η := by
  have hn_pos : 0 < n := by omega
  obtain ⟨d, hd_c2, hd_nonneg, hd_neg⟩ :=
    exists_lateralNeumannBarrier_of_isSmoothBoundedDomain hΩ
  let L_ax : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (cylSplitEquiv hn_pos).toContinuousLinearMap
  let L_cr : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (cylSplitEquiv hn_pos).toContinuousLinearMap
  let φ_bar : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ axBar (axialCoord z) + d (cylCrossProj z)
  have hφ_eq : φ_bar = fun z ↦ axBar (L_ax z) + d (L_cr z) :=
    funext fun z ↦ by simp [φ_bar, L_ax, L_cr, hn_pos]
  have hφ_c2 : ContDiff ℝ 2 φ_bar := by
    rw [hφ_eq]; exact (contDiff_two_axBar.comp L_ax.contDiff).add (hd_c2.comp L_cr.contDiff)
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_stationaryDriftOp_cylBar hn_pos hΩ hk hd_c2
  have hφ_ge1 : ∀ x ∈ closure (cylDomain Ω), 1 ≤ φ_bar x := fun x hx ↦ by
    have hy : cylCrossProj x ∈ closure Ω := by
      rwa [closure_cylDomain hn_pos, mem_preimage] at hx
    linarith [one_le_axBar (axialCoord x), hd_nonneg _ hy]
  have hφ_ge_abs : ∀ x ∈ closure (cylDomain Ω), |axialCoord x| ≤ φ_bar x := fun x hx ↦ by
    have hy : cylCrossProj x ∈ closure Ω := by
      rwa [closure_cylDomain hn_pos, mem_preimage] at hx
    linarith [abs_le_axBar (axialCoord x), hd_nonneg _ hy]
  intro t₀ ht₀ x₀_pt hx₀_cl
  have hstep :
      ∀ σ : ℝ, 0 < σ → w t₀ x₀_pt - σ * φ_bar x₀_pt ≤ max η (σ * B / γ) := by
    intro σ hσ
    by_contra! hgt
    let W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ w t x - σ * φ_bar x
    let R : ℝ := max (|axialCoord x₀_pt| + 1) ((M_w - W t₀ x₀_pt) / σ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc a b ×ˢ closure (cylSlab Ω (-R) R)
    have hslab_eq : closure (cylSlab Ω (-R) R) =
        (cylSplitEquiv hn_pos).symm '' (closure Ω ×ˢ Icc (-R) R) := by
      rw [closure_cylSlab hn_pos Ω (by linarith), closure_cylDomain hn_pos]
      ext x; constructor
      · rintro ⟨hxΩ, hx1, hx2⟩
        exact ⟨(cylCrossProj x, axialCoord x), ⟨hxΩ, hx1, hx2⟩,
          by rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn_pos]⟩
      · rintro ⟨⟨y, s⟩, ⟨hy, hs1, hs2⟩, rfl⟩; simp [hn_pos, hy, hs1, hs2]
    have hK_cpt : IsCompact K := isCompact_Icc.prod <| by
      rw [hslab_eq]
      exact (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn_pos).symm.continuous
    have hx₀_K : (t₀, x₀_pt) ∈ K := ⟨ht₀, by
      rw [closure_cylSlab hn_pos Ω (by linarith)]
      have habs : |axialCoord x₀_pt| ≤ R := le_trans (by linarith) (le_max_left _ _)
      exact ⟨hx₀_cl, (abs_le.mp habs).1, (abs_le.mp habs).2⟩⟩
    have hW_cont : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ closure (cylDomain Ω)) :=
      hcont.sub (continuous_const.mul (hφ_c2.continuous.comp continuous_snd)).continuousOn
    have hK_sub : K ⊆ Icc a b ×ˢ closure (cylDomain Ω) :=
      Set.prod_mono subset_rfl (closure_mono fun x hx ↦ (mem_cylSlab_iff.mp hx).1)
    obtain ⟨⟨t_star, x_star⟩, hstar_K, hstar_max⟩ :=
      hK_cpt.exists_isMaxOn ⟨(t₀, x₀_pt), hx₀_K⟩ (hW_cont.mono hK_sub)
    have hstar_cl : x_star ∈ closure (cylDomain Ω) := (hK_sub hstar_K).2
    have hstar_ge : W t₀ x₀_pt ≤ W t_star x_star := hstar_max hx₀_K
    have hglobal_max :
        ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω), W t x ≤ W t_star x_star := by
      intro t ht x hx
      by_cases hax : |axialCoord x| ≤ R
      · have htx_K : (t, x) ∈ K := ⟨ht, by
          rw [closure_cylSlab hn_pos Ω (by linarith)]
          exact ⟨hx, (abs_le.mp hax).1, (abs_le.mp hax).2⟩⟩
        exact hstar_max htx_K
      · push Not at hax
        have hR_ge : (M_w - W t₀ x₀_pt) / σ + 1 ≤ R := le_max_right _ _
        have hmul : M_w - W t₀ x₀_pt < σ * R := by
          have := (div_lt_iff₀ hσ).mp (by linarith : (M_w - W t₀ x₀_pt) / σ < R)
          linarith
        have hφx : R < φ_bar x := hax.trans_le (hφ_ge_abs x hx)
        have hW_lt : W t x < W t₀ x₀_pt := by
          dsimp [W]
          nlinarith [hbdd t ht x hx]
        linarith
    have hW_gt_cap : max η (σ * B / γ) < W t_star x_star := hgt.trans_le hstar_ge
    have hw_gt_W : W t_star x_star < w t_star x_star := by
      dsimp [W]; nlinarith [hφ_ge1 x_star hstar_cl]
    have hw_pos : 0 < w t_star x_star := by
      linarith [le_max_left η (σ * B / γ)]
    have ht_gt_a : a < t_star := by
      rcases eq_or_lt_of_le hstar_K.1.1 with heq | hlt
      · exfalso
        dsimp at heq
        have h1 : w a x_star ≤ η := hinit x_star hstar_cl
        rw [heq] at h1
        linarith [le_max_left η (σ * B / γ)]
      · exact hlt
    have ht_Ioc : t_star ∈ Ioc a b := ⟨ht_gt_a, hstar_K.1.2⟩
    by_cases hx_dom : x_star ∈ cylDomain Ω
    · obtain ⟨hdt, hc2, hpde_star⟩ := hpde t_star ht_Ioc x_star hx_dom hw_pos
      have hdt_W : DifferentiableAt ℝ (fun s ↦ W s x_star) t_star :=
        hdt.sub (differentiableAt_const _)
      have hdt_nonneg : 0 ≤ deriv (fun s ↦ W s x_star) t_star :=
        deriv_nonneg_of_isMaxOn_Icc ht_gt_a hstar_K.1.2 hdt_W fun s hs ↦
          hglobal_max s hs x_star hstar_cl
      have hdt_eq : deriv (fun s ↦ W s x_star) t_star = deriv (fun s ↦ w s x_star) t_star := by
        simp [W]
      have hloc_max : IsLocalMax (W t_star) x_star := by
        refine Filter.eventually_of_mem
          ((isOpen_cylDomain hΩ.isOpen).mem_nhds hx_dom) fun y hy ↦ ?_
        exact hglobal_max t_star hstar_K.1 y (subset_closure hy)
      have hW_c2 : ContDiffAt ℝ 2 (W t_star) x_star :=
        hc2.sub (contDiffAt_const.mul hφ_c2.contDiffAt)
      have hop_nonneg : 0 ≤ stationaryDriftOp k (W t_star) x_star :=
        stationaryDriftOp_nonneg_of_isLocalMax hW_c2 hloc_max
      have hop_eq : stationaryDriftOp k (W t_star) x_star =
          stationaryDriftOp k (w t_star) x_star - σ * stationaryDriftOp k φ_bar x_star :=
        stationaryDriftOp_sub_const_mul hc2 hφ_c2.contDiffAt
      have hB_star : -B ≤ stationaryDriftOp k φ_bar x_star := (abs_le.mp (hB x_star hx_dom)).1
      have hγw : σ * B < γ * w t_star x_star := by
        have hcap : σ * B / γ < w t_star x_star :=
          (le_max_right η (σ * B / γ)).trans_lt (hW_gt_cap.trans hw_gt_W)
        linarith [(div_lt_iff₀ hγ).mp hcap]
      nlinarith
    · have hx_lat : x_star ∈ cylLateralBoundary Ω := by
        rw [← frontier_cylDomain, frontier, (isOpen_cylDomain hΩ.isOpen).interior_eq]
        exact ⟨hstar_cl, hx_dom⟩
      obtain ⟨hc1, hbc_star⟩ := hbc t_star ht_Ioc x_star hx_lat hw_pos
      have hy_fr : cylCrossProj x_star ∈ frontier Ω := (mem_cylLateralBoundary_iff.mp hx_lat).2
      obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ hy_fr
      have hν_cyl : HasInwardUnitNormalAt (cylDomain Ω) (cylLiftNormal ν') x_star := by
        have := hasInwardUnitNormalAt_cylLiftNormal hn_pos hν' (axialCoord x_star)
        rwa [cylCoordInsert_cylCrossProj_axialCoord hn_pos] at this
      obtain ⟨-, -, ⟨ε, hε_pos, hray⟩, -⟩ := hasInwardUnitNormalAt_iff.mp hν_cyl
      have hW_diff : DifferentiableAt ℝ (W t_star) x_star :=
        (hc1.differentiableAt one_ne_zero).sub
          ((hφ_c2.contDiffAt.differentiableAt (by decide)).const_mul σ)
      have hinner_nonpos : inner ℝ (gradient (W t_star) x_star) (cylLiftNormal ν') ≤ 0 :=
        inner_gradient_nonpos_of_isMaxOn_ray hW_diff ⟨ε, hε_pos, fun r hr ↦
          hglobal_max t_star hstar_K.1 _ (subset_closure (hray r hr))⟩
      have hgrad_W : gradient (W t_star) x_star =
          gradient (w t_star) x_star - σ • gradient φ_bar x_star := by
        have hsub : W t_star = w t_star - σ • φ_bar := rfl
        rw [hsub, TauCeti.gradient_sub (hc1.differentiableAt one_ne_zero)
          (show DifferentiableAt ℝ (σ • φ_bar) x_star from
            (hφ_c2.contDiffAt.differentiableAt (by decide)).const_mul σ)]
        simp [TauCeti.gradient_const_smul]
      have hinner_φ : inner ℝ (gradient φ_bar x_star) (cylLiftNormal ν') =
          inner ℝ (gradient d (cylCrossProj x_star)) ν' := by
        rw [gradient_cylBar hn_pos hd_c2 x_star, cylLiftNormal_def,
          inner_cylCoordInsert hn_pos, mul_zero, add_zero]
      have hneg_d : inner ℝ (gradient d (cylCrossProj x_star)) ν' < 0 :=
        hd_neg _ hy_fr ν' hν'
      have hpos_w : 0 ≤ inner ℝ (gradient (w t_star) x_star) (cylLiftNormal ν') :=
        hbc_star ν' hν'
      rw [hgrad_W, inner_sub_left, real_inner_smul_left, hinner_φ] at hinner_nonpos
      nlinarith
  have htend_rhs : Tendsto (fun σ : ℝ ↦ max η (σ * B / γ) + σ * φ_bar x₀_pt) (𝓝[>] 0)
      (𝓝 (max η (0 * B / γ) + 0 * φ_bar x₀_pt)) := by
    have hc : Continuous (fun σ : ℝ ↦ max η (σ * B / γ) + σ * φ_bar x₀_pt) :=
      (continuous_const.max ((continuous_id.mul continuous_const).div_const γ)).add
        (continuous_id.mul continuous_const)
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_eq : max η (0 * B / γ) + 0 * φ_bar x₀_pt = η := by
    simp [max_eq_left hη]
  rw [hlim_eq] at htend_rhs
  exact ge_of_tendsto htend_rhs (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ by
    linarith [hstep σ hσ])

private lemma nonpos_of_parabolic_lipschitz_cyl
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀)
    {a b L M_w : ℝ} (hL : 0 ≤ L)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ closure (cylDomain Ω)))
    (hbdd : ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω), w t x ≤ M_w)
    (hinit : ∀ x ∈ closure (cylDomain Ω), w a x ≤ 0)
    (hpde : ∀ t ∈ Ioc a b, ∀ x ∈ cylDomain Ω, 0 < w t x →
      DifferentiableAt ℝ (fun s ↦ w s x) t ∧ ContDiffAt ℝ 2 (w t) x ∧
      deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x ≤ L * w t x)
    (hbc : ∀ t ∈ Ioc a b, ∀ x ∈ cylLateralBoundary Ω, 0 < w t x →
      ContDiffAt ℝ 1 (w t) x ∧
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
        HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
          0 ≤ inner ℝ (gradient (w t) x) (cylLiftNormal ν')) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω), w t x ≤ 0 := by
  let lam : ℝ := L + 1
  have hlam_pos : 0 < lam := by positivity
  let e : ℝ → ℝ := fun t ↦ Real.exp (-lam * (t - a))
  let z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ e t * w t x
  have he_pos : ∀ t : ℝ, 0 < e t := fun t ↦ Real.exp_pos _
  have he_le1 : ∀ t ∈ Icc a b, e t ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have he_deriv : ∀ t : ℝ, HasDerivAt e (-lam * e t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -lam * (s - a)) (-lam) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (-lam)
    simpa [e, mul_comm] using h1.exp
  have hz_cont : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ closure (cylDomain Ω)) := by
    have he_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ e p.1) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).comp
        continuous_fst
    exact he_c.continuousOn.mul hcont
  have hz_bdd :
      ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω), z t x ≤ max M_w 0 := by
    intro t ht x hx
    have h1 : z t x ≤ e t * max M_w 0 :=
      mul_le_mul_of_nonneg_left ((hbdd t ht x hx).trans (le_max_left _ _)) (he_pos t).le
    exact h1.trans (mul_le_of_le_one_left (le_max_right M_w 0) (he_le1 t ht))
  have hz_init : ∀ x ∈ closure (cylDomain Ω), z a x ≤ 0 := fun x hx ↦
    mul_nonpos_of_nonneg_of_nonpos (he_pos a).le (hinit x hx)
  have hz_le : ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω), z t x ≤ 0 :=
    le_of_parabolic_dissipative_cyl hn hΩ hk zero_lt_one le_rfl hz_cont hz_bdd hz_init
      (fun t ht x hx hz_pos ↦ by
        have hw_pos : 0 < w t x := pos_of_mul_pos_right hz_pos (he_pos t).le
        obtain ⟨hdt, hc2, hpde_w⟩ := hpde t ht x hx hw_pos
        have hdt_z : HasDerivAt (fun s ↦ z s x)
            (-lam * e t * w t x + e t * deriv (fun s ↦ w s x) t) t :=
          show HasDerivAt (e * fun s ↦ w s x) _ t from
            ((he_deriv t).mul hdt.hasDerivAt).congr_deriv (by ring)
        refine ⟨hdt_z.differentiableAt, contDiffAt_const.mul hc2, ?_⟩
        rw [hdt_z.deriv, stationaryDriftOp_const_mul]
        have hmul : e t * (deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x) ≤
            e t * (L * w t x) := mul_le_mul_of_nonneg_left hpde_w (he_pos t).le
        dsimp [z, lam]; linarith)
      (fun t ht x hx hz_pos ↦ by
        have hw_pos : 0 < w t x := pos_of_mul_pos_right hz_pos (he_pos t).le
        obtain ⟨hc1, hbc_w⟩ := hbc t ht x hx hw_pos
        refine ⟨contDiffAt_const.mul hc1, fun ν' hν' ↦ ?_⟩
        have hgrad : gradient (z t) x = e t • gradient (w t) x := by
          change gradient (e t • w t) x = _; simp [TauCeti.gradient_const_smul]
        rw [hgrad, real_inner_smul_left]
        exact mul_nonneg (he_pos t).le (hbc_w ν' hν'))
  intro t ht x hx
  exact nonpos_of_mul_nonpos_right (hz_le t ht x hx) (he_pos t)

end ParabolicCylComparison

/-! ### Bistable nonlinearity tail estimates and truncated ancient comparison -/

section TruncatedAncientComparison

private lemma bistable_lipschitz_and_tail_dissipative {f : ℝ → ℝ} {θ : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) :
    (∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      f b - f a ≤ L_f * (b - a)) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ γ : ℝ, 0 < γ ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ δ → f b - f a ≤ -γ * (b - a)) ∧
      (∀ a b : ℝ, 1 - δ ≤ a → a ≤ b → b ≤ 1 → f b - f a ≤ -γ * (b - a)) := by
  obtain ⟨-, -, hf_c2, -, -, hdf0, hdf1, -, -, -⟩ := isAdmissibleInvadingBistable_iff.mp hf
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdf_cont : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf_c2.continuousOn_derivWithin hud (by decide)
  have hf_diff_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f s ∧
      deriv f s = derivWithin f (Icc 0 1) s := fun s hs ↦ by
    have hnhd : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hda : DifferentiableAt ℝ f s :=
      ((hf_c2.differentiableOn (by decide) s ⟨hs.1.le, hs.2.le⟩).differentiableAt hnhd)
    exact ⟨hda, (derivWithin_of_mem_nhds hnhd).symm⟩
  have hmvt_le : ∀ {p q C : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 →
      (∀ s ∈ Ioo p q, derivWithin f (Icc 0 1) s ≤ C) →
      f q - f p ≤ C * (q - p) := by
    intro p q C hp0 hpq hq1 hle
    have hsub : Icc p q ⊆ Icc 0 1 := fun s hs ↦ ⟨hp0.trans hs.1, hs.2.trans hq1⟩
    exact (convex_Icc p q).image_sub_le_mul_sub_of_deriv_le
      (hf_c2.continuousOn.mono hsub)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hf_diff_Ioo s ⟨hp0.trans_lt hs.1, hs.2.trans_le hq1⟩).1.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hf_diff_Ioo s ⟨hp0.trans_lt hs.1, hs.2.trans_le hq1⟩).2]
        exact hle s hs)
      p ⟨le_rfl, hpq⟩ q ⟨hpq, le_rfl⟩ hpq
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf_cont
  have hLip :
      ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        f b - f a ≤ L_f * (b - a) :=
    ⟨max L₀ 0, le_max_right L₀ 0, fun a ha b hb hab ↦
      hmvt_le ha.1 hab hb.2 fun s hs ↦ by
        have h1 : |derivWithin f (Icc 0 1) s| ≤ L₀ := by
          simpa [Real.norm_eq_abs] using hL₀ s ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩
        exact (le_abs_self _).trans (h1.trans (le_max_left L₀ 0))⟩
  have h0_ev := (hdf_cont 0 ⟨le_rfl, zero_le_one⟩).eventually
    (Iio_mem_nhds (show derivWithin f (Icc 0 1) 0 < derivWithin f (Icc 0 1) 0 / 2 by linarith))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h0_ev)
  have h1_ev := (hdf_cont 1 ⟨zero_le_one, le_rfl⟩).eventually
    (Iio_mem_nhds (show derivWithin f (Icc 0 1) 1 < derivWithin f (Icc 0 1) 1 / 2 by linarith))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h1_ev)
  let δ : ℝ := min (1 / 8) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let γ : ℝ := min (-(derivWithin f (Icc 0 1) 0) / 2) (-(derivWithin f (Icc 0 1) 1) / 2)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
  refine ⟨hLip, δ, hδ_pos, hδ_lt, γ, hγ_pos, ?_, ?_⟩
  · intro a b ha0 hab hbδ
    refine hmvt_le ha0 hab (by linarith) fun s hs ↦ ?_
    have hs_dist : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha0.trans_lt hs.1)]
      have hle : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hs.2]
    have hlt := hδ₁ hs_dist ⟨ha0.trans hs.1.le, by linarith [hs.2]⟩
    linarith [min_le_left (-(derivWithin f (Icc 0 1) 0) / 2) (-(derivWithin f (Icc 0 1) 1) / 2)]
  · intro a b haδ hab hb1
    refine hmvt_le (by linarith) hab hb1 fun s hs ↦ ?_
    have hs_dist : dist s 1 < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
      have hle : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hs.1]
    have hlt := hδ₂ hs_dist ⟨by linarith [hs.1], hs.2.le.trans hb1⟩
    linarith [min_le_right (-(derivWithin f (Icc 0 1) 0) / 2) (-(derivWithin f (Icc 0 1) 1) / 2)]

private lemma exists_positive_gap_on_Icc {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_sm : StrictMono φ) {A B shift : ℝ} (hAB : A ≤ B) (hshift : 0 < shift) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Icc A B, η ≤ φ (z + shift) - φ z := by
  have hcont : Continuous (fun z : ℝ ↦ φ (z + shift) - φ z) :=
    (hφ_cont.comp (continuous_id.add continuous_const)).sub hφ_cont
  obtain ⟨z₀, hz₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hAB) hcont.continuousOn
  exact ⟨φ (z₀ + shift) - φ z₀, sub_pos.mpr (hφ_sm (by linarith)), fun z hz ↦ hmin hz⟩

private lemma deriv_time_shift {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t τ : ℝ}
    (hdt : DifferentiableAt ℝ (fun s ↦ u s x) (t + τ)) :
    DifferentiableAt ℝ (fun s ↦ u (s + τ) x) t ∧
      deriv (fun s ↦ u (s + τ) x) t = deriv (fun s ↦ u s x) (t + τ) := by
  have h : HasDerivAt (fun s ↦ u (s + τ) x) (deriv (fun s ↦ u s x) (t + τ)) t := by
    simpa [Function.comp_def] using hdt.hasDerivAt.comp t ((hasDerivAt_id t).add_const τ)
  exact ⟨h.differentiableAt, h.deriv⟩

private lemma stationaryDriftOp_diff_le {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    stationaryDriftOp k (fun y ↦ f y - g y) x =
      stationaryDriftOp k f x - stationaryDriftOp k g x := by
  simpa using stationaryDriftOp_sub_const_mul (k := k) (σ := 1) hf hg

private lemma sub_le_of_forall_pos_shift_right {f : ℝ → ℝ} {c t : ℝ}
    (hcont : ContinuousAt f t) (hle : ∀ τ : ℝ, 0 < τ → c ≤ f (t + τ)) :
    c ≤ f t := by
  have htend : Tendsto (fun τ : ℝ ↦ f (t + τ)) (𝓝[>] 0) (𝓝 (f t)) := by
    have hc : Continuous fun τ : ℝ ↦ t + τ := continuous_const.add continuous_id
    have hadd : Tendsto (fun τ : ℝ ↦ t + τ) (𝓝[>] 0) (𝓝 t) := by
      simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact hcont.tendsto.comp hadd
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hle)

private lemma le_of_forall_pos_shift_left {f : ℝ → ℝ} {c t : ℝ}
    (hcont : ContinuousAt f t) (hle : ∀ τ : ℝ, 0 < τ → f (t - τ) ≤ c) :
    f t ≤ c := by
  have htend : Tendsto (fun τ : ℝ ↦ f (t - τ)) (𝓝[>] 0) (𝓝 (f t)) := by
    have hc : Continuous fun τ : ℝ ↦ t - τ := continuous_const.sub continuous_id
    have hsub : Tendsto (fun τ : ℝ ↦ t - τ) (𝓝[>] 0) (𝓝 t) := by
      simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact hcont.tendsto.comp hsub
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hle)

/-- Positive-locus subsolution branch of the Fife–McLeod truncated ancient cylindrical comparison
principle: any positive-locus cylindrical subsolution `v_sub` asymptotically dominated by `(φ, c)`
as `t → -∞` satisfies `v_sub ≤ u` everywhere on `ℝ × closure (cylDomain Ω)`. -/
theorem truncatedAncientCylindrical_comparison_subsol
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u)
    {v_sub : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsPositiveLocusCylSubsol Ω k f v_sub)
    (hdom : AsymptoticallyDominatedByWave Ω φ c v_sub) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v_sub t x ≤ u t x := by
  obtain ⟨⟨L_f, hLf_nonneg, hLf⟩, δ, hδ_pos, hδ_lt, γ, hγ_pos, htail0, htail1⟩ :=
    bistable_lipschitz_and_tail_dissipative hf
  obtain ⟨hc_pos, hφ_diff, -, -, -, hφ'_pos, hφ_bot, hφ_top⟩ :=
    isPosInvadingBistableWave_iff.mp hφ
  have hφ_sm : StrictMono φ := strictMono_of_deriv_pos hφ'_pos
  obtain ⟨hu_cont, hu_dt, hu_c1, hu_c2, hu_pde, hu_bc⟩ := isEntireCylSol_iff.mp hu
  obtain ⟨hv_cont, hv_dt, hv_c1, hv_c2, hv_le1, hv_pde, hv_bc⟩ :=
    isPositiveLocusCylSubsol_iff.mp hv
  obtain ⟨Z_low, hZ_low⟩ := eventually_atBot.mp
    (hφ_bot.eventually (gt_mem_nhds (half_pos hδ_pos)))
  obtain ⟨Z_high, hZ_high⟩ := eventually_atTop.mp
    (hφ_top.eventually (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith)))
  let M₀ : ℝ := max (max (-Z_low) Z_high) 0
  have hM₀_low : ∀ z ≤ -M₀, φ z < δ / 2 := fun z hz ↦
    hZ_low z (by linarith [le_max_left (-Z_low) Z_high, le_max_left (max (-Z_low) Z_high) 0])
  have hM₀_high : ∀ z ≥ M₀, 1 - δ / 2 < φ z := fun z hz ↦
    hZ_high z (by linarith [le_max_right (-Z_low) Z_high, le_max_left (max (-Z_low) Z_high) 0])
  have hshift_le : ∀ τ : ℝ, 0 < τ → ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω),
      v_sub t x ≤ u (t + τ) x := by
    intro τ hτ
    have hcτ_pos : 0 < c * τ := mul_pos hc_pos hτ
    let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ v_sub t x - u (t + τ) x
    have hw_cont : ContinuousOn (Function.uncurry w) (univ ×ˢ closure (cylDomain Ω)) := by
      have hu_shift : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u (p.1 + τ) p.2)
          (univ ×ˢ closure (cylDomain Ω)) :=
        hu_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
          (fun p hp ↦ ⟨mem_univ _, hp.2⟩)
      exact hv_cont.sub hu_shift
    have hw_bdd : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), w t x ≤ 1 := fun t x hx ↦ by
      dsimp [w]; linarith [hv_le1 t x hx, (hb_u (t + τ) x hx).1]
    have hw_bc : ∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, 0 < w t x →
        ContDiffAt ℝ 1 (w t) x ∧ ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
          0 ≤ inner ℝ (gradient (w t) x) (cylLiftNormal ν') := by
      intro t x hx hw_pos
      have hx_cl : x ∈ closure (cylDomain Ω) := by
        rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
      have hv_pos : 0 < v_sub t x := by
        dsimp [w] at hw_pos; linarith [(hb_u (t + τ) x hx_cl).1]
      refine ⟨(hv_c1 t x hx_cl).sub (hu_c1 (t + τ) x hx_cl), fun ν' hν' ↦ ?_⟩
      have hgrad : gradient (w t) x = gradient (v_sub t) x - gradient (u (t + τ)) x :=
        TauCeti.gradient_sub ((hv_c1 t x hx_cl).differentiableAt one_ne_zero)
          ((hu_c1 (t + τ) x hx_cl).differentiableAt one_ne_zero)
      rw [hgrad, inner_sub_left, hu_bc (t + τ) x hx ν' hν', sub_zero]
      exact hv_bc t x hx hv_pos ν' hν'
    have hw_diff_pde : ∀ t : ℝ, ∀ x ∈ cylDomain Ω, 0 < w t x →
        DifferentiableAt ℝ (fun s ↦ w s x) t ∧ ContDiffAt ℝ 2 (w t) x ∧
        deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x ≤
          f (v_sub t x) - f (u (t + τ) x) := by
      intro t x hx hw_pos
      have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure hx
      have hv_pos : 0 < v_sub t x := by
        dsimp [w] at hw_pos; linarith [(hb_u (t + τ) x hx_cl).1]
      obtain ⟨hu_sdt, hu_sd_eq⟩ := deriv_time_shift (u := u) (x := x) (t := t) (τ := τ)
        (hu_dt (t + τ) x hx_cl)
      have hdt_w : HasDerivAt (fun s ↦ w s x)
          (deriv (fun s ↦ v_sub s x) t - deriv (fun s ↦ u s x) (t + τ)) t := by
        have h := (hv_dt t x hx_cl).hasDerivAt.sub hu_sdt.hasDerivAt
        rwa [hu_sd_eq] at h
      refine ⟨hdt_w.differentiableAt, (hv_c2 t x hx).sub (hu_c2 (t + τ) x hx), ?_⟩
      rw [hdt_w.deriv, stationaryDriftOp_diff_le (hv_c2 t x hx) (hu_c2 (t + τ) x hx)]
      linarith [hv_pde t x hx hv_pos, hu_pde (t + τ) x hx]
    obtain ⟨η_τ, hητ_pos, hητ⟩ := exists_positive_gap_on_Icc hφ_diff.continuous hφ_sm
      (show -M₀ - c * τ ≤ M₀ by linarith [le_max_right (max (-Z_low) Z_high) 0]) hcτ_pos
    let ε₀ : ℝ := min (δ / 4) (η_τ / 4)
    have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
    obtain ⟨T_u0, hTu0⟩ := radiatesFromWaveAtBot_iff.mp hr_u ε₀ hε₀_pos
    obtain ⟨T_v0, hTv0⟩ := asymptoticallyDominatedByWave_iff.mp hdom ε₀ hε₀_pos
    let T₀ : ℝ := min (T_u0 - τ) T_v0
    have htail_dissip : ∀ t ≤ T₀, ∀ x ∈ closure (cylDomain Ω), 0 < w t x →
        f (v_sub t x) - f (u (t + τ) x) ≤ -γ * w t x := by
      intro t ht x hx hw_pos
      have ht_u : t + τ ≤ T_u0 := by linarith [ht.trans (min_le_left _ _)]
      have ht_v : t ≤ T_v0 := ht.trans (min_le_right _ _)
      have hu_rad := abs_lt.mp (hTu0 (t + τ) ht_u x hx)
      have hv_dom := hTv0 t ht_v x hx
      have hax_eq : axialCoord x + c * (t + τ) = axialCoord x + c * t + c * τ := by ring
      rw [hax_eq] at hu_rad
      set z : ℝ := axialCoord x + c * t
      by_cases hz1 : z ≤ -M₀ - c * τ
      · have hφz : φ z < δ / 2 := hM₀_low z (by linarith)
        have hv_lt : v_sub t x ≤ δ := by linarith [min_le_left (δ / 4) (η_τ / 4)]
        have hu_ge0 : 0 ≤ u (t + τ) x := (hb_u (t + τ) x hx).1
        have huv : u (t + τ) x ≤ v_sub t x := by dsimp [w] at hw_pos; linarith
        exact htail0 (u (t + τ) x) (v_sub t x) hu_ge0 huv hv_lt
      · push Not at hz1
        by_cases hz2 : z ≤ M₀
        · have hgap := hητ z ⟨hz1.le, hz2⟩
          have hε_le : ε₀ ≤ η_τ / 4 := min_le_right _ _
          dsimp [w] at hw_pos; linarith
        · push Not at hz2
          have hφz : 1 - δ / 2 < φ (z + c * τ) := hM₀_high (z + c * τ) (by linarith)
          have hu_gt : 1 - δ ≤ u (t + τ) x := by linarith [min_le_left (δ / 4) (η_τ / 4)]
          have huv : u (t + τ) x ≤ v_sub t x := by dsimp [w] at hw_pos; linarith
          exact htail1 (u (t + τ) x) (v_sub t x) hu_gt huv (hv_le1 t x hx)
    have hle_T₀ : ∀ t ≤ T₀, ∀ x ∈ closure (cylDomain Ω), w t x ≤ 0 := by
      intro t ht x hx
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      rw [zero_add]
      obtain ⟨T_u1, hTu1⟩ := radiatesFromWaveAtBot_iff.mp hr_u (η / 2) (half_pos hη)
      obtain ⟨T_v1, hTv1⟩ := asymptoticallyDominatedByWave_iff.mp hdom (η / 2) (half_pos hη)
      let T₁ : ℝ := min t (min (T_u1 - τ) T_v1)
      have hT₁_le_t : T₁ ≤ t := min_le_left _ _
      have hinit_η : ∀ y ∈ closure (cylDomain Ω), w T₁ y ≤ η := fun y hy ↦ by
        have hT₁_u : T₁ + τ ≤ T_u1 := by
          linarith [(min_le_right t (min (T_u1 - τ) T_v1)).trans (min_le_left (T_u1 - τ) T_v1)]
        have hT₁_v : T₁ ≤ T_v1 :=
          (min_le_right t (min (T_u1 - τ) T_v1)).trans (min_le_right (T_u1 - τ) T_v1)
        have h1 := (abs_lt.mp (hTu1 (T₁ + τ) hT₁_u y hy)).1
        have h2 := hTv1 T₁ hT₁_v y hy
        have hmono : φ (axialCoord y + c * T₁) ≤ φ (axialCoord y + c * (T₁ + τ)) :=
          hφ_sm.monotone (by linarith)
        dsimp [w]; linarith
      exact le_of_parabolic_dissipative_cyl hn hΩ.isSmoothBoundedDomain hk
        hγ_pos hη.le
        (hw_cont.mono (Set.prod_mono (subset_univ _) subset_rfl))
        (fun s _ y hy ↦ hw_bdd s y hy) hinit_η
        (fun s hs y hy hw_pos ↦ by
          obtain ⟨hdt, hc2, hres⟩ := hw_diff_pde s y hy hw_pos
          exact ⟨hdt, hc2, hres.trans (htail_dissip s hs.2 y (subset_closure hy) hw_pos)⟩)
        (fun s _ y hy hw_pos ↦ hw_bc s y hy hw_pos)
        t ⟨hT₁_le_t, ht⟩ x hx
    intro t x hx
    by_cases ht : t ≤ T₀
    · have := hle_T₀ t ht x hx; dsimp [w] at this; linarith
    · push Not at ht
      have hres := nonpos_of_parabolic_lipschitz_cyl hn hΩ.isSmoothBoundedDomain hk
        hLf_nonneg (hw_cont.mono (Set.prod_mono (subset_univ _) subset_rfl))
        (fun s _ y hy ↦ hw_bdd s y hy) (hle_T₀ T₀ le_rfl)
        (fun s _ y hy hw_pos ↦ by
          obtain ⟨hdt, hc2, hpd⟩ := hw_diff_pde s y hy hw_pos
          have hy_cl : y ∈ closure (cylDomain Ω) := subset_closure hy
          have hu_mem : u (s + τ) y ∈ Icc 0 1 := hb_u (s + τ) y hy_cl
          have hv_mem : v_sub s y ∈ Icc 0 1 :=
            ⟨by dsimp [w] at hw_pos; linarith [hu_mem.1], hv_le1 s y hy_cl⟩
          have huv : u (s + τ) y ≤ v_sub s y := by dsimp [w] at hw_pos; linarith
          exact ⟨hdt, hc2, hpd.trans (hLf _ hu_mem _ hv_mem huv)⟩)
        (fun s _ y hy hw_pos ↦ hw_bc s y hy hw_pos)
        t ⟨ht.le, le_rfl⟩ x hx
      dsimp [w] at hres; linarith
  intro t x hx
  exact sub_le_of_forall_pos_shift_right (hu_dt t x hx).continuousAt fun τ hτ ↦
    hshift_le τ hτ t x hx

/-- Sub-unit-locus supersolution branch of the Fife–McLeod truncated ancient cylindrical
comparison principle: any sub-unit-locus cylindrical supersolution `v_sup` asymptotically
dominating `(φ, c)` as `t → -∞` satisfies `u ≤ v_sup` everywhere on
`ℝ × closure (cylDomain Ω)`. -/
theorem truncatedAncientCylindrical_comparison_supersol
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u)
    {v_sup : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSubUnitLocusCylSupersol Ω k f v_sup)
    (hdom : AsymptoticallyDominatesWave Ω φ c v_sup) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ v_sup t x := by
  obtain ⟨⟨L_f, hLf_nonneg, hLf⟩, δ, hδ_pos, hδ_lt, γ, hγ_pos, htail0, htail1⟩ :=
    bistable_lipschitz_and_tail_dissipative hf
  obtain ⟨hc_pos, hφ_diff, -, -, -, hφ'_pos, hφ_bot, hφ_top⟩ :=
    isPosInvadingBistableWave_iff.mp hφ
  have hφ_sm : StrictMono φ := strictMono_of_deriv_pos hφ'_pos
  obtain ⟨hu_cont, hu_dt, hu_c1, hu_c2, hu_pde, hu_bc⟩ := isEntireCylSol_iff.mp hu
  obtain ⟨hv_cont, hv_dt, hv_c1, hv_c2, hv_ge0, hv_pde, hv_bc⟩ :=
    isSubUnitLocusCylSupersol_iff.mp hv
  obtain ⟨Z_low, hZ_low⟩ := eventually_atBot.mp
    (hφ_bot.eventually (gt_mem_nhds (half_pos hδ_pos)))
  obtain ⟨Z_high, hZ_high⟩ := eventually_atTop.mp
    (hφ_top.eventually (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith)))
  let M₀ : ℝ := max (max (-Z_low) Z_high) 0
  have hM₀_low : ∀ z ≤ -M₀, φ z < δ / 2 := fun z hz ↦
    hZ_low z (by linarith [le_max_left (-Z_low) Z_high, le_max_left (max (-Z_low) Z_high) 0])
  have hM₀_high : ∀ z ≥ M₀, 1 - δ / 2 < φ z := fun z hz ↦
    hZ_high z (by linarith [le_max_right (-Z_low) Z_high, le_max_left (max (-Z_low) Z_high) 0])
  have hshift_le : ∀ τ : ℝ, 0 < τ → ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω),
      u (t - τ) x ≤ v_sup t x := by
    intro τ hτ
    have hcτ_pos : 0 < c * τ := mul_pos hc_pos hτ
    let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ u (t - τ) x - v_sup t x
    have hw_cont : ContinuousOn (Function.uncurry w) (univ ×ˢ closure (cylDomain Ω)) := by
      have hu_shift : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u (p.1 - τ) p.2)
          (univ ×ˢ closure (cylDomain Ω)) :=
        hu_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
          (fun p hp ↦ ⟨mem_univ _, hp.2⟩)
      exact hu_shift.sub hv_cont
    have hw_bdd : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), w t x ≤ 1 := fun t x hx ↦ by
      dsimp [w]; linarith [(hb_u (t - τ) x hx).2, hv_ge0 t x hx]
    have hw_bc : ∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, 0 < w t x →
        ContDiffAt ℝ 1 (w t) x ∧ ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
          0 ≤ inner ℝ (gradient (w t) x) (cylLiftNormal ν') := by
      intro t x hx hw_pos
      have hx_cl : x ∈ closure (cylDomain Ω) := by
        rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
      have hv_lt1 : v_sup t x < 1 := by
        dsimp [w] at hw_pos; linarith [(hb_u (t - τ) x hx_cl).2]
      refine ⟨(hu_c1 (t - τ) x hx_cl).sub (hv_c1 t x hx_cl), fun ν' hν' ↦ ?_⟩
      have hgrad : gradient (w t) x = gradient (u (t - τ)) x - gradient (v_sup t) x :=
        TauCeti.gradient_sub ((hu_c1 (t - τ) x hx_cl).differentiableAt one_ne_zero)
          ((hv_c1 t x hx_cl).differentiableAt one_ne_zero)
      rw [hgrad, inner_sub_left, hu_bc (t - τ) x hx ν' hν', zero_sub, neg_nonneg]
      exact hv_bc t x hx hv_lt1 ν' hν'
    have hw_diff_pde : ∀ t : ℝ, ∀ x ∈ cylDomain Ω, 0 < w t x →
        DifferentiableAt ℝ (fun s ↦ w s x) t ∧ ContDiffAt ℝ 2 (w t) x ∧
        deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x ≤
          f (u (t - τ) x) - f (v_sup t x) := by
      intro t x hx hw_pos
      have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure hx
      have hv_lt1 : v_sup t x < 1 := by
        dsimp [w] at hw_pos; linarith [(hb_u (t - τ) x hx_cl).2]
      obtain ⟨hu_sdt, hu_sd_eq⟩ := deriv_time_shift (u := u) (x := x) (t := t) (τ := -τ)
        (by simpa [sub_eq_add_neg] using hu_dt (t - τ) x hx_cl)
      have hu_sdt' : HasDerivAt (fun s ↦ u (s - τ) x) (deriv (fun s ↦ u s x) (t - τ)) t := by
        simpa [sub_eq_add_neg, hu_sd_eq] using hu_sdt.hasDerivAt
      have hdt_w : HasDerivAt (fun s ↦ w s x)
          (deriv (fun s ↦ u s x) (t - τ) - deriv (fun s ↦ v_sup s x) t) t :=
        hu_sdt'.sub (hv_dt t x hx_cl).hasDerivAt
      refine ⟨hdt_w.differentiableAt, (hu_c2 (t - τ) x hx).sub (hv_c2 t x hx), ?_⟩
      rw [hdt_w.deriv, stationaryDriftOp_diff_le (hu_c2 (t - τ) x hx) (hv_c2 t x hx)]
      linarith [hu_pde (t - τ) x hx, hv_pde t x hx hv_lt1]
    obtain ⟨η_τ, hητ_pos, hητ⟩ := exists_positive_gap_on_Icc hφ_diff.continuous hφ_sm
      (show -M₀ - c * τ ≤ M₀ by linarith [le_max_right (max (-Z_low) Z_high) 0]) hcτ_pos
    let ε₀ : ℝ := min (δ / 4) (η_τ / 4)
    have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
    obtain ⟨T_u0, hTu0⟩ := radiatesFromWaveAtBot_iff.mp hr_u ε₀ hε₀_pos
    obtain ⟨T_v0, hTv0⟩ := asymptoticallyDominatesWave_iff.mp hdom ε₀ hε₀_pos
    let T₀ : ℝ := min T_u0 T_v0
    have htail_dissip : ∀ t ≤ T₀, ∀ x ∈ closure (cylDomain Ω), 0 < w t x →
        f (u (t - τ) x) - f (v_sup t x) ≤ -γ * w t x := by
      intro t ht x hx hw_pos
      have ht_u : t - τ ≤ T_u0 := by linarith [ht.trans (min_le_left _ _)]
      have ht_v : t ≤ T_v0 := ht.trans (min_le_right _ _)
      have hu_rad := abs_lt.mp (hTu0 (t - τ) ht_u x hx)
      have hv_dom := hTv0 t ht_v x hx
      have hax_eq : axialCoord x + c * (t - τ) = axialCoord x + c * t - c * τ := by ring
      rw [hax_eq] at hu_rad
      set z : ℝ := axialCoord x + c * t
      by_cases hz1 : z ≤ -M₀
      · have hφz : φ (z - c * τ) < δ / 2 := hM₀_low (z - c * τ) (by linarith)
        have hu_le : u (t - τ) x ≤ δ := by linarith [min_le_left (δ / 4) (η_τ / 4)]
        have hvu : v_sup t x ≤ u (t - τ) x := by dsimp [w] at hw_pos; linarith
        exact htail0 (v_sup t x) (u (t - τ) x) (hv_ge0 t x hx) hvu hu_le
      · push Not at hz1
        by_cases hz2 : z ≤ M₀ + c * τ
        · have hgap := hητ (z - c * τ) ⟨by linarith, by linarith⟩
          rw [sub_add_cancel] at hgap
          have hε_le : ε₀ ≤ η_τ / 4 := min_le_right _ _
          dsimp [w] at hw_pos; linarith
        · push Not at hz2
          have hφz : 1 - δ / 2 < φ z := hM₀_high z (by linarith)
          have hv_ge : 1 - δ ≤ v_sup t x := by linarith [min_le_left (δ / 4) (η_τ / 4)]
          have hvu : v_sup t x ≤ u (t - τ) x := by dsimp [w] at hw_pos; linarith
          exact htail1 (v_sup t x) (u (t - τ) x) hv_ge hvu (hb_u (t - τ) x hx).2
    have hle_T₀ : ∀ t ≤ T₀, ∀ x ∈ closure (cylDomain Ω), w t x ≤ 0 := by
      intro t ht x hx
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      rw [zero_add]
      obtain ⟨T_u1, hTu1⟩ := radiatesFromWaveAtBot_iff.mp hr_u (η / 2) (half_pos hη)
      obtain ⟨T_v1, hTv1⟩ := asymptoticallyDominatesWave_iff.mp hdom (η / 2) (half_pos hη)
      let T₁ : ℝ := min t (min T_u1 T_v1)
      have hT₁_le_t : T₁ ≤ t := min_le_left _ _
      have hinit_η : ∀ y ∈ closure (cylDomain Ω), w T₁ y ≤ η := fun y hy ↦ by
        have hT₁_u : T₁ - τ ≤ T_u1 := by
          linarith [(min_le_right t (min T_u1 T_v1)).trans (min_le_left T_u1 T_v1)]
        have hT₁_v : T₁ ≤ T_v1 :=
          (min_le_right t (min T_u1 T_v1)).trans (min_le_right T_u1 T_v1)
        have h1 := (abs_lt.mp (hTu1 (T₁ - τ) hT₁_u y hy)).2
        have h2 := hTv1 T₁ hT₁_v y hy
        have hmono : φ (axialCoord y + c * (T₁ - τ)) ≤ φ (axialCoord y + c * T₁) :=
          hφ_sm.monotone (by linarith)
        dsimp [w]; linarith
      exact le_of_parabolic_dissipative_cyl hn hΩ.isSmoothBoundedDomain hk
        hγ_pos hη.le
        (hw_cont.mono (Set.prod_mono (subset_univ _) subset_rfl))
        (fun s _ y hy ↦ hw_bdd s y hy) hinit_η
        (fun s hs y hy hw_pos ↦ by
          obtain ⟨hdt, hc2, hres⟩ := hw_diff_pde s y hy hw_pos
          exact ⟨hdt, hc2, hres.trans (htail_dissip s hs.2 y (subset_closure hy) hw_pos)⟩)
        (fun s _ y hy hw_pos ↦ hw_bc s y hy hw_pos)
        t ⟨hT₁_le_t, ht⟩ x hx
    intro t x hx
    by_cases ht : t ≤ T₀
    · have := hle_T₀ t ht x hx; dsimp [w] at this; linarith
    · push Not at ht
      have hres := nonpos_of_parabolic_lipschitz_cyl hn hΩ.isSmoothBoundedDomain hk
        hLf_nonneg (hw_cont.mono (Set.prod_mono (subset_univ _) subset_rfl))
        (fun s _ y hy ↦ hw_bdd s y hy) (hle_T₀ T₀ le_rfl)
        (fun s _ y hy hw_pos ↦ by
          obtain ⟨hdt, hc2, hpd⟩ := hw_diff_pde s y hy hw_pos
          have hy_cl : y ∈ closure (cylDomain Ω) := subset_closure hy
          have hu_mem : u (s - τ) y ∈ Icc 0 1 := hb_u (s - τ) y hy_cl
          have hv_mem : v_sup s y ∈ Icc 0 1 :=
            ⟨hv_ge0 s y hy_cl, by dsimp [w] at hw_pos; linarith [hu_mem.2]⟩
          have hvu : v_sup s y ≤ u (s - τ) y := by dsimp [w] at hw_pos; linarith
          exact ⟨hdt, hc2, hpd.trans (hLf _ hv_mem _ hu_mem hvu)⟩)
        (fun s _ y hy hw_pos ↦ hw_bc s y hy hw_pos)
        t ⟨ht.le, le_rfl⟩ x hx
      dsimp [w] at hres; linarith
  intro t x hx
  exact le_of_forall_pos_shift_left (hu_dt t x hx).continuousAt fun τ hτ ↦
    hshift_le τ hτ t x hx

end TruncatedAncientComparison

end TauCeti.PDE

end
