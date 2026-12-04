module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Smooth Boundary Straightening, Inward Normals, Interior Tangent Balls, and Cylindrical Lift

Under standard Lean axioms, geometric foundations for flattening the smooth lateral boundary
`Γ(Ω)` of a Euclidean
cylinder `D(Ω) = ℝ × Ω ⊆ ℝ^{m+2}`.

## Main declarations

* `TauCeti.PDE.householderIsometry`, `TauCeti.PDE.householderIsometry_single_zero`: explicit
  involutive orthogonal reflection on `ℝ^{m+1}` mapping `e₀` to any given unit vector `ν₀`.
* `TauCeti.PDE.exists_gaussBoundaryChart`: at any boundary point `y₀ ∈ frontier Ω` of a smooth
  bounded domain `Ω ⊆ ℝ^{m+1}`, constructs a `C^∞` local diffeomorphism `eΨ` satisfying
  `eΨ 0 = y₀`, `eΨ z ∈ Ω ↔ 0 < z 0`, and Gauss orthogonality
  `⟪D(eΨ)(z) v, D(eΨ)(z) e₀⟫ = ⟪v, e₀⟫`, together with existence and uniqueness of the inward unit
  normal `HasInwardUnitNormalAt Ω ν₀ y₀` and the interior tangent ball condition
  `ball (y₀ + r • ν₀) r ⊆ Ω`.
* `TauCeti.PDE.exists_interior_tangent_ball`: standalone interior tangent ball corollary for
  Hopf's lemma.
* `TauCeti.PDE.exists_cylBoundaryChart`: lifts `eΨ` to `Φ(x) = (x₀, eΨ(x'))` on `ℝ^{m+2}` with
  simultaneous coordinate-`0` and coordinate-`1` Gauss orthogonality.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff InnerProductSpace

namespace TauCeti.PDE

/-! ### Part 1: Householder orthogonal reflection -/

section Householder

variable {m : ℕ}

private def householderLinear (ν₀ : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  if ν₀ = EuclideanSpace.single 0 1 then LinearMap.id
  else
    let u := EuclideanSpace.single 0 (1 : ℝ) - ν₀
    { toFun := fun v => v - ((2 / ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • u
      map_add' := fun v w => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
        ring_nf }

private theorem householderLinear_norm (ν₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖householderLinear ν₀ v‖ = ‖v‖ := by
  dsimp only [householderLinear]
  split_ifs with h
  · rfl
  · set u : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - ν₀
    have hu : u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have hsq : ‖v - ((2 / ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm v u]
      have hpos : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hun
      field_simp [hpos]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem householderLinear_involutive (ν₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    householderLinear ν₀ (householderLinear ν₀ v) = v := by
  dsimp only [householderLinear]
  split_ifs with h
  · rfl
  · set u : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - ν₀
    have hu : u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hiu : ⟪u, v - ((2 / ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • u⟫_ℝ = -⟪u, v⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hun]
      ring
    rw [hiu]
    simp only [u, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Explicit orthogonal reflection on `EuclideanSpace ℝ (Fin (m + 1))` mapping `e₀` to a unit
vector `ν₀`. -/
public def householderIsometry (ν₀ : EuclideanSpace ℝ (Fin (m + 1))) (_hν₀ : ‖ν₀‖ = 1) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toLinearEquiv :=
      LinearEquiv.ofInvolutive (householderLinear ν₀) (householderLinear_involutive ν₀)
    norm_map' := householderLinear_norm ν₀ }

/-- The Householder reflection `householderIsometry ν₀ hν₀` maps the first basis vector `e₀` to
`ν₀`. -/
public theorem householderIsometry_single_zero {ν₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hν₀ : ‖ν₀‖ = 1) :
    householderIsometry ν₀ hν₀ (EuclideanSpace.single 0 1) = ν₀ := by
  change householderLinear ν₀ (EuclideanSpace.single 0 1) = ν₀
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  dsimp only [householderLinear]
  split_ifs with h
  · exact h.symm
  · set u : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - ν₀
    have hu : u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hcoef : (2 / ‖u‖ ^ 2) * ⟪u, e₀⟫_ℝ = 1 := by
      have hsq : ‖u‖ ^ 2 = 2 * ⟪u, e₀⟫_ℝ := by
        rw [norm_sub_sq_real, he₀, hν₀, inner_sub_left, real_inner_self_eq_norm_sq, he₀,
          real_inner_comm ν₀ e₀]
        ring
      have hne : ⟪u, e₀⟫_ℝ ≠ 0 := right_ne_zero_of_mul (hsq ▸ hun)
      rw [hsq]
      field_simp [hne]
    change e₀ - ((2 / ‖u‖ ^ 2) * ⟪u, e₀⟫_ℝ) • u = ν₀
    rw [hcoef, one_smul]
    simp [u, e₀]

end Householder

/-! ### Part 2: `C^∞` Gauss-lemma boundary straightening, inward normals, and tangent balls -/

section GaussChart

variable {m : ℕ}

/-- The gradient of a smooth (`C^∞`) real-valued function on `EuclideanSpace ℝ (Fin d)` is
smooth. -/
public theorem contDiff_gradient_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp hfd

/-- A continuous linear endomorphism of a finite-dimensional real normed space with nonzero
determinant is induced by a continuous linear equivalence. -/
public theorem continuousLinearEquiv_of_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hdet : A.det ≠ 0) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A := by
  have hbij : Function.Bijective A.toLinearMap :=
    (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet.isUnit)
  refine ⟨(LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

private theorem contDiffOn_symm_of_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {e : OpenPartialHomeomorph E E} {U : Set E} (hU : IsOpen U) (hUs : U ⊆ e.source)
    (hcd : ContDiffOn ℝ ∞ e U) (hdet : ∀ x ∈ U, (fderiv ℝ e x).det ≠ 0) :
    ContDiffOn ℝ ∞ e.symm (e '' U) := by
  intro y hy
  rcases hy with ⟨x, hxU, rfl⟩
  have hxs : x ∈ e.source := hUs hxU
  have hyt : e x ∈ e.target := e.map_source hxs
  have hsymm : e.symm (e x) = x := e.left_inv hxs
  have hcdx : ContDiffAt ℝ ∞ e x := hcd.contDiffAt (hU.mem_nhds hxU)
  obtain ⟨L, hL⟩ := continuousLinearEquiv_of_det_ne_zero (hdet x hxU)
  have hfd : HasFDerivAt e (L : E →L[ℝ] E) x := by
    rw [hL]
    exact (hcdx.differentiableAt (by simp)).hasFDerivAt
  have hsymm_cd : ContDiffAt ℝ ∞ e.symm (e x) :=
    e.contDiffAt_symm hyt (by rwa [hsymm]) (by rwa [hsymm])
  exact hsymm_cd.contDiffWithinAt

private theorem φ_eq_zero_on_frontier {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV : IsOpen V)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ_cont : Continuous φ)
    (hVΩ : V ∩ Ω = V ∩ {y | φ y < 0}) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hyV : y ∈ V) (hyfr : y ∈ frontier Ω) : φ y = 0 := by
  have hy_not : y ∉ Ω := by
    rw [frontier, hΩ_open.interior_eq] at hyfr
    exact hyfr.2
  have hge : 0 ≤ φ y := by
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ V ∩ {x | φ x < 0} := ⟨hyV, hlt⟩
    rw [← hVΩ] at hmem
    exact hy_not hmem.2
  have hle : φ y ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hopen : IsOpen (V ∩ {x | 0 < φ x}) := hV.inter (isOpen_lt continuous_const hφ_cont)
    have hdisj : Disjoint (V ∩ {x | 0 < φ x}) Ω := by
      rw [Set.disjoint_left]
      intro z hz hzΩ
      have hmem : z ∈ V ∩ Ω := ⟨hz.1, hzΩ⟩
      rw [hVΩ] at hmem
      have hz_neg : φ z < 0 := hmem.2
      exact (lt_asymm hz.2) hz_neg
    have hnot : y ∉ closure Ω := by
      rw [_root_.mem_closure_iff]
      push Not
      exact ⟨V ∩ {x | 0 < φ x}, hopen, ⟨hyV, hgt⟩,
        Set.disjoint_iff_inter_eq_empty.1 hdisj⟩
    exact hnot hyfr.1
  exact le_antisymm hle hge

private theorem hasFDerivAt_innerSL_gradient {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (h : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (gradient φ x)) x := by
  refine h.hasFDerivAt.congr_fderiv ?_
  ext v
  rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]

private theorem exists_tangent_ball_of_defining_fn {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_open : IsOpen V)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    {y₀ : EuclideanSpace ℝ (Fin (m + 1))} (hy₀V : y₀ ∈ V) (hφ0 : φ y₀ = 0)
    (hgrad0 : gradient φ y₀ ≠ 0) (hVΩ : V ∩ Ω = V ∩ {y | φ y < 0}) :
    let ν₀ : EuclideanSpace ℝ (Fin (m + 1)) := (-‖gradient φ y₀‖⁻¹) • gradient φ y₀
    ∃ r > 0, ball (y₀ + r • ν₀) r ⊆ Ω := by
  intro ν₀
  let c₀ : ℝ := ‖gradient φ y₀‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.2 hgrad0
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hc₀_pos),
      inv_mul_cancel₀ hc₀_pos.ne']
  have hgrad_eq : gradient φ y₀ = (-c₀) • ν₀ := by
    simp only [ν₀, c₀, smul_smul]
    rw [show -‖gradient φ y₀‖ * -‖gradient φ y₀‖⁻¹ = 1 by field_simp [hc₀_pos.ne'], one_smul]
  obtain ⟨ρ, hρ, hρV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV_open.mem_nhds hy₀V)
  have hgrad_cd : ContDiff ℝ ∞ (gradient φ) := contDiff_gradient_of_contDiff hφ_cd
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall y₀ ρ).exists_bound_of_continuousOn
    (hgrad_cd.continuous_fderiv (by simp)).continuousOn
  have hgrad_lip : ∀ y ∈ closedBall y₀ ρ,
      ‖gradient φ y - gradient φ y₀‖ ≤ |M₂| * ‖y - y₀‖ := by
    intro y hy
    have hbound := (convex_closedBall y₀ ρ).norm_image_sub_le_of_norm_fderiv_le
      (f := gradient φ) (C := |M₂|)
      (fun z _ => hgrad_cd.differentiable (by simp) z)
      (fun z hz => (hM₂ z hz).trans (le_abs_self _))
      (Metric.mem_closedBall_self hρ.le) hy
    simpa [dist_eq_norm] using hbound
  let r : ℝ := min (ρ / 3) (c₀ / (2 * (|M₂| + 1)))
  have hr_pos : 0 < r := lt_min (by linarith) (by positivity)
  refine ⟨r, hr_pos, fun y hy => ?_⟩
  have hy_dist : ‖y - y₀‖ < 2 * r := by
    have h1 : ‖y - (y₀ + r • ν₀)‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y - y₀‖ = ‖(y - (y₀ + r • ν₀)) + r • ν₀‖ := by congr 1; abel
      _ ≤ ‖y - (y₀ + r • ν₀)‖ + ‖r • ν₀‖ := norm_add_le _ _
      _ < r + r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hν₀_norm, mul_one]
          linarith
      _ = 2 * r := by ring
  have hy_cb : y ∈ closedBall y₀ ρ := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [min_le_left (ρ / 3) (c₀ / (2 * (|M₂| + 1)))]
  have hy_V : y ∈ V := hρV hy_cb
  let g : ℝ → ℝ := fun t => φ (y₀ + t • (y - y₀)) - t * ⟪gradient φ y₀, y - y₀⟫_ℝ
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (⟪gradient φ (y₀ + t • (y - y₀)) - gradient φ y₀, y - y₀⟫_ℝ) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => y₀ + s • (y - y₀)) (y - y₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - y₀)).const_add y₀
    have hfd_φ : HasFDerivAt φ (innerSL ℝ (gradient φ (y₀ + t • (y - y₀))))
        (y₀ + t • (y - y₀)) :=
      hasFDerivAt_innerSL_gradient (hφ_cd.differentiable (by simp) _)
    have h1 := hfd_φ.comp_hasDerivAt t hlin
    have h2 : HasDerivAt (fun s : ℝ => s * ⟪gradient φ y₀, y - y₀⟫_ℝ)
        ⟪gradient φ y₀, y - y₀⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient φ y₀, y - y₀⟫_ℝ
    refine (h1.sub h2).congr_deriv ?_
    simp [inner_sub_left]
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ |M₂| * ‖y - y₀‖ ^ 2 := by
    intro t ht
    rw [(hg_deriv t ht).deriv, Real.norm_eq_abs]
    have hzt : y₀ + t • (y - y₀) ∈ closedBall y₀ ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖y - y₀‖ ≤ 1 * ρ :=
            mul_le_mul ht.2 (by simpa [mem_closedBall, dist_eq_norm] using hy_cb) (norm_nonneg _)
              zero_le_one
        _ = ρ := one_mul ρ
    calc |⟪gradient φ (y₀ + t • (y - y₀)) - gradient φ y₀, y - y₀⟫_ℝ|
        ≤ ‖gradient φ (y₀ + t • (y - y₀)) - gradient φ y₀‖ * ‖y - y₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (|M₂| * ‖(y₀ + t • (y - y₀)) - y₀‖) * ‖y - y₀‖ := by
          gcongr; exact hgrad_lip _ hzt
      _ = |M₂| * (t * ‖y - y₀‖) * ‖y - y₀‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ |M₂| * (1 * ‖y - y₀‖) * ‖y - y₀‖ := by gcongr; exact ht.2
      _ = |M₂| * ‖y - y₀‖ ^ 2 := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ_upper : φ y ≤ ⟪gradient φ y₀, y - y₀⟫_ℝ + |M₂| * ‖y - y₀‖ ^ 2 := by
    simp only [g, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, hφ0, zero_mul, sub_zero,
      Real.norm_eq_abs, abs_one, mul_one] at hmv
    linarith [(abs_le.1 hmv).2]
  have hball_ineq : ‖y - y₀‖ ^ 2 < 2 * r * ⟪ν₀, y - y₀⟫_ℝ := by
    have hlt : ‖y - (y₀ + r • ν₀)‖ ^ 2 < r ^ 2 := by
      have h1 : ‖y - (y₀ + r • ν₀)‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
      nlinarith [norm_nonneg (y - (y₀ + r • ν₀))]
    have hexp : ‖y - (y₀ + r • ν₀)‖ ^ 2 =
        ‖y - y₀‖ ^ 2 - 2 * r * ⟪ν₀, y - y₀⟫_ℝ + r ^ 2 := by
      rw [show y - (y₀ + r • ν₀) = (y - y₀) - r • ν₀ by abel, norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hν₀_norm, mul_one, real_inner_comm (y - y₀)]
      ring
    linarith
  have hgrad_ip : ⟪gradient φ y₀, y - y₀⟫_ℝ = -c₀ * ⟪ν₀, y - y₀⟫_ℝ := by
    rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real]
  have hy_ne : y ≠ y₀ := by
    intro heq
    rw [heq, sub_self, norm_zero, inner_zero_right] at hball_ineq
    linarith
  have hnorm_pos : 0 < ‖y - y₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy_ne))
  have hr_le : 2 * r * (|M₂| + 1) ≤ c₀ := by
    have hle : r ≤ c₀ / (2 * (|M₂| + 1)) := min_le_right _ _
    have hden : (0 : ℝ) < 2 * (|M₂| + 1) := by positivity
    rw [le_div_iff₀ hden] at hle
    linarith
  have hφ_neg : φ y < 0 := by
    have h1 : 2 * r * ⟪gradient φ y₀, y - y₀⟫_ℝ < -c₀ * ‖y - y₀‖ ^ 2 := by
      rw [hgrad_ip]
      have hmul := mul_lt_mul_of_pos_left hball_ineq hc₀_pos
      linarith
    have h2 : 2 * r * (|M₂| * ‖y - y₀‖ ^ 2) < c₀ * ‖y - y₀‖ ^ 2 := by nlinarith
    have h3 : 2 * r * φ y < 0 := by
      have h4 := mul_le_mul_of_nonneg_left hφ_upper (by positivity : 0 ≤ 2 * r)
      linarith
    nlinarith
  have hmem : y ∈ V ∩ {x | φ x < 0} := ⟨hy_V, hφ_neg⟩
  rw [← hVΩ] at hmem
  exact hmem.2

/-- **Gauss-lemma `C^∞` boundary straightening at `y₀ ∈ frontier Ω`** for any smooth bounded domain
`Ω ⊆ ℝ^{m+1}`, together with existence/uniqueness of the inward unit normal `ν₀` and an interior
tangent ball `ball (y₀ + r_b • ν₀) r_b ⊆ Ω`. -/
public theorem exists_gaussBoundaryChart {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain Ω) {y₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₀ : y₀ ∈ frontier Ω) :
    ∃ (eΨ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (m + 1))))
      (ν₀ : EuclideanSpace ℝ (Fin (m + 1))) (r₀ : ℝ),
      0 < r₀ ∧
      eΨ 0 = y₀ ∧
      ball 0 r₀ ⊆ eΨ.source ∧
      ContDiffOn ℝ ∞ eΨ (ball 0 r₀) ∧
      ContDiffOn ℝ ∞ eΨ.symm (eΨ '' ball 0 r₀) ∧
      (∀ z ∈ ball 0 r₀, (fderiv ℝ eΨ z).det ≠ 0) ∧
      (∀ z ∈ ball 0 r₀, ∀ v,
        ⟪fderiv ℝ eΨ z v, fderiv ℝ eΨ z (EuclideanSpace.single 0 1)⟫_ℝ =
          ⟪v, EuclideanSpace.single 0 1⟫_ℝ) ∧
      (∀ z ∈ ball 0 r₀, eΨ z ∈ Ω ↔ 0 < z 0) ∧
      (∀ z ∈ ball 0 r₀, z 0 = 0 → eΨ z ∈ frontier Ω) ∧
      ‖ν₀‖ = 1 ∧
      fderiv ℝ eΨ 0 (EuclideanSpace.single 0 1) = ν₀ ∧
      HasInwardUnitNormalAt Ω ν₀ y₀ ∧
      (∀ ν', HasInwardUnitNormalAt Ω ν' y₀ → ν' = ν₀) ∧
      (∃ r_b > 0, ball (y₀ + r_b • ν₀) r_b ⊆ Ω) := by
  obtain ⟨hΩ_open, _, hbd⟩ := isSmoothBoundedDomain_iff.1 hΩ
  obtain ⟨V, φ, hV_open, hy₀V, hφ_cd, hφ0, hgrad0, hVΩ⟩ := hbd y₀ hy₀
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let c₀ : ℝ := ‖gradient φ y₀‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.2 hgrad0
  let ν₀ : EuclideanSpace ℝ (Fin (m + 1)) := (-c₀⁻¹) • gradient φ y₀
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hc₀_pos),
      inv_mul_cancel₀ hc₀_pos.ne']
  have hgrad_eq : gradient φ y₀ = (-c₀) • ν₀ := by
    simp only [ν₀, smul_smul]
    rw [show -c₀ * -c₀⁻¹ = 1 by field_simp [hc₀_pos.ne'], one_smul]
  let Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    householderIsometry ν₀ hν₀_norm
  have hQe₀ : Q e₀ = ν₀ := householderIsometry_single_zero hν₀_norm
  -- Step 1: Straighten `{φ = 0}` via `F w = (-c₀⁻¹ * φ(y₀ + Q w)) • e₀ + (w - w 0 • e₀)`.
  let πtan : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ e₀).smulRight e₀
  have hπtan_apply : ∀ w, πtan w = w - w 0 • e₀ := fun w => by
    simp [πtan, e₀, EuclideanSpace.inner_single_left]
  have hπtan_zero : ∀ w, (πtan w) 0 = 0 := fun w => by
    rw [hπtan_apply]; simp [e₀]
  have hπtan_norm : ∀ w, ‖πtan w‖ ≤ ‖w‖ := fun w => by
    have hsq : ‖πtan w‖ ^ 2 + (w 0) ^ 2 = ‖w‖ ^ 2 := by
      rw [hπtan_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, he₀_norm, one_pow, mul_one, EuclideanSpace.inner_single_right]
      simp only [conj_trivial, one_mul]
      ring
    nlinarith [norm_nonneg (πtan w), norm_nonneg w, sq_nonneg (w 0)]
  let F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun w => (-c₀⁻¹ * φ (y₀ + Q w)) • e₀ + πtan w
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hF_cd : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ (fun w => y₀ + Q w) :=
      contDiff_const.add Q.toContinuousLinearEquiv.contDiff
    have h2 : ContDiff ℝ ∞ (fun w => -c₀⁻¹ * φ (y₀ + Q w)) :=
      contDiff_const.mul (hφ_cd.comp h1)
    exact (h2.smul contDiff_const).add πtan.contDiff
  let idE : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ContinuousLinearEquiv.refl ℝ _
  have hF_fderiv0 : HasFDerivAt F (idE : _ →L[ℝ] _) 0 := by
    have haff : HasFDerivAt (fun w => y₀ + Q w) Q.toContinuousLinearMap 0 := by
      simpa using (Q.toContinuousLinearMap.hasFDerivAt (x := 0)).const_add y₀
    have hφ_fd : HasFDerivAt φ (innerSL ℝ (gradient φ y₀)) (y₀ + Q 0) := by
      simpa using hasFDerivAt_innerSL_gradient (hφ_cd.differentiable (by simp) y₀)
    have hcomp : HasFDerivAt (fun w => φ (y₀ + Q w))
        ((innerSL ℝ (gradient φ y₀)).comp Q.toContinuousLinearMap) 0 :=
      hφ_fd.comp 0 haff
    have hsc : HasFDerivAt (fun w => -c₀⁻¹ * φ (y₀ + Q w))
        ((-c₀⁻¹) • ((innerSL ℝ (gradient φ y₀)).comp Q.toContinuousLinearMap)) 0 :=
      hcomp.const_mul (-c₀⁻¹)
    have hsum := (hsc.smul_const e₀).add (πtan.hasFDerivAt (x := 0))
    refine hsum.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    have hQv : Q.toContinuousLinearMap v = Q v := rfl
    have he₀_ip : ⟪e₀, v⟫_ℝ = v 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    simp only [idE, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, hQv, hgrad_eq, inner_smul_left,
      conj_trivial, smul_eq_mul, ← hQe₀, Q.inner_map_map, he₀_ip, hπtan_apply,
      ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    have h1 : -c₀⁻¹ * (-c₀ * v 0) = v 0 := by field_simp [hc₀_pos.ne']
    rw [h1, add_sub_cancel]
  let eF := hF_cd.contDiffAt.toOpenPartialHomeomorph F hF_fderiv0 (by simp)
  have heF_coe : (eF : _ → _) = F := ContDiffAt.toOpenPartialHomeomorph_coe ..
  have h0_eFs : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ eF.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source ..
  have h0_eFt : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ eF.target := by
    rw [← hF0, ← heF_coe]
    exact eF.map_source h0_eFs
  have heFs0 : eF.symm 0 = 0 := by
    have := eF.left_inv h0_eFs
    rwa [heF_coe, hF0] at this
  have hgrad_cd : ContDiff ℝ ∞ (gradient φ) := contDiff_gradient_of_contDiff hφ_cd
  have hS1_open : IsOpen (eF.source ∩ {w | (fderiv ℝ F w).det ≠ 0} ∩
      {w | y₀ + Q w ∈ V} ∩ {w | gradient φ (y₀ + Q w) ≠ 0}) := by
    have hcont_det : Continuous (fun w => (fderiv ℝ F w).det) :=
      ContinuousLinearMap.continuous_det.comp (hF_cd.continuous_fderiv (by simp))
    have hcont_aff : Continuous (fun w => y₀ + Q w) := continuous_const.add Q.continuous
    refine ((eF.open_source.inter (isOpen_ne.preimage hcont_det)).inter
      (hV_open.preimage hcont_aff)).inter (isOpen_ne.preimage (hgrad_cd.continuous.comp hcont_aff))
  have h0_S1 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈
      eF.source ∩ {w | (fderiv ℝ F w).det ≠ 0} ∩
      {w | y₀ + Q w ∈ V} ∩ {w | gradient φ (y₀ + Q w) ≠ 0} := by
    refine ⟨⟨⟨h0_eFs, ?_⟩, ?_⟩, ?_⟩
    · change (fderiv ℝ F 0).det ≠ 0
      rw [hF_fderiv0.fderiv]
      simp [idE, ContinuousLinearMap.det]
    · simpa using hy₀V
    · simpa using hgrad0
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.1 hS1_open 0 h0_S1
  have hopen_inv : IsOpen (eF.target ∩ eF.symm ⁻¹' ball 0 δ₁) :=
    eF.continuousOn_invFun.isOpen_inter_preimage eF.open_target isOpen_ball
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.1 hopen_inv 0
    ⟨h0_eFt, by rw [mem_preimage, heFs0]; exact Metric.mem_ball_self hδ₁⟩
  have hδ₂_t : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) δ₂ ⊆ eF.target :=
    fun z hz => (hδ₂_sub hz).1
  have hδ₂_maps : MapsTo eF.symm (ball 0 δ₂) (ball 0 δ₁) := fun z hz => (hδ₂_sub hz).2
  have heFs_cd : ContDiffOn ℝ ∞ eF.symm (ball 0 δ₂) := by
    have himg : ContDiffOn ℝ ∞ eF.symm (eF '' ball 0 δ₁) :=
      contDiffOn_symm_of_det_ne_zero isOpen_ball
        (fun w hw => (hδ₁_sub hw).1.1.1)
        (by rw [heF_coe]; exact hF_cd.contDiffOn)
        (fun w hw => by rw [heF_coe]; exact (hδ₁_sub hw).1.1.2)
    refine himg.mono fun z hz => ⟨eF.symm z, hδ₂_maps hz, eF.right_inv (hδ₂_t hz)⟩
  -- Step 2: Boundary parametrization `γ z = y₀ + Q (eF.symm (πtan z))` and inward normal field `ν`.
  let γ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z => y₀ + Q (eF.symm (πtan z))
  have hγ0 : γ 0 = y₀ := by simp [γ, heFs0]
  have hπtan_maps : MapsTo πtan (ball 0 δ₂) (ball 0 δ₂) := fun z hz => by
    simp only [mem_ball, dist_zero_right] at hz ⊢
    exact (hπtan_norm z).trans_lt hz
  have hγ_cd : ContDiffOn ℝ ∞ γ (ball 0 δ₂) :=
    contDiffOn_const.add
      (Q.toContinuousLinearEquiv.contDiff.contDiffOn.comp
        (heFs_cd.comp πtan.contDiff.contDiffOn hπtan_maps) (mapsTo_univ _ _))
  have hγ_φ0 : ∀ z ∈ ball 0 δ₂, φ (γ z) = 0 := fun z hz => by
    have hpt := hδ₂_t (hπtan_maps hz)
    have hinv : F (eF.symm (πtan z)) = πtan z := by
      rw [← heF_coe]; exact eF.right_inv hpt
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x 0) hinv
    simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hπtan_zero, add_zero, e₀,
      PiLp.ofLp_single, Pi.single_eq_same, mul_one] at h0
    have hne : -c₀⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc₀_pos.ne')
    exact (mul_eq_zero.1 h0).resolve_left hne
  have hγ_grad_ne : ∀ z ∈ ball 0 δ₂, gradient φ (γ z) ≠ 0 := fun z hz =>
    (hδ₁_sub (hδ₂_maps (hπtan_maps hz))).2
  let ν : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y => (-(‖gradient φ y‖⁻¹)) • gradient φ y
  have hν_y₀ : ν y₀ = ν₀ := rfl
  have hν_norm : ∀ z ∈ ball 0 δ₂, ‖ν (γ z)‖ = 1 := fun z hz => by
    have hpos : 0 < ‖gradient φ (γ z)‖ := norm_pos_iff.2 (hγ_grad_ne z hz)
    simp only [ν, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hpos),
      inv_mul_cancel₀ hpos.ne']
  have hνγ_cd : ContDiffOn ℝ ∞ (fun z => ν (γ z)) (ball 0 δ₂) := by
    intro z hz
    have hcdγ : ContDiffAt ℝ ∞ (fun w => gradient φ (γ w)) z :=
      hgrad_cd.contDiffAt.comp z (hγ_cd.contDiffAt (isOpen_ball.mem_nhds hz))
    have hne : gradient φ (γ z) ≠ 0 := hγ_grad_ne z hz
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w => ‖gradient φ (γ w)‖) z := hcdγ.norm ℝ hne
    have hinv_cd : ContDiffAt ℝ ∞ (fun w => -(‖gradient φ (γ w)‖⁻¹)) z :=
      (hnorm_cd.inv (norm_ne_zero_iff.2 hne)).neg
    exact (hinv_cd.smul hcdγ).contDiffWithinAt
  -- Step 3: Gauss-lemma map `Ψ z = γ z + z 0 • ν (γ z)`.
  let Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z => γ z + z 0 • ν (γ z)
  have hΨ0 : Ψ 0 = y₀ := by simp [Ψ, hγ0]
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (ball 0 δ₂) :=
    hγ_cd.add (((EuclideanSpace.proj (0 : Fin (m + 1))).contDiff.contDiffOn).smul hνγ_cd)
  have hγ_e₀ : ∀ z ∈ ball 0 δ₂, fderiv ℝ γ z e₀ = 0 := fun z hz => by
    have hev : (fun t : ℝ => γ (z + t • e₀)) =ᶠ[𝓝 0] fun _ => γ z := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hπ : πtan (z + t • e₀) = πtan z := by
        rw [map_add, map_smul, hπtan_apply e₀]; simp [e₀]
      simp [γ, hπ]
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    have hlin : HasFDerivAt (fun t : ℝ => z + t • e₀) L 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const e₀).const_add z
    have hdiff : HasFDerivAt γ (fderiv ℝ γ z) (z + (0 : ℝ) • e₀) := by
      simpa using ((hγ_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have hd1 := hdiff.comp (0 : ℝ) hlin
    have hd2 : HasFDerivAt (fun t : ℝ => γ (z + t • e₀))
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (γ z) (0 : ℝ)).congr_of_eventuallyEq hev
    have := congrArg (fun T : ℝ →L[ℝ] _ => T 1) (hd1.unique hd2)
    simpa [L] using this
  have hνγ_e₀ : ∀ z ∈ ball 0 δ₂, fderiv ℝ (fun w => ν (γ w)) z e₀ = 0 := fun z hz => by
    have hev : (fun t : ℝ => ν (γ (z + t • e₀))) =ᶠ[𝓝 0] fun _ => ν (γ z) := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hπ : πtan (z + t • e₀) = πtan z := by
        rw [map_add, map_smul, hπtan_apply e₀]; simp [e₀]
      simp [γ, hπ]
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    have hlin : HasFDerivAt (fun t : ℝ => z + t • e₀) L 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const e₀).const_add z
    have hdiff : HasFDerivAt (fun w => ν (γ w)) (fderiv ℝ (fun w => ν (γ w)) z)
        (z + (0 : ℝ) • e₀) := by
      simpa using ((hνγ_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have hd1 := hdiff.comp (0 : ℝ) hlin
    have hd2 : HasFDerivAt (fun t : ℝ => ν (γ (z + t • e₀)))
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (ν (γ z)) (0 : ℝ)).congr_of_eventuallyEq hev
    have := congrArg (fun T : ℝ →L[ℝ] _ => T 1) (hd1.unique hd2)
    simpa [L] using this
  have hγ_orth : ∀ z ∈ ball 0 δ₂, ∀ v, ⟪fderiv ℝ γ z v, ν (γ z)⟫_ℝ = 0 := fun z hz v => by
    have hev : (fun w => φ (γ w)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hγ_φ0
    have hfd_zero : fderiv ℝ (fun w => φ (γ w)) z = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hdiff_γ := (hγ_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hfd_φ : HasFDerivAt φ (innerSL ℝ (gradient φ (γ z))) (γ z) :=
      hasFDerivAt_innerSL_gradient (hφ_cd.differentiable (by simp) (γ z))
    have hcomp := (hfd_φ.comp z hdiff_γ.hasFDerivAt).fderiv
    have h0 : ⟪gradient φ (γ z), fderiv ℝ γ z v⟫_ℝ = 0 := by
      have := congrArg (fun L : _ →L[ℝ] ℝ => L v) (hcomp.symm.trans hfd_zero)
      simpa using this
    rw [real_inner_comm]
    simp only [ν, inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
  have hνγ_orth : ∀ z ∈ ball 0 δ₂, ∀ v,
      ⟪fderiv ℝ (fun w => ν (γ w)) z v, ν (γ z)⟫_ℝ = 0 := fun z hz v => by
    have hev : (fun w => ⟪ν (γ w), ν (γ w)⟫_ℝ) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => by
        dsimp only
        rw [real_inner_self_eq_norm_sq, hν_norm w hw, one_pow]
    have hfd_zero : fderiv ℝ (fun w => ⟪ν (γ w), ν (γ w)⟫_ℝ) z = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hdiff := (hνγ_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hprod := (hdiff.hasFDerivAt.inner ℝ hdiff.hasFDerivAt).fderiv
    have h0 := congrArg (fun L : _ →L[ℝ] ℝ => L v) (hprod.symm.trans hfd_zero)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at h0
    have hcomm : ⟪ν (γ z), fderiv ℝ (fun w => ν (γ w)) z v⟫_ℝ =
        ⟪fderiv ℝ (fun w => ν (γ w)) z v, ν (γ z)⟫_ℝ := real_inner_comm _ _
    linarith
  have hΨ_fderiv_formula : ∀ z ∈ ball 0 δ₂, ∀ v,
      fderiv ℝ Ψ z v = fderiv ℝ γ z v + v 0 • ν (γ z) +
        z 0 • fderiv ℝ (fun w => ν (γ w)) z v := fun z hz v => by
    have hdiff_γ := (hγ_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hdiff_ν := (hνγ_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    let p0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
    have hΨ_p0 : Ψ = γ + ⇑p0 • fun w => ν (γ w) := rfl
    have hfd := (hdiff_γ.hasFDerivAt.add (p0.hasFDerivAt.smul hdiff_ν.hasFDerivAt)).fderiv
    have := congrArg (fun L : _ →L[ℝ] _ => L v) hfd
    rw [← hΨ_p0] at this
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, p0, PiLp.proj_apply] at this
    rw [this]
    abel
  have hΨ_e₀ : ∀ z ∈ ball 0 δ₂, fderiv ℝ Ψ z e₀ = ν (γ z) := fun z hz => by
    rw [hΨ_fderiv_formula z hz e₀, hγ_e₀ z hz, hνγ_e₀ z hz]
    simp [e₀]
  have hΨ_gauss : ∀ z ∈ ball 0 δ₂, ∀ v,
      ⟪fderiv ℝ Ψ z v, fderiv ℝ Ψ z e₀⟫_ℝ = ⟪v, e₀⟫_ℝ := fun z hz v => by
    rw [hΨ_e₀ z hz, hΨ_fderiv_formula z hz v, inner_add_left, inner_add_left,
      hγ_orth z hz v, zero_add]
    have h1 : ⟪v 0 • ν (γ z), ν (γ z)⟫_ℝ = v 0 := by
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hν_norm z hz, one_pow,
        mul_one]
    have h2 : ⟪z 0 • fderiv ℝ (fun w => ν (γ w)) z v, ν (γ z)⟫_ℝ = 0 := by
      rw [inner_smul_left, conj_trivial, hνγ_orth z hz v, mul_zero]
    rw [h1, h2, add_zero]
    simp [e₀, EuclideanSpace.inner_single_right]
  have hΨ_fderiv0 : HasFDerivAt Ψ (Q.toContinuousLinearEquiv : _ →L[ℝ] _) 0 := by
    have hdiff_Ψ :=
      (hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₂))).differentiableAt
        (by simp)
    refine hdiff_Ψ.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    rw [hΨ_fderiv_formula 0 (Metric.mem_ball_self hδ₂) v]
    have heFs_fd0 : HasFDerivAt eF.symm (idE : _ →L[ℝ] _) 0 := by
      have hd_s :=
        (heFs_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₂))).differentiableAt
          (by simp)
      have hF_fd0' : HasFDerivAt eF (idE : _ →L[ℝ] _) (eF.symm 0) := by
        rw [heFs0, heF_coe]; exact hF_fderiv0
      have hcomp := hF_fd0'.comp 0 hd_s.hasFDerivAt
      have hid : HasFDerivAt (fun z => eF (eF.symm z)) (idE : _ →L[ℝ] _) 0 :=
        (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin (m + 1)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (eF.open_target.mem_nhds h0_eFt) fun z hz => eF.right_inv hz)
      have heq := hcomp.unique hid
      refine hd_s.hasFDerivAt.congr_fderiv ?_
      simpa [idE] using heq
    have hγ_fd0 : fderiv ℝ γ 0 v = Q (πtan v) := by
      have heFs_fd0' : HasFDerivAt eF.symm (idE : _ →L[ℝ] _) (πtan 0) := by
        simpa using heFs_fd0
      have h1 : HasFDerivAt (fun z => eF.symm (πtan z)) ((idE : _ →L[ℝ] _).comp πtan) 0 :=
        heFs_fd0'.comp 0 (πtan.hasFDerivAt (x := 0))
      have h2 : HasFDerivAt γ
          (Q.toContinuousLinearMap.comp ((idE : _ →L[ℝ] _).comp πtan)) 0 := by
        simpa [γ] using (Q.toContinuousLinearMap.hasFDerivAt.comp 0 h1).const_add y₀
      rw [h2.fderiv]
      simp [idE]
    rw [hγ_fd0, hγ0, hν_y₀, ← hQe₀]
    simp only [PiLp.zero_apply, zero_smul, add_zero, hπtan_apply, map_sub, map_smul,
      sub_add_cancel]
    rfl
  -- Step 4: Invert `Ψ` at `0` via `ContDiffAt.toOpenPartialHomeomorph` and shrink to `ball 0 r₀`.
  have hΨ_cd0 : ContDiffAt ℝ ∞ Ψ 0 :=
    hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₂))
  let eΨ := hΨ_cd0.toOpenPartialHomeomorph Ψ hΨ_fderiv0 (by simp)
  have heΨ_coe : (eΨ : _ → _) = Ψ := ContDiffAt.toOpenPartialHomeomorph_coe ..
  have h0_eΨs : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ eΨ.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source ..
  have hneg0 : ⟪gradient φ (γ 0 + (0 : ℝ) • ν (γ 0)), ν (γ 0)⟫_ℝ < 0 := by
    rw [zero_smul, add_zero, hγ0, hν_y₀, hgrad_eq, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hν₀_norm]
    linarith
  have hcont_ip : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ =>
      ⟪gradient φ (γ p.1 + p.2 • ν (γ p.1)), ν (γ p.1)⟫_ℝ) (ball 0 δ₂ ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ => γ p.1)
        (ball 0 δ₂ ×ˢ univ) := hγ_cd.continuousOn.comp continuousOn_fst (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ => ν (γ p.1))
        (ball 0 δ₂ ×ˢ univ) := hνγ_cd.continuousOn.comp continuousOn_fst (fun p hp => hp.1)
    exact (hgrad_cd.continuous.comp_continuousOn (h1.add (continuousOn_snd.smul h2))).inner h2
  have hcont_ip0 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ =>
      ⟪gradient φ (γ p.1 + p.2 • ν (γ p.1)), ν (γ p.1)⟫_ℝ) (0, 0) :=
    hcont_ip.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hδ₂, trivial⟩)
  obtain ⟨r₁, hr₁, hr₁_neg⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 hcont_ip0.tendsto
      (-⟪gradient φ (γ 0 + (0 : ℝ) • ν (γ 0)), ν (γ 0)⟫_ℝ) (by linarith))
  have hS2_open : IsOpen (eΨ.source ∩ ball 0 δ₂ ∩ {z | (fderiv ℝ Ψ z).det ≠ 0} ∩
      (Ψ ⁻¹' V)) := by
    have hdet_cont : ContinuousOn (fun z => (fderiv ℝ Ψ z).det) (ball 0 δ₂) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (hΨ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
    have h2 : IsOpen (ball 0 δ₂ ∩ {z | (fderiv ℝ Ψ z).det ≠ 0}) :=
      hdet_cont.isOpen_inter_preimage isOpen_ball isOpen_ne
    have h3 : IsOpen (ball 0 δ₂ ∩ Ψ ⁻¹' V) :=
      hΨ_cd.continuousOn.isOpen_inter_preimage isOpen_ball hV_open
    have heq : eΨ.source ∩ ball 0 δ₂ ∩ {z | (fderiv ℝ Ψ z).det ≠ 0} ∩ (Ψ ⁻¹' V) =
        eΨ.source ∩ (ball 0 δ₂ ∩ {z | (fderiv ℝ Ψ z).det ≠ 0}) ∩ (ball 0 δ₂ ∩ Ψ ⁻¹' V) := by
      ext z
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, h2, h4⟩,
        fun ⟨⟨h1, h2, h3⟩, _, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    rw [heq]
    exact (eΨ.open_source.inter h2).inter h3
  have h0_S2 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈
      eΨ.source ∩ ball 0 δ₂ ∩ {z | (fderiv ℝ Ψ z).det ≠ 0} ∩ (Ψ ⁻¹' V) := by
    refine ⟨⟨⟨h0_eΨs, Metric.mem_ball_self hδ₂⟩, ?_⟩, ?_⟩
    · change (fderiv ℝ Ψ 0).det ≠ 0
      rw [hΨ_fderiv0.fderiv]
      exact Q.toContinuousLinearEquiv.toLinearEquiv.isUnit_det'.ne_zero
    · simpa [hΨ0] using hy₀V
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.1 hS2_open 0 h0_S2
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hr₀_sub : ball 0 r₀ ⊆ eΨ.source ∩ ball 0 δ₂ ∩ {z | (fderiv ℝ Ψ z).det ≠ 0} ∩ (Ψ ⁻¹' V) :=
    (ball_subset_ball (min_le_right _ _)).trans hr₂_sub
  have hmem_Ω_iff : ∀ z ∈ ball 0 r₀, Ψ z ∈ Ω ↔ 0 < z 0 := fun z hz => by
    have hzV : Ψ z ∈ V := (hr₀_sub hz).2
    have hzδ : z ∈ ball 0 δ₂ := (hr₀_sub hz).1.1.2
    have hz_r₁ : ‖z‖ < r₁ := (mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _)
    have hz0_abs : |z 0| < r₁ := (PiLp.norm_apply_le z 0).trans_lt hz_r₁
    have hanti : StrictAntiOn (fun t : ℝ => φ (γ z + t • ν (γ z))) (Ioo (-r₁) r₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo (-r₁) r₁) ?_ ?_
      · exact (hφ_cd.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      · intro t ht
        rw [interior_Ioo] at ht
        have hdist : dist (z, t) (0, 0) < r₁ := by
          rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
          exact max_lt hz_r₁ (abs_lt.2 ht)
        have hlt := hr₁_neg hdist
        rw [Real.dist_eq, abs_lt] at hlt
        have hip_neg : ⟪gradient φ (γ z + t • ν (γ z)), ν (γ z)⟫_ℝ < 0 := by linarith [hlt.2]
        have hd : HasDerivAt (fun s : ℝ => φ (γ z + s • ν (γ z)))
            ⟪gradient φ (γ z + t • ν (γ z)), ν (γ z)⟫_ℝ t := by
          have hlin : HasDerivAt (fun s : ℝ => γ z + s • ν (γ z)) (ν (γ z)) t := by
            simpa using ((hasDerivAt_id t).smul_const (ν (γ z))).const_add (γ z)
          have hfd_φ : HasFDerivAt φ (innerSL ℝ (gradient φ (γ z + t • ν (γ z))))
              (γ z + t • ν (γ z)) :=
            hasFDerivAt_innerSL_gradient (hφ_cd.differentiable (by simp) _)
          refine (hfd_φ.comp_hasDerivAt t hlin).congr_deriv ?_
          simp
        rw [hd.deriv]
        exact hip_neg
    have hφ_iff : φ (Ψ z) < 0 ↔ 0 < z 0 := by
      have h0I : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁⟩
      have hzI : z 0 ∈ Ioo (-r₁) r₁ := abs_lt.1 hz0_abs
      have h0val : φ (γ z + (0 : ℝ) • ν (γ z)) = 0 := by
        rw [zero_smul, add_zero, hγ_φ0 z hzδ]
      constructor
      · intro hlt
        by_contra hle
        push Not at hle
        rcases hle.lt_or_eq with hneg | heq
        · linarith [hanti hzI h0I hneg, h0val]
        · dsimp only [Ψ] at hlt
          rw [heq, zero_smul, add_zero, hγ_φ0 z hzδ] at hlt
          exact lt_irrefl 0 hlt
      · intro hpos
        have hlt := hanti h0I hzI hpos
        dsimp only at hlt
        rw [h0val] at hlt
        exact hlt
    constructor
    · intro hΩz
      have hmem : Ψ z ∈ V ∩ Ω := ⟨hzV, hΩz⟩
      rw [hVΩ] at hmem
      exact hφ_iff.1 hmem.2
    · intro hpos
      have hmem : Ψ z ∈ V ∩ {y | φ y < 0} := ⟨hzV, hφ_iff.2 hpos⟩
      rw [← hVΩ] at hmem
      exact hmem.2
  have hmem_fr : ∀ z ∈ ball 0 r₀, z 0 = 0 → Ψ z ∈ frontier Ω := fun z hz hz0 => by
    rw [frontier, hΩ_open.interior_eq]
    refine ⟨?_, fun hΩz => lt_irrefl 0 (hz0 ▸ (hmem_Ω_iff z hz).1 hΩz)⟩
    have hcont : ContinuousAt Ψ z :=
      hΨ_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hr₀_sub hz).1.1.2)
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    obtain ⟨ρ', hρ', hρ'sub⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds hU)
    let t : ℝ := min ρ ρ' / 2
    have ht_pos : 0 < t := half_pos (lt_min hρ hρ')
    have hzt : z + t • e₀ ∈ ball z ρ' := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he₀_norm, mul_one]
      exact (half_lt_self (lt_min hρ hρ')).trans_le (min_le_right _ _)
    have hzt0 : z + t • e₀ ∈ ball 0 r₀ := by
      refine hρU ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he₀_norm, mul_one]
      exact (half_lt_self (lt_min hρ hρ')).trans_le (min_le_left _ _)
    refine ⟨Ψ (z + t • e₀), hρ'sub hzt, (hmem_Ω_iff _ hzt0).2 ?_⟩
    simp [hz0, e₀, ht_pos]
  have hinward : HasInwardUnitNormalAt Ω ν₀ y₀ := by
    refine hasInwardUnitNormalAt_iff.2 ⟨hy₀, hν₀_norm, ?_, ?_⟩
    · refine ⟨r₀, hr₀, fun r hr => ?_⟩
      have hre : r • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀ := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
          he₀_norm, mul_one]
        exact hr.2
      have hval : Ψ (r • e₀) = y₀ + r • ν₀ := by
        have hπ : πtan (r • e₀) = 0 := by rw [map_smul, hπtan_apply e₀]; simp [e₀]
        simp [Ψ, γ, hπ, heFs0, hν_y₀, e₀]
      rw [← hval]
      exact (hmem_Ω_iff _ hre).2 (by simp [e₀, hr.1])
    · intro τ hτ
      let u : EuclideanSpace ℝ (Fin (m + 1)) := Q.symm τ
      have hu0 : u 0 = 0 := by
        have h1 : ⟪u, e₀⟫_ℝ = 0 := by
          rw [← Q.inner_map_map u e₀, hQe₀, LinearIsometryEquiv.apply_symm_apply, hτ]
        simpa [e₀, EuclideanSpace.inner_single_right] using h1
      refine ⟨fun t => Ψ (t • u), by simp [hΨ0], ?_, ?_⟩
      · have hlin : HasDerivAt (fun t : ℝ => t • u) u 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
        have hfd0 : HasFDerivAt Ψ (Q.toContinuousLinearEquiv : _ →L[ℝ] _) ((0 : ℝ) • u) := by
          simpa using hΨ_fderiv0
        refine (hfd0.comp_hasDerivAt 0 hlin).congr_deriv ?_
        simp [u]
      · have hcont : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
        have hnhds : {t : ℝ | t • u ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_ball.preimage hcont).mem_nhds (by simp [hr₀])
        filter_upwards [hnhds] with t ht
        exact hmem_fr (t • u) ht (by simp [hu0])
  have huniq : ∀ ν', HasInwardUnitNormalAt Ω ν' y₀ → ν' = ν₀ := fun ν' hν' => by
    obtain ⟨_, hν'_norm, ⟨ε, hε, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.1 hν'
    have horth : ∀ τ, ⟪τ, ν'⟫_ℝ = 0 → ⟪ν₀, τ⟫_ℝ = 0 := fun τ hτ => by
      obtain ⟨c, hc0, hcd, hcfr⟩ := htan τ hτ
      have hcV : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ V :=
        hcd.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hc0.symm ▸ hy₀V))
      have hφc0 : (fun t => φ (c t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [hcV, hcfr] with t htV htfr
        exact φ_eq_zero_on_frontier hΩ_open hV_open hφ_cd.continuous hVΩ htV htfr
      have hd1 : HasDerivAt (fun t => φ (c t)) ⟪gradient φ y₀, τ⟫_ℝ 0 := by
        have hfd_φ : HasFDerivAt φ (innerSL ℝ (gradient φ y₀)) (c 0) := by
          rw [hc0]
          exact hasFDerivAt_innerSL_gradient (hφ_cd.differentiable (by simp) y₀)
        refine (hfd_φ.comp_hasDerivAt 0 hcd).congr_deriv ?_
        simp
      have hd2 : HasDerivAt (fun t => φ (c t)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hφc0
      have h0 : ⟪gradient φ y₀, τ⟫_ℝ = 0 := hd1.unique hd2
      rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real] at h0
      exact (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 hc₀_pos.ne')
    let τ : EuclideanSpace ℝ (Fin (m + 1)) := ν₀ - ⟪ν₀, ν'⟫_ℝ • ν'
    have hτ : ⟪τ, ν'⟫_ℝ = 0 := by
      simp only [τ, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hν'_norm, one_pow, mul_one, sub_self]
    have hsq1 : ⟪ν₀, ν'⟫_ℝ ^ 2 = 1 := by
      have h0 := horth τ hτ
      simp only [τ, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hν₀_norm, one_pow] at h0
      linarith
    rcases sq_eq_one_iff.1 hsq1 with h1 | hm1
    · have hnorm0 : ‖ν' - ν₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hν'_norm, hν₀_norm, real_inner_comm ν₀ ν', h1]
        ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
    · exfalso
      have heq_neg : ν' = -ν₀ := by
        have hnorm0 : ‖ν' + ν₀‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hν'_norm, hν₀_norm, real_inner_comm ν₀ ν', hm1]
          ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
      have hd : HasDerivAt (fun r : ℝ => φ (y₀ + r • ν')) c₀ 0 := by
        have hlin : HasDerivAt (fun r : ℝ => y₀ + r • ν') ν' 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν').const_add y₀
        have hfd_φ : HasFDerivAt φ (innerSL ℝ (gradient φ y₀)) (y₀ + (0 : ℝ) • ν') := by
          simpa using hasFDerivAt_innerSL_gradient (hφ_cd.differentiable (by simp) y₀)
        refine (hfd_φ.comp_hasDerivAt 0 hlin).congr_deriv ?_
        simp only [innerSL_apply_apply, heq_neg, hgrad_eq, inner_neg_right, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν₀_norm, one_pow, mul_one, neg_neg]
      have hpos_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r⁻¹ * (φ (y₀ + r • ν') - φ y₀) := by
        simpa [smul_eq_mul] using hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hc₀_pos)
      have hray_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), y₀ + r • ν' ∈ Ω :=
        Filter.eventually_of_mem (Ioo_mem_nhdsGT hε) hray
      have hV_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), y₀ + r • ν' ∈ V := by
        have hcont : ContinuousAt (fun r : ℝ => y₀ + r • ν') 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (by simpa using hV_open.mem_nhds hy₀V))
      have hgt_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 : ℝ) < r :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun _ h => h
      obtain ⟨r, hr_pos, hr_sl, hr_Ω, hr_V⟩ :=
        (hgt_ev.and (hpos_ev.and (hray_ev.and hV_ev))).exists
      have hmem : y₀ + r • ν' ∈ V ∩ Ω := ⟨hr_V, hr_Ω⟩
      rw [hVΩ] at hmem
      have hφ_neg : φ (y₀ + r • ν') < 0 := hmem.2
      rw [hφ0, sub_zero] at hr_sl
      exact lt_asymm hφ_neg (pos_of_mul_pos_right hr_sl (inv_nonneg.2 hr_pos.le))
  refine ⟨eΨ, ν₀, r₀, hr₀, by rw [heΨ_coe]; exact hΨ0, fun z hz => (hr₀_sub hz).1.1.1,
    by rw [heΨ_coe]; exact hΨ_cd.mono fun z hz => (hr₀_sub hz).1.1.2,
    contDiffOn_symm_of_det_ne_zero isOpen_ball (fun z hz => (hr₀_sub hz).1.1.1)
      (by rw [heΨ_coe]; exact hΨ_cd.mono fun z hz => (hr₀_sub hz).1.1.2)
      (fun z hz => by rw [heΨ_coe]; exact (hr₀_sub hz).1.2),
    fun z hz => by rw [heΨ_coe]; exact (hr₀_sub hz).1.2,
    fun z hz v => by rw [heΨ_coe]; exact hΨ_gauss z (hr₀_sub hz).1.1.2 v,
    fun z hz => by rw [heΨ_coe]; exact hmem_Ω_iff z hz,
    fun z hz hz0 => by rw [heΨ_coe]; exact hmem_fr z hz hz0,
    hν₀_norm, by rw [heΨ_coe, hΨ_e₀ 0 (Metric.mem_ball_self hδ₂), hγ0, hν_y₀],
    hinward, huniq, exists_tangent_ball_of_defining_fn hV_open hφ_cd hy₀V hφ0 hgrad0 hVΩ⟩

/-- **Interior tangent ball condition for smooth bounded domains:** every boundary point
`y₀ ∈ frontier Ω` admits an inward unit normal `ν₀` and a radius `r > 0` such that
`ball (y₀ + r • ν₀) r ⊆ Ω`. -/
public theorem exists_interior_tangent_ball {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain Ω) {y₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₀ : y₀ ∈ frontier Ω) :
    ∃ (ν₀ : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ),
      HasInwardUnitNormalAt Ω ν₀ y₀ ∧ 0 < r ∧ ball (y₀ + r • ν₀) r ⊆ Ω := by
  obtain ⟨_, ν₀, _, _, _, _, _, _, _, _, _, _, _, _, hinward, _, ⟨r, hr, hball⟩⟩ :=
    exists_gaussBoundaryChart hΩ hy₀
  exact ⟨ν₀, r, hinward, hr, hball⟩

end GaussChart

/-! ### Part 3: Cylindrical lift of the Gauss chart -/

section CylindricalLift

variable {m : ℕ}

private theorem cylCoordInsert_single_zero :
    cylCoordInsert (n := m + 2) (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =
      EuclideanSpace.single (0 : Fin (m + 2)) 1 := by
  ext i
  rw [cylCoordInsert_zero_left (by omega)]
  simp

/-- **Cylindrical lift of the Gauss-lemma boundary chart** at `(s₀, y₀)` (`y₀ ∈ frontier Ω`) in
`ℝ^{m+2}`. -/
public theorem exists_cylBoundaryChart {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain Ω) {y₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₀ : y₀ ∈ frontier Ω) (s₀ : ℝ) :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 2)))
        (EuclideanSpace ℝ (Fin (m + 2))))
      (ν₀ : EuclideanSpace ℝ (Fin (m + 1))) (r₀ : ℝ),
      0 < r₀ ∧
      Φ (cylCoordInsert 0 s₀) = cylCoordInsert y₀ s₀ ∧
      ball (cylCoordInsert 0 s₀) r₀ ⊆ Φ.source ∧
      ContDiffOn ℝ ∞ Φ (ball (cylCoordInsert 0 s₀) r₀) ∧
      ContDiffOn ℝ ∞ Φ.symm (Φ '' ball (cylCoordInsert 0 s₀) r₀) ∧
      (∀ x ∈ ball (cylCoordInsert 0 s₀) r₀, (fderiv ℝ Φ x).det ≠ 0) ∧
      (∀ x ∈ ball (cylCoordInsert 0 s₀) r₀, axialCoord (Φ x) = axialCoord x) ∧
      (∀ y ∈ Φ '' ball (cylCoordInsert 0 s₀) r₀, axialCoord (Φ.symm y) = axialCoord y) ∧
      (∀ x ∈ ball (cylCoordInsert 0 s₀) r₀, Φ x ∈ cylDomain Ω ↔ 0 < x 1) ∧
      (∀ x ∈ ball (cylCoordInsert 0 s₀) r₀, x 1 = 0 → Φ x ∈ cylLateralBoundary Ω) ∧
      (∀ x ∈ ball (cylCoordInsert 0 s₀) r₀, ∀ v,
        ⟪fderiv ℝ Φ x v, fderiv ℝ Φ x (EuclideanSpace.single 0 1)⟫_ℝ =
          ⟪v, EuclideanSpace.single 0 1⟫_ℝ) ∧
      (∀ x ∈ ball (cylCoordInsert 0 s₀) r₀, ∀ v,
        ⟪fderiv ℝ Φ x v, fderiv ℝ Φ x (EuclideanSpace.single 1 1)⟫_ℝ =
          ⟪v, EuclideanSpace.single 1 1⟫_ℝ) ∧
      fderiv ℝ Φ (cylCoordInsert 0 s₀) (EuclideanSpace.single 1 1) = cylLiftNormal ν₀ ∧
      HasInwardUnitNormalAt Ω ν₀ y₀ ∧
      (∀ ν', HasInwardUnitNormalAt Ω ν' y₀ → ν' = ν₀) := by
  obtain ⟨eΨ, ν₀, r₀, hr₀, heΨ0, hball_s, hΨ_cd, hΨs_cd, hΨ_det, hΨ_gauss, hΨ_Ω, hΨ_fr,
    _, hΨ_e0, hinward, huniq, _⟩ := exists_gaussBoundaryChart hΩ hy₀
  have hn : 0 < m + 2 := by omega
  let S := cylSplitEquiv hn
  let Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 2)))
      (EuclideanSpace ℝ (Fin (m + 2))) :=
    { toFun := fun x => cylCoordInsert (eΨ (cylCrossProj x)) (axialCoord x)
      invFun := fun y => cylCoordInsert (eΨ.symm (cylCrossProj y)) (axialCoord y)
      source := cylCrossProj ⁻¹' eΨ.source
      target := cylCrossProj ⁻¹' eΨ.target
      map_source' := fun x hx => by
        simp only [mem_preimage, cylCrossProj_cylCoordInsert hn]
        exact eΨ.map_source hx
      map_target' := fun y hy => by
        simp only [mem_preimage, cylCrossProj_cylCoordInsert hn]
        exact eΨ.map_target hy
      left_inv' := fun x hx => by
        simp only [cylCrossProj_cylCoordInsert hn, axialCoord_cylCoordInsert hn,
          eΨ.left_inv hx, cylCoordInsert_cylCrossProj_axialCoord hn]
      right_inv' := fun y hy => by
        simp only [cylCrossProj_cylCoordInsert hn, axialCoord_cylCoordInsert hn,
          eΨ.right_inv hy, cylCoordInsert_cylCrossProj_axialCoord hn]
      open_source := eΨ.open_source.preimage continuous_cylCrossProj
      open_target := eΨ.open_target.preimage continuous_cylCrossProj
      continuousOn_toFun := by
        have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (m + 2)) =>
            (eΨ (cylCrossProj x), axialCoord x)) (cylCrossProj ⁻¹' eΨ.source) :=
          (eΨ.continuousOn_toFun.comp continuous_cylCrossProj.continuousOn
            (mapsTo_preimage _ _)).prodMk continuous_axialCoord.continuousOn
        exact (continuous_cylCoordInsert (n := m + 2)).comp_continuousOn h1
      continuousOn_invFun := by
        have h1 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin (m + 2)) =>
            (eΨ.symm (cylCrossProj y), axialCoord y)) (cylCrossProj ⁻¹' eΨ.target) :=
          (eΨ.continuousOn_invFun.comp continuous_cylCrossProj.continuousOn
            (mapsTo_preimage _ _)).prodMk continuous_axialCoord.continuousOn
        exact (continuous_cylCoordInsert (n := m + 2)).comp_continuousOn h1 }
  let x₀ : EuclideanSpace ℝ (Fin (m + 2)) := cylCoordInsert 0 s₀
  have hx₀_proj : cylCrossProj x₀ = 0 := cylCrossProj_cylCoordInsert hn 0 s₀
  have hproj_ball : MapsTo (cylCrossProj (n := m + 2)) (ball x₀ r₀) (ball 0 r₀) := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hx
    have hnorm : ‖cylCrossProj x‖ ≤ ‖x - x₀‖ := by
      have hsq : ‖x - x₀‖ ^ 2 = ‖cylCrossProj x‖ ^ 2 + (axialCoord x - s₀) ^ 2 := by
        have hneg : -x₀ = cylCoordInsert (n := m + 2)
            (0 : EuclideanSpace ℝ (Fin (m + 1))) (-s₀) := by
          simpa using (cylCoordInsert_smul (n := m + 2) (-1 : ℝ)
            (0 : EuclideanSpace ℝ (Fin (m + 1))) s₀).symm
        have hsub : x - x₀ = cylCoordInsert (cylCrossProj x) (axialCoord x - s₀) := by
          rw [sub_eq_add_neg, hneg]
          conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn x]
          rw [← cylCoordInsert_add, add_zero, sub_eq_add_neg]
        rw [hsub, norm_cylCoordInsert_sq hn]
      nlinarith [norm_nonneg (cylCrossProj x), norm_nonneg (x - x₀), sq_nonneg (axialCoord x - s₀)]
    exact hnorm.trans_lt hx
  have hball_Φs : ball x₀ r₀ ⊆ Φ.source := fun x hx => hball_s (hproj_ball hx)
  let hproj_clm : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).comp S.toContinuousLinearMap
  let hax_clm : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).comp S.toContinuousLinearMap
  have hproj_clm_eq : (hproj_clm : _ → _) = cylCrossProj (n := m + 2) := by
    funext x; exact congrArg Prod.fst (cylSplitEquiv_apply hn x)
  have hax_clm_eq : (hax_clm : _ → _) = axialCoord (n := m + 2) := by
    funext x; exact congrArg Prod.snd (cylSplitEquiv_apply hn x)
  have hΦ_apply : ∀ x, Φ x = cylCoordInsert (eΨ (cylCrossProj x)) (axialCoord x) := fun _ => rfl
  have hΦ_eq : (Φ : _ → _) = fun x => S.symm (eΨ (hproj_clm x), hax_clm x) := by
    funext x
    rw [hΦ_apply, hproj_clm_eq, hax_clm_eq, cylSplitEquiv_symm_apply hn]
  have hΦs_eq : (Φ.symm : _ → _) = fun y => S.symm (eΨ.symm (hproj_clm y), hax_clm y) := by
    funext y
    change cylCoordInsert (n := m + 2) (eΨ.symm (cylCrossProj y)) (axialCoord y) = _
    rw [hproj_clm_eq, hax_clm_eq, cylSplitEquiv_symm_apply hn]
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (ball x₀ r₀) := by
    rw [hΦ_eq]
    have hmaps : MapsTo hproj_clm (ball x₀ r₀) (ball 0 r₀) := by
      rwa [hproj_clm_eq]
    exact S.symm.contDiff.contDiffOn.comp
      ((hΨ_cd.comp hproj_clm.contDiff.contDiffOn hmaps).prodMk
        hax_clm.contDiff.contDiffOn) (mapsTo_univ _ _)
  have hΦs_cd : ContDiffOn ℝ ∞ Φ.symm (Φ '' ball x₀ r₀) := by
    rw [hΦs_eq]
    have hmaps : MapsTo hproj_clm (Φ '' ball x₀ r₀) (eΨ '' ball 0 r₀) := by
      rintro y ⟨x, hx, rfl⟩
      refine ⟨cylCrossProj x, hproj_ball hx, ?_⟩
      rw [hproj_clm_eq, hΦ_apply, cylCrossProj_cylCoordInsert hn]
    exact S.symm.contDiff.contDiffOn.comp
      ((hΨs_cd.comp hproj_clm.contDiff.contDiffOn hmaps).prodMk
        hax_clm.contDiff.contDiffOn) (mapsTo_univ _ _)
  have hΦ_fderiv : ∀ x ∈ ball x₀ r₀, ∀ v,
      fderiv ℝ Φ x v =
        cylCoordInsert (fderiv ℝ eΨ (cylCrossProj x) (cylCrossProj v)) (axialCoord v) := by
    intro x hx v
    have hdiff_Ψ : DifferentiableAt ℝ (↑eΨ) (hproj_clm x) := by
      rw [hproj_clm_eq]
      exact (hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hproj_ball hx))).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun z => eΨ (hproj_clm z))
        ((fderiv ℝ eΨ (hproj_clm x)).comp hproj_clm) x :=
      hdiff_Ψ.hasFDerivAt.comp x hproj_clm.hasFDerivAt
    have h2 : HasFDerivAt Φ
        (S.symm.toContinuousLinearMap.comp
          (((fderiv ℝ eΨ (hproj_clm x)).comp hproj_clm).prod hax_clm)) x := by
      rw [hΦ_eq]
      exact S.symm.toContinuousLinearMap.hasFDerivAt.comp x (h1.prodMk hax_clm.hasFDerivAt)
    rw [h2.fderiv]
    change S.symm (fderiv ℝ eΨ (hproj_clm x) (hproj_clm v), hax_clm v) = _
    rw [hproj_clm_eq, hax_clm_eq, cylSplitEquiv_symm_apply hn]
  have hΦ_det : ∀ x ∈ ball x₀ r₀, (fderiv ℝ Φ x).det ≠ 0 := by
    intro x hx
    obtain ⟨L, hL⟩ := continuousLinearEquiv_of_det_ne_zero (hΨ_det (cylCrossProj x) (hproj_ball hx))
    let eL : EuclideanSpace ℝ (Fin (m + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
      (S.trans (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans S.symm
    have heq : fderiv ℝ Φ x = (eL : _ →L[ℝ] _) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [hΦ_fderiv x hx v]
      have hLv : L (cylCrossProj v) = fderiv ℝ eΨ (cylCrossProj x) (cylCrossProj v) :=
        congrArg (fun T : _ →L[ℝ] _ => T (cylCrossProj v)) hL
      change _ = S.symm (L (S v).1, (S v).2)
      simp only [S, cylSplitEquiv_apply hn, cylSplitEquiv_symm_apply hn, hLv]
    rw [heq]
    exact eL.toLinearEquiv.isUnit_det'.ne_zero
  have hΦ_e0 : ∀ x ∈ ball x₀ r₀,
      fderiv ℝ Φ x (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    intro x hx
    rw [hΦ_fderiv x hx, show cylCrossProj (EuclideanSpace.single (0 : Fin (m + 2)) 1) = 0 by
        ext j
        rw [cylCrossProj_apply hn, PiLp.ofLp_single]
        have hne : (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [Pi.single_eq_of_ne hne]; rfl,
      map_zero, axialCoord_of_pos hn, PiLp.ofLp_single]
    have h0 : (⟨0, hn⟩ : Fin (m + 2)) = 0 := rfl
    rw [h0, Pi.single_eq_same, cylCoordInsert_single_zero]
  have hΦ_e1 : ∀ x ∈ ball x₀ r₀,
      fderiv ℝ Φ x (EuclideanSpace.single 1 1) =
        cylLiftNormal (fderiv ℝ eΨ (cylCrossProj x) (EuclideanSpace.single 0 1)) := by
    intro x hx
    rw [hΦ_fderiv x hx, show cylCrossProj (EuclideanSpace.single (1 : Fin (m + 2)) 1) =
        EuclideanSpace.single (0 : Fin (m + 1)) 1 by
        ext ⟨k, hk⟩
        rw [cylCrossProj_apply hn]
        by_cases hkz : k = 0
        · subst hkz
          have h1 : (⟨0 + 1, by omega⟩ : Fin (m + 2)) = 1 := rfl
          have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
          rw [PiLp.ofLp_single, PiLp.ofLp_single, h1, h0, Pi.single_eq_same, Pi.single_eq_same]
        · have hne1 : (⟨k + 1, by omega⟩ : Fin (m + 2)) ≠ 1 := by
            intro h; apply hkz; have := congrArg Fin.val h; simp at this; omega
          have hne0 : (⟨k, hk⟩ : Fin (m + 1)) ≠ 0 := by
            intro h; apply hkz; have := congrArg Fin.val h; simpa using this
          rw [PiLp.ofLp_single, PiLp.ofLp_single, Pi.single_eq_of_ne hne1,
            Pi.single_eq_of_ne hne0],
      show axialCoord (EuclideanSpace.single (1 : Fin (m + 2)) 1) = 0 by
        rw [axialCoord_of_pos hn, PiLp.ofLp_single]; simp,
      cylLiftNormal_def]
  refine ⟨Φ, ν₀, r₀, hr₀, by
      rw [hΦ_apply, hx₀_proj, heΨ0, axialCoord_cylCoordInsert hn],
    hball_Φs, hΦ_cd, hΦs_cd, hΦ_det,
    fun x _ => by rw [hΦ_apply, axialCoord_cylCoordInsert hn],
    fun y _ => axialCoord_cylCoordInsert hn _ _,
    fun x hx => by
      rw [hΦ_apply, mem_cylDomain_iff, cylCrossProj_cylCoordInsert hn,
        hΨ_Ω (cylCrossProj x) (hproj_ball hx), cylCrossProj_apply hn]
      simp [hn],
    fun x hx hx1 => by
      rw [hΦ_apply, mem_cylLateralBoundary_iff, cylCrossProj_cylCoordInsert hn]
      exact ⟨hn, hΨ_fr (cylCrossProj x) (hproj_ball hx) (by rw [cylCrossProj_apply hn]; exact hx1)⟩,
    fun x hx v => by
      rw [hΦ_fderiv x hx v, hΦ_e0 x hx]
      have h0s : EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ) =
          cylCoordInsert (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 : ℝ) :=
        (cylCoordInsert_single_zero (m := m)).symm
      conv_lhs => rw [h0s]
      rw [inner_cylCoordInsert hn, inner_zero_right, zero_add, mul_one,
        EuclideanSpace.inner_single_right, axialCoord_of_pos hn]
      simp,
    fun x hx v => by
      rw [hΦ_fderiv x hx v, hΦ_e1 x hx, cylLiftNormal_def, inner_cylCoordInsert hn, mul_zero,
        add_zero, hΨ_gauss (cylCrossProj x) (hproj_ball hx) (cylCrossProj v),
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
        cylCrossProj_apply hn]
      rfl,
    by rw [hΦ_e1 x₀ (Metric.mem_ball_self hr₀), hx₀_proj, hΨ_e0],
    hinward, huniq⟩

end CylindricalLift

end TauCeti.PDE

end
