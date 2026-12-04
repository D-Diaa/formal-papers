module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit
import TauCeti.Topology.IsLocalHomeomorph

/-!
# Montgomery–Zippin Subgroup Neighborhoods and Tube Isotropy Subconjugacy

This module develops the Montgomery–Zippin subgroup neighborhood theorem for closed subgroups of
compact finite-dimensional real Lie groups and deduces the tube isotropy subconjugacy theorem for
continuous actions of compact Lie groups on Hausdorff spaces, together with concrete positive and
sharpness witnesses:

1. **Strictly convex perturbation and Haar center-of-mass calculus**:
   Second-derivative strict convexity bounds for $C^2$ perturbations of the Euclidean squared-norm
   energy $\frac{1}{2}\|w\|^2$, and a Haar-averaged center-of-mass fixed-point lemma for local
   actions of compact Hausdorff groups on closed Euclidean balls.
2. **Exponential slice tubular neighborhoods and Montgomery–Zippin subgroup neighborhoods**:
   Using an $\mathrm{Ad}(G)$-invariant inner product on the Lie algebra $\mathfrak{g}$, its
   orthogonal complement $\mathfrak{q} = \mathfrak{h}^\perp$ to $\mathrm{Lie}(H)$, the product
   exponential chart $\mathfrak{q} \times \mathfrak{h} \to G$, and local separation of
   $\exp(\mathfrak{q})$ from the closed subgroup $H$, we construct a smooth $H$-invariant left-slice
   projection $\pi : T_\delta \to V$ on an open tube $T_\delta$ around $H$ and prove
   `LieGroup.exists_isOpen_subconjugate_of_isClosed`,
   `LieGroup.exists_isOpen_isSubconjugate_of_isClosed`,
   `TopologicalGroup.IsFiniteDimRealLieGroup.exists_isOpen_subconjugate_of_isClosed`, and
   `TopologicalGroup.IsFiniteDimRealLieGroup.exists_isOpen_isSubconjugate_of_isClosed`.
3. **Tube isotropy subconjugacy and sharpness witnesses**:
   Combining Montgomery–Zippin subgroup neighborhoods with upper semicontinuity of stabilizers for
   proper actions on Hausdorff spaces yields
   `MulAction.exists_isOpen_invariant_isotropy_subconjugate`,
   `MulAction.exists_isOpen_invariant_isotropy_isSubconjugate`, and
   `MulAction.exists_isOpen_invariant_isotropy_subconjugate_of_lieGroup`, instantiated on `Circle`
   (`MulAction.exists_isOpen_invariant_isotropy_subconjugate_circle`) and complemented by sharp
   counterexamples showing necessity of the Lie hypothesis
   (`TopologicalGroup.not_exists_isOpen_subconjugate_bot_cantorGroup`) and necessity of compactness
   (`TopologicalGroup.not_exists_isOpen_isotropy_subconjugate_cylinderShear`).

## Main declarations

- `Subgroup.le_toConjAct_smul_iff`, `Subgroup.isSubconjugate_iff_exists_le_toConjAct_smul`:
  bridge characterizations between `ConjAct.toConjAct g • H`, elementwise conjugation, and
  `Subgroup.IsSubconjugate`.
- `LieGroup.exists_isOpen_subconjugate_of_isClosed`,
  `LieGroup.exists_isOpen_isSubconjugate_of_isClosed`:
  Montgomery–Zippin subgroup neighborhood theorem for closed subgroups of compact smooth
  finite-dimensional real Lie groups.
- `TopologicalGroup.IsFiniteDimRealLieGroup.exists_isOpen_subconjugate_of_isClosed`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.exists_isOpen_isSubconjugate_of_isClosed`:
  intrinsic `TopologicalGroup.IsFiniteDimRealLieGroup` formulation of Montgomery–Zippin.
- `MulAction.exists_isOpen_invariant_isotropy_subconjugate`,
  `MulAction.exists_isOpen_invariant_isotropy_isSubconjugate`,
  `MulAction.exists_isOpen_invariant_isotropy_subconjugate_of_lieGroup`,
  `MulAction.exists_isOpen_invariant_isotropy_subconjugate_circle`:
  tube isotropy subconjugacy around orbits of continuous compact Lie group actions on Hausdorff
  spaces and concrete `Circle` instantiation.
- `TopologicalGroup.not_exists_isOpen_subconjugate_bot_cantorGroup`,
  `TopologicalGroup.cylinderShearMulAction`,
  `TopologicalGroup.continuousSMul_cylinderShearMulAction`,
  `TopologicalGroup.not_exists_isOpen_isotropy_subconjugate_cylinderShear`:
  sharpness counterexamples on `CantorGroup` (non-Lie) and the discrete shear action of
  `Multiplicative ℤ` on `ℝ × AddCircle (1 : ℝ)` (non-compact).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Pointwise Topology

/-- Subconjugacy characterization `K ≤ ConjAct.toConjAct g • H` in terms of elements:
every `k ∈ K` satisfies `g⁻¹ * k * g ∈ H`. -/
theorem Subgroup.le_toConjAct_smul_iff {G : Type*} [Group G]
    {K H : Subgroup G} {g : G} :
    K ≤ ConjAct.toConjAct g • H ↔ ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hm := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (h hk)
    rwa [← map_inv, ConjAct.toConjAct_inv_smul] at hm
  · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_inv_smul]
    exact h k hk

/-- Equivalence between `Subgroup.IsSubconjugate K H` (`∃ g, MulAut.conj g • K ≤ H`) and
`∃ g, K ≤ ConjAct.toConjAct g • H`. -/
@[grind =]
theorem Subgroup.isSubconjugate_iff_exists_le_toConjAct_smul {G : Type*} [Group G]
    {K H : Subgroup G} :
    K.IsSubconjugate H ↔ ∃ g : G, K ≤ ConjAct.toConjAct g • H := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, Subgroup.le_toConjAct_smul_iff.mpr fun k hk ↦ ?_⟩
    rw [inv_inv]
    apply hg
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change (MulAut.conj g)⁻¹ (g * k * g⁻¹) ∈ K
    rw [MulAut.conj_inv_apply]
    simpa [mul_assoc] using hk
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, fun x hx ↦ ?_⟩
    have hx' : (MulAut.conj g⁻¹)⁻¹ x ∈ K :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx
    rw [MulAut.conj_inv_apply, inv_inv] at hx'
    have hconj := Subgroup.le_toConjAct_smul_iff.mp hg _ hx'
    simpa [mul_assoc] using hconj

/-! ### Section 1: Strictly convex perturbation on inner product spaces -/

section StrictlyConvexPerturbation

private lemma hasDerivAt_quadHalf {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : ℝ → V} {g' : V} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖g s‖ ^ 2) ⟪g t, g'⟫_ℝ t := by
  have h1 : HasDerivAt (fun s ↦ ⟪g s, g s⟫_ℝ) (⟪g t, g'⟫_ℝ + ⟪g', g t⟫_ℝ) t :=
    HasDerivAt.inner ℝ hg hg
  have h2 := h1.const_mul (1 / 2 : ℝ)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [real_inner_self_eq_norm_sq]
  · rw [real_inner_comm g' (g t)]
    ring

private lemma strictConvexOn_half_norm_sq_add_perturbation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U₁ : Set V} {U₂ : Set V} (hU₂ : IsOpen U₂)
    {ψ : V × V → ℝ} (hψ : ContDiffOn ℝ 2 ψ (U₁ ×ˢ U₂))
    {r : ℝ} (hball : closedBall (0 : V) r ⊆ U₂)
    {z : V} (hz : z ∈ U₁)
    (hH_bound : ∀ w ∈ closedBall (0 : V) r,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ ψ (z, x)) y) w‖ ≤ (1 / 2 : ℝ)) :
    StrictConvexOn ℝ (closedBall (0 : V) r)
      (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + ψ (z, w)) := by
  let f : V → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + ψ (z, w)
  have hψz : ContDiffOn ℝ 2 (fun w ↦ ψ (z, w)) U₂ :=
    hψ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw ↦ ⟨hz, hw⟩
  have hψz' : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ (fun x ↦ ψ (z, x)) w) U₂ := by
    have hcur : ContDiffOn ℝ (1 + 1) (Function.uncurry fun x y ↦ ψ (x, y)) (U₁ ×ˢ U₂) :=
      hψ.of_le (by decide : (1 + 1 : ℕ∞ω) ≤ 2)
    have h := ContDiffOn.fderiv_right (f := fun x y ↦ ψ (x, y)) hU₂ hcur
    exact h.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw ↦ ⟨hz, hw⟩
  refine ⟨convex_closedBall 0 r, fun w₁ hw₁ w₂ hw₂ hw_ne a b ha hb hab ↦ ?_⟩
  let v : V := w₂ - w₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let γ : ℝ → V := fun t ↦ w₁ + t • v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : V) r := by
    intro t ht
    have hconv := (convex_closedBall (0 : V) r) hw₁ hw₂ (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    have hlin : (1 - t) • w₁ + t • w₂ = γ t := by
      dsimp only [γ, v]
      module
    rwa [← hlin]
  have hγ_U₂ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U₂ := fun t ht ↦ hball (hγ_mem t ht)
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  let g₁ : ℝ → ℝ := fun t ↦ ⟪γ t, v⟫_ℝ + fderiv ℝ (fun x ↦ ψ (z, x)) (γ t) v
  let g₂ : ℝ → ℝ := fun t ↦
    ‖v‖ ^ 2 + fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ ψ (z, x)) y) (γ t) v v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have hd := ((hasDerivAt_id t).smul_const v).const_add w₁
    simpa only [id_eq, one_smul] using hd
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g₁ t) t := by
    intro t ht
    have hq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖γ s‖ ^ 2) ⟪γ t, v⟫_ℝ t :=
      hasDerivAt_quadHalf (hγ_deriv t)
    have hψ_diff : DifferentiableAt ℝ (fun x ↦ ψ (z, x)) (γ t) :=
      (hψz.contDiffAt (hU₂.mem_nhds (hγ_U₂ t ht))).differentiableAt (by decide)
    have hp : HasDerivAt (fun s ↦ ψ (z, γ s)) (fderiv ℝ (fun x ↦ ψ (z, x)) (γ t) v) t :=
      hψ_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact hq.add hp
  have hg₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have hq' : HasDerivAt (fun s ↦ ⟪γ s, v⟫_ℝ) (‖v‖ ^ 2) t := by
      simpa [real_inner_self_eq_norm_sq] using
        HasDerivAt.inner ℝ (hγ_deriv t) (hasDerivAt_const t v)
    have hψ'_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun x ↦ ψ (z, x)) y) (γ t) :=
      (hψz'.contDiffAt (hU₂.mem_nhds (hγ_U₂ t ht))).differentiableAt one_ne_zero
    have hcomp := hψ'_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have heval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
    exact hq'.add heval
  have hg_cont : ContinuousOn g (Icc 0 1) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hderiv_eq : ∀ t ∈ Ioo (0 : ℝ) 1, deriv g t = g₁ t := fun t ht ↦
    (hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv
  have hderiv2_pos : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 < (deriv^[2] g) t := by
    rw [interior_Icc]
    intro t ht
    have hev : deriv g =ᶠ[𝓝 t] g₁ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hderiv_eq s hs
    have hd2 : (deriv^[2] g) t = g₂ t := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [hev.deriv_eq]
      exact (hg₁_deriv t ⟨ht.1.le, ht.2.le⟩).deriv
    rw [hd2]
    have hγ_ball : γ t ∈ closedBall (0 : V) r := hγ_mem t ⟨ht.1.le, ht.2.le⟩
    let H := fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ ψ (z, x)) y) (γ t)
    have hbound : |H v v| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      calc
        |H v v| = ‖H v v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H v‖ * ‖v‖ := (H v).le_opNorm v
        _ ≤ (‖H‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg v)
        _ ≤ ((1 / 2 : ℝ) * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hH_bound (γ t) hγ_ball) (norm_nonneg v)) (norm_nonneg v)
        _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
    have hlow : -(1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ H v v := by linarith [(abs_le.mp hbound).1]
    change 0 < ‖v‖ ^ 2 + H v v
    linarith
  have hsc := strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hg_cont hderiv2_pos
  have hineq := hsc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hpt : a • w₁ + b • w₂ = γ b := by
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha_eq]
    dsimp only [γ, v]
    module
  have hg0 : g 0 = f w₁ := by simp [g, γ]
  have hg1 : g 1 = f w₂ := by simp [g, γ, v]
  have hgb : g (a • (0 : ℝ) + b • (1 : ℝ)) = f (a • w₁ + b • w₂) := by
    have hscalar : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    rw [hscalar, hpt]
  rw [hg0, hg1, hgb] at hineq
  exact hineq

/-- Local uniform strict convexity and contraction bounds for a $C^2$ family of perturbations
$\beta : V \times V \to V$ fixing the second coordinate at $z = 0$ ($\beta(0, w) = w$). -/
private lemma exists_radius_strictConvexOn_and_sub_bound_of_contDiffAt
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {β : V × V → V} {δ : ℝ} (hδ : 0 < δ)
    (hβ_smooth : ContDiffAt ℝ 2 β (0, 0))
    (hβ_zero : ∀ᶠ w in 𝓝 (0 : V), β (0, w) = w) :
    ∃ (r η : ℝ), 0 < r ∧ r < δ ∧ 0 < η ∧ η < r / 8 ∧
      (∀ z ∈ closedBall (0 : V) η,
        StrictConvexOn ℝ (closedBall (0 : V) r) (fun w ↦ (1 / 2 : ℝ) * ‖β (z, w)‖ ^ 2)) ∧
      (∀ z ∈ closedBall (0 : V) η, ∀ w ∈ closedBall (0 : V) r, ‖β (z, w) - w‖ ≤ r / 8) := by
  let ψ : V × V → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖β p‖ ^ 2 - (1 / 2 : ℝ) * ‖p.2‖ ^ 2
  have hnorm_sq_cdiff : ContDiff ℝ 2 (fun v : V ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    have hfun : (fun v : V ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) = fun v : V ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ := by
      ext v
      rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    exact contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id)
  have hψ_at : ContDiffAt ℝ 2 ψ (0, 0) :=
    (hnorm_sq_cdiff.contDiffAt.comp (0, 0) hβ_smooth).sub
      (hnorm_sq_cdiff.contDiffAt.comp (0, 0) contDiffAt_snd)
  obtain ⟨U, hU_mem, hψ_on⟩ := hψ_at.contDiffOn (le_refl 2) (by decide)
  obtain ⟨W_β, hW_β_mem, hβ_on⟩ := hβ_smooth.contDiffOn (by decide : (0 : ℕ∞ω) ≤ 2) (by decide)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_U⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_mem hW_β_mem)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_zero⟩ := Metric.eventually_nhds_iff_ball.mp hβ_zero
  let ρ : ℝ := min ρ₀ ρ₁
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos hρ₁_pos
  have hprod_sub : ball (0 : V) ρ ×ˢ ball (0 : V) ρ ⊆ U ∩ W_β := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    apply hρ₀_U
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _))
      (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _))
  have hψ_prod : ContDiffOn ℝ 2 ψ (ball (0 : V) ρ ×ˢ ball (0 : V) ρ) :=
    hψ_on.mono (hprod_sub.trans inter_subset_left)
  have hβ_cont : ContinuousOn β (ball (0 : V) ρ ×ˢ ball (0 : V) ρ) :=
    (hβ_on.mono (hprod_sub.trans inter_subset_right)).continuousOn
  let Hmap : V × V → (V →L[ℝ] V →L[ℝ] ℝ) :=
    fun p ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ ψ (p.1, x)) y) p.2
  have hH_cont : ContinuousOn Hmap (ball (0 : V) ρ ×ˢ ball (0 : V) ρ) := by
    have hcur1 : ContDiffOn ℝ (1 + 1) (Function.uncurry fun x y ↦ ψ (x, y))
        (ball (0 : V) ρ ×ˢ ball (0 : V) ρ) :=
      hψ_prod.of_le (by decide : (1 + 1 : ℕ∞ω) ≤ 2)
    have hf1 : ContDiffOn ℝ (0 + 1)
        (Function.uncurry fun x y ↦ fderiv ℝ (fun t ↦ ψ (x, t)) y)
        (ball (0 : V) ρ ×ˢ ball (0 : V) ρ) :=
      ContDiffOn.fderiv_right (f := fun x y ↦ ψ (x, y)) isOpen_ball hcur1
    have hf2 : ContDiffOn ℝ 0 Hmap (ball (0 : V) ρ ×ˢ ball (0 : V) ρ) :=
      ContDiffOn.fderiv_right
        (f := fun x y ↦ fderiv ℝ (fun t ↦ ψ (x, t)) y) isOpen_ball hf1
    exact hf2.continuousOn
  have hψ_zero_ball : ∀ w ∈ ball (0 : V) ρ, ψ (0, w) = 0 := by
    intro w hw
    have hw1 : w ∈ ball (0 : V) ρ₁ := ball_subset_ball (min_le_right _ _) hw
    simp [ψ, hρ₁_zero w hw1]
  have hH_zero : Hmap (0, 0) = 0 := by
    have hf1_zero : ∀ y ∈ ball (0 : V) ρ, fderiv ℝ (fun x ↦ ψ (0, x)) y = 0 := by
      intro y hy
      have hev : (fun x ↦ ψ (0, x)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with x hx
        exact hψ_zero_ball x hx
      rw [hev.fderiv_eq]
      simp
    have hev2 : (fun y ↦ fderiv ℝ (fun x ↦ ψ (0, x)) y) =ᶠ[𝓝 (0 : V)] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_pos)] with y hy
      exact hf1_zero y hy
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ ψ (0, x)) y) 0 = 0
    rw [hev2.fderiv_eq]
    simp
  have hH_contAt : ContinuousAt Hmap (0, 0) :=
    hH_cont.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hρ_pos, mem_ball_self hρ_pos⟩)
  have hH_ev : ∀ᶠ p : V × V in 𝓝 (0, 0), ‖Hmap p‖ < (1 / 2 : ℝ) := by
    have hlt : ‖Hmap (0, 0)‖ < (1 / 2 : ℝ) := by simp [hH_zero]
    exact hH_contAt.norm.eventually (gt_mem_nhds hlt)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_H⟩ := Metric.eventually_nhds_iff_ball.mp hH_ev
  let r : ℝ := min (min (ρ / 2) (ρ₂ / 2)) (δ / 2)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hρ_pos) (half_pos hρ₂_pos)) (half_pos hδ)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hr_lt_ρ : r < ρ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hρ_pos)
  have hr_lt_ρ₂ : r < ρ₂ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hρ₂_pos)
  have hball_ρ : closedBall (0 : V) r ⊆ ball (0 : V) ρ := closedBall_subset_ball hr_lt_ρ
  -- Uniform continuity of `(z, w) ↦ ‖β(z, w) - w‖` on `closedBall 0 r ×ˢ closedBall 0 r`:
  let K : Set (V × V) := closedBall (0 : V) r ×ˢ closedBall (0 : V) r
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : V) r).prod (isCompact_closedBall (0 : V) r)
  have hK_sub : K ⊆ ball (0 : V) ρ ×ˢ ball (0 : V) ρ := prod_mono hball_ρ hball_ρ
  have herr_uc : UniformContinuousOn (fun p : V × V ↦ ‖β p - p.2‖) K :=
    hK_compact.uniformContinuousOn_of_continuous
      ((hβ_cont.mono hK_sub).sub continuousOn_snd).norm
  obtain ⟨η₀, hη₀_pos, hη₀_uc⟩ := Metric.uniformContinuousOn_iff.mp herr_uc (r / 8) (by linarith)
  let η : ℝ := min (r / 16) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (half_pos hη₀_pos)
  have hη_lt_r8 : η < r / 8 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_lt_r : η < r := by linarith
  refine ⟨r, η, hr_pos, hr_lt_δ, hη_pos, hη_lt_r8, ?_, ?_⟩
  · intro z hz
    have hz_ball_ρ : z ∈ ball (0 : V) ρ :=
      hball_ρ (closedBall_subset_closedBall hη_lt_r.le hz)
    have hsc := strictConvexOn_half_norm_sq_add_perturbation isOpen_ball hψ_prod hball_ρ
      hz_ball_ρ fun w hw ↦ ?_
    · have hfn : (fun w : V ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + ψ (z, w)) =
          fun w : V ↦ (1 / 2 : ℝ) * ‖β (z, w)‖ ^ 2 := by
        ext w
        dsimp only [ψ]
        ring
      rwa [hfn] at hsc
    · have hzw_ball : (z, w) ∈ ball ((0 : V), (0 : V)) ρ₂ := by
        rw [mem_ball, Prod.dist_eq]
        simp only [dist_zero_right]
        exact max_lt
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (hη_lt_r.trans hr_lt_ρ₂))
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) hr_lt_ρ₂)
      exact (hρ₂_H (z, w) hzw_ball).le
  · intro z hz w hw
    have hz_r : z ∈ closedBall (0 : V) r := closedBall_subset_closedBall hη_lt_r.le hz
    have hzw_K : (z, w) ∈ K := ⟨hz_r, hw⟩
    have h0w_K : ((0 : V), w) ∈ K := ⟨mem_closedBall_self hr_pos.le, hw⟩
    have hdist : dist (z, w) ((0 : V), w) < η₀ := by
      rw [Prod.dist_eq]
      simp only [dist_zero_right, dist_self]
      have hz_norm : ‖z‖ ≤ η := mem_closedBall_zero_iff.mp hz
      have hmax : max ‖z‖ 0 = ‖z‖ := max_eq_left (norm_nonneg z)
      rw [hmax]
      exact lt_of_le_of_lt hz_norm (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀_pos))
    have huc_step := hη₀_uc (z, w) hzw_K ((0 : V), w) h0w_K hdist
    have hw_ρ₁ : w ∈ ball (0 : V) ρ₁ :=
      ball_subset_ball (min_le_right _ _) (hball_ρ hw)
    have h0w_eq : ‖β (0, w) - w‖ = 0 := by simp [hρ₁_zero w hw_ρ₁]
    rw [Real.dist_eq, h0w_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at huc_step
    exact huc_step.le

end StrictlyConvexPerturbation

/-! ### Section 2: Haar-averaged strictly convex center-of-mass fixed point -/

section HaarCenterOfMass

/-- **Haar-averaged center-of-mass fixed-point lemma.** If a compact Hausdorff topological group
$\Gamma$ acts locally on a closed ball $\bar B(0, r)$ of a finite-dimensional real inner product
space $V$ such that each squared-norm energy $y \mapsto \frac{1}{2} \|\alpha(\gamma, y)\|^2$ is
strictly convex on $\bar B(0, r)$, near the origin at $y = 0$, and uniformly close to $\|y\|$ on
$\bar B(0, r)$, then the Haar-averaged energy attains a unique minimum on $\bar B(0, r)$ which is
fixed by every element of $\Gamma$. -/
private lemma exists_fixedPoint_of_localAction_strictConvexOn
    {Γ V : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {r η : ℝ} (hr : 0 < r) (hη : η < r / 8)
    {α : Γ → V → V}
    (hα_cont : ContinuousOn (fun p : Γ × V ↦ α p.1 p.2) (univ ×ˢ closedBall (0 : V) r))
    (hα_sc : ∀ γ : Γ, StrictConvexOn ℝ (closedBall (0 : V) r)
      (fun y ↦ (1 / 2 : ℝ) * ‖α γ y‖ ^ 2))
    (hα_zero : ∀ γ : Γ, ‖α γ 0‖ ≤ η)
    (hα_norm_sub : ∀ γ : Γ, ∀ y ∈ closedBall (0 : V) r, |‖α γ y‖ - ‖y‖| ≤ r / 8)
    (hα_mul : ∀ (γ₁ γ₂ : Γ) {y : V}, y ∈ closedBall (0 : V) r →
      α γ₂ y ∈ closedBall (0 : V) r → α (γ₁ * γ₂) y = α γ₁ (α γ₂ y)) :
    ∃ y_star ∈ closedBall (0 : V) r, ∀ γ : Γ, α γ y_star = y_star := by
  classical
  borelize Γ
  let B := closedBall (0 : V) r
  have hB_compact : IsCompact B := isCompact_closedBall (0 : V) r
  have hB_nonempty : B.Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  let φ : Γ → V → ℝ := fun γ y ↦ (1 / 2 : ℝ) * ‖α γ y‖ ^ 2
  have hφ_contOn : ContinuousOn (fun p : V × Γ ↦ φ p.2 p.1) (B ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : Γ × V ↦ (1 / 2 : ℝ) * ‖α q.1 q.2‖ ^ 2) (univ ×ˢ B) :=
      continuousOn_const.mul ((hα_cont.norm).pow 2)
    exact h1.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hφ_γ_cont : ∀ y ∈ B, Continuous (fun γ : Γ ↦ φ γ y) := fun y hy ↦
    hφ_contOn.comp_continuous (continuous_const.prodMk continuous_id) fun γ ↦ ⟨hy, mem_univ γ⟩
  let Φ : V → C(Γ, ℝ) := fun y ↦
    if hy : y ∈ B then ⟨fun γ ↦ φ γ y, hφ_γ_cont y hy⟩ else 0
  have hΦ_apply : ∀ {y : V} (_ : y ∈ B) (γ : Γ), Φ y γ = φ γ y := fun hy _ ↦ by
    simp [Φ, hy]
  have hΦ_contOn : ContinuousOn Φ B := by
    refine ContinuousMap.continuousOn_of_continuousOn_uncurry Φ ?_
    refine hφ_contOn.congr fun p hp ↦ ?_
    exact hΦ_apply hp.1 p.2
  let E : V → ℝ := fun y ↦ ∫ γ : Γ, φ γ y ∂TauCeti.haarProb Γ
  have hE_eq_avg : ∀ {y : V}, y ∈ B → E y = TauCeti.haarAverage Γ (𝕜 := ℝ) (Φ y) := by
    intro y hy
    rw [TauCeti.haarAverage_apply]
    exact integral_congr_ae (Eventually.of_forall fun γ ↦ (hΦ_apply hy γ).symm)
  have hE_contOn : ContinuousOn E B := by
    refine ((TauCeti.haarAverage Γ (𝕜 := ℝ) (V := ℝ)).continuous.comp_continuousOn
      hΦ_contOn).congr fun y hy ↦ ?_
    exact hE_eq_avg hy
  have hφ_int : ∀ {y : V}, y ∈ B → Integrable (fun γ : Γ ↦ φ γ y) (TauCeti.haarProb Γ) := by
    intro y hy
    have hi := TauCeti.integrable_continuousMap Γ (Φ y)
    exact hi.congr (Eventually.of_forall fun γ ↦ hΦ_apply hy γ)
  -- Strict convexity of `E` on `B`:
  have hE_sc : StrictConvexOn ℝ B E := by
    refine ⟨convex_closedBall 0 r, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
    have hy_comb : a • y₁ + b • y₂ ∈ B := (convex_closedBall 0 r) hy₁ hy₂ ha.le hb.le hab
    let Δ : Γ → ℝ := fun γ ↦ (a * φ γ y₁ + b * φ γ y₂) - φ γ (a • y₁ + b • y₂)
    have hΔ_pos : ∀ γ : Γ, 0 < Δ γ := fun γ ↦ by
      have hsc_γ := (hα_sc γ).2 hy₁ hy₂ hne ha hb hab
      simp only [smul_eq_mul] at hsc_γ
      exact sub_pos.mpr hsc_γ
    have h12_int : Integrable (fun γ : Γ ↦ a * φ γ y₁ + b * φ γ y₂) (TauCeti.haarProb Γ) :=
      ((hφ_int hy₁).const_mul a).add ((hφ_int hy₂).const_mul b)
    have hΔ_int : Integrable Δ (TauCeti.haarProb Γ) := h12_int.sub (hφ_int hy_comb)
    have hsupp : Function.support Δ = univ :=
      eq_univ_of_forall fun γ ↦ (hΔ_pos γ).ne'
    have hint_pos : 0 < ∫ γ : Γ, Δ γ ∂TauCeti.haarProb Γ := by
      rw [integral_pos_iff_support_of_nonneg (fun γ ↦ (hΔ_pos γ).le) hΔ_int, hsupp, measure_univ]
      exact zero_lt_one
    have hint_split : ∫ γ : Γ, Δ γ ∂TauCeti.haarProb Γ =
        a * E y₁ + b * E y₂ - E (a • y₁ + b • y₂) := by
      calc
        ∫ γ : Γ, Δ γ ∂TauCeti.haarProb Γ
            = (∫ γ : Γ, a * φ γ y₁ + b * φ γ y₂ ∂TauCeti.haarProb Γ) -
                E (a • y₁ + b • y₂) :=
              integral_sub h12_int (hφ_int hy_comb)
        _ = (∫ γ : Γ, a * φ γ y₁ ∂TauCeti.haarProb Γ) +
              (∫ γ : Γ, b * φ γ y₂ ∂TauCeti.haarProb Γ) - E (a • y₁ + b • y₂) := by
              rw [integral_add ((hφ_int hy₁).const_mul a) ((hφ_int hy₂).const_mul b)]
        _ = a * E y₁ + b * E y₂ - E (a • y₁ + b • y₂) := by
              rw [integral_const_mul a (fun γ : Γ ↦ φ γ y₁),
                integral_const_mul b (fun γ : Γ ↦ φ γ y₂)]
    simp only [smul_eq_mul]
    linarith
  -- Existence of a minimizer `y_star ∈ B`:
  obtain ⟨y_star, hy_star_mem, hy_star_min⟩ := hB_compact.exists_isMinOn hB_nonempty hE_contOn
  -- Uniqueness of the minimizer on `B`:
  have hy_star_unique : ∀ y ∈ B, E y ≤ E y_star → y = y_star := by
    intro y hy hle
    by_contra hne
    have hmid_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y_star ∈ B :=
      (convex_closedBall 0 r) hy hy_star_mem (by norm_num) (by norm_num) (by norm_num)
    have hsc_mid := hE_sc.2 hy hy_star_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc_mid
    have hmin_mid : E y_star ≤ E ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y_star) :=
      hy_star_min hmid_mem
    linarith [hsc_mid, hmin_mid, hle]
  -- Interior estimate `‖y_star‖ < r / 2`:
  have hE0_le : E 0 ≤ (1 / 2 : ℝ) * (r / 8) ^ 2 := by
    have h0_mem : (0 : V) ∈ B := mem_closedBall_self hr.le
    have hpt : ∀ γ : Γ, φ γ 0 ≤ (1 / 2 : ℝ) * (r / 8) ^ 2 := by
      intro γ
      have h1 : ‖α γ 0‖ ≤ r / 8 := (hα_zero γ).trans hη.le
      have h2 : ‖α γ 0‖ ^ 2 ≤ (r / 8) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [φ]
      linarith
    have hint := integral_mono (hφ_int h0_mem) (integrable_const ((1 / 2 : ℝ) * (r / 8) ^ 2)) hpt
    simpa [E] using hint
  have hy_star_norm : ‖y_star‖ < r / 2 := by
    by_contra hge
    push Not at hge
    have hpt_low : ∀ γ : Γ, (1 / 2 : ℝ) * (3 * r / 8) ^ 2 ≤ φ γ y_star := by
      intro γ
      have hsub := (abs_le.mp (hα_norm_sub γ y_star hy_star_mem)).1
      have h1 : 3 * r / 8 ≤ ‖α γ y_star‖ := by linarith
      have h2 : (3 * r / 8) ^ 2 ≤ ‖α γ y_star‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      dsimp only [φ]
      linarith
    have hint := integral_mono (integrable_const ((1 / 2 : ℝ) * (3 * r / 8) ^ 2))
      (hφ_int hy_star_mem) hpt_low
    have hE_low : (1 / 2 : ℝ) * (3 * r / 8) ^ 2 ≤ E y_star := by simpa [E] using hint
    have hE_min0 : E y_star ≤ E 0 := hy_star_min (mem_closedBall_self hr.le)
    have hr_sq : 0 < r ^ 2 := sq_pos_of_pos hr
    nlinarith
  -- Every `γ₀ : Γ` maps `y_star` into `B` and preserves `E`, hence fixes `y_star`:
  refine ⟨y_star, hy_star_mem, fun γ₀ ↦ ?_⟩
  have hα_mem : α γ₀ y_star ∈ B := by
    rw [mem_closedBall_zero_iff]
    have hsub := (abs_le.mp (hα_norm_sub γ₀ y_star hy_star_mem)).2
    linarith
  have hE_inv : E (α γ₀ y_star) = E y_star := by
    dsimp only [E]
    have hcongr : (fun γ : Γ ↦ φ γ (α γ₀ y_star)) = fun γ : Γ ↦ φ (γ * γ₀) y_star := by
      ext γ
      dsimp only [φ]
      rw [hα_mul γ γ₀ hy_star_mem hα_mem]
    rw [hcongr]
    exact integral_mul_right_eq_self (μ := TauCeti.haarProb Γ) (fun γ : Γ ↦ φ γ y_star) γ₀
  exact hy_star_unique (α γ₀ y_star) hα_mem hE_inv.le

end HaarCenterOfMass

/-! ### Section 3: Euclidean standardization of positive-definite bilinear forms -/

section BilinStandardization

private lemma exists_continuousLinearEquiv_euclidean_of_posDef_bilinForm
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hsymm : B.IsSymm)
    (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) :
    ∃ ψ : W ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)),
      ∀ w₁ w₂ : W, ⟪ψ w₁, ψ w₂⟫_ℝ = B w₁ w₂ := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let e : W ≃L[ℝ] E := toEuclidean (E := W)
  let b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let b₁ : E →ₗ[ℝ] E →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap.comp b
  let bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap b₁
  let S : E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp bc
  have hS_inner : ∀ x y : E, ⟪S x, y⟫_ℝ = B (e.symm x) (e.symm y) := fun x y ↦ by
    change ⟪(InnerProductSpace.toDual ℝ E).symm (bc x), y⟫_ℝ = B (e.symm x) (e.symm y)
    rw [InnerProductSpace.toDual_symm_apply]
    simp [bc, b₁, b]
  have hS_symm : (S : E →ₗ[ℝ] E).IsSymmetric := fun x y ↦ by
    change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
    rw [real_inner_comm (S y) x, hS_inner, hS_inner]
    exact hsymm.eq _ _
  have hS_pos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪S v, v⟫_ℝ := fun v hv ↦ by
    rw [RCLike.re_to_real, hS_inner]
    exact hpos (e.symm v) (e.symm.map_ne_zero_iff.mpr hv)
  obtain ⟨A, hA⟩ := TauCeti.exists_continuousLinearEquiv_inner_map_map S hS_symm hS_pos
  refine ⟨e.trans A.symm, fun w₁ w₂ ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply]
  rw [← hA (A.symm (e w₁)) (A.symm (e w₂)), ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, hS_inner, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

end BilinStandardization

/-! ### Section 4: Montgomery–Zippin subgroup neighborhood theorem -/

section MontgomeryZippin

namespace LieGroup

/-- Right multiplication by `h₀ : G` as a smooth self-diffeomorphism of a Lie group `G`. -/
private noncomputable def mulRightDiffeomorph
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (h₀ : G) : G ≃ₘ^∞⟮I, I⟯ G where
  toFun g := g * h₀
  invFun g := g * h₀⁻¹
  left_inv g := mul_inv_cancel_right g h₀
  right_inv g := inv_mul_cancel_right g h₀
  contMDiff_toFun := contMDiff_mul_right
  contMDiff_invFun := contMDiff_mul_right

@[simp]
private lemma mulRightDiffeomorph_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (h₀ g : G) : mulRightDiffeomorph (I := I) h₀ g = g * h₀ := rfl

/-- Orthogonal complement and Euclidean slice data for a closed subgroup `H` of a compact smooth
finite-dimensional Lie group `G`: produces a complementary submodule `𝔮` to `Lie(H)`, a continuous
linear equivalence `ψ : 𝔮 ≃L[ℝ] EuclideanSpace ℝ (Fin d)`, and an isometric action `ρH` of `H` on
that Euclidean space intertwining `Ad`. -/
private lemma exists_euclidean_complement_action_of_isClosed
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] (H : Subgroup G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    ∃ (d : ℕ) (𝔮 : Submodule ℝ (LeftInvariantDerivation I G))
      (ψ : 𝔮 ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (ρH : H → (EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))),
      IsCompl 𝔮 (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) H).toSubmodule ∧
        ∀ (h : H) (v : EuclideanSpace ℝ (Fin d)),
          ((ψ.symm (ρH h v) : 𝔮) : LeftInvariantDerivation I G) =
            TauCeti.Lie.Ad (I := I) (h : G) (ψ.symm v : LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  dsimp only
  obtain ⟨B, hB_symm, hB_pos, hB_Ad⟩ :=
    TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hB_inv : ∀ (g : G) (X Y : LeftInvariantDerivation I G),
      B (TauCeti.Lie.Ad (I := I) g X) (TauCeti.Lie.Ad (I := I) g Y) = B X Y := fun g X Y ↦ by
    rw [← TauCeti.Lie.continuousAdjointRepresentation_apply,
      ← TauCeti.Lie.continuousAdjointRepresentation_apply]
    exact hB_Ad.apply g X Y
  let 𝔥 : Submodule ℝ (LeftInvariantDerivation I G) :=
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) H).toSubmodule
  let 𝔮 : Submodule ℝ (LeftInvariantDerivation I G) := B.orthogonal 𝔥
  have h𝔥_nondeg : (B.restrict 𝔥).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr ?_
    rw [eq_bot_iff]
    intro x hx
    by_contra hne
    have hpos_x : 0 < B (x : LeftInvariantDerivation I G) x :=
      hB_pos x (Subtype.coe_ne_coe.mpr hne)
    have hzero_x : B (x : LeftInvariantDerivation I G) x = 0 := by
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) x
      simpa using this
    exact hpos_x.ne' hzero_x
  have hcompl : IsCompl 𝔮 𝔥 :=
    (B.isCompl_orthogonal_of_restrict_nondegenerate hB_symm.isRefl h𝔥_nondeg).symm
  have hAd_𝔥 : ∀ {h : G}, h ∈ H → ∀ {X : LeftInvariantDerivation I G},
      X ∈ 𝔥 → TauCeti.Lie.Ad (I := I) h X ∈ 𝔥 := fun {_} hh {_} hX ↦
    TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer hh) hX
  have hAd_𝔮 : ∀ {h : G}, h ∈ H → ∀ {Y : LeftInvariantDerivation I G},
      Y ∈ 𝔮 → TauCeti.Lie.Ad (I := I) h Y ∈ 𝔮 := by
    intro h hh Y hY X hX
    have hX' : TauCeti.Lie.Ad (I := I) h⁻¹ X ∈ 𝔥 := hAd_𝔥 (H.inv_mem hh) hX
    have horth : B (TauCeti.Lie.Ad (I := I) h⁻¹ X) Y = 0 := hY _ hX'
    have hinv := hB_inv h (TauCeti.Lie.Ad (I := I) h⁻¹ X) Y
    have hcancel : TauCeti.Lie.Ad (I := I) h (TauCeti.Lie.Ad (I := I) h⁻¹ X) = X := by
      rw [TauCeti.Lie.Ad_inv, LieEquiv.apply_symm_apply]
    rw [hcancel, horth] at hinv
    exact hinv
  let B𝔮 : LinearMap.BilinForm ℝ 𝔮 := B.restrict 𝔮
  have hB𝔮_symm : B𝔮.IsSymm := ⟨fun y₁ y₂ ↦ hB_symm.eq y₁ y₂⟩
  have hB𝔮_pos : ∀ y : 𝔮, y ≠ 0 → 0 < B𝔮 y y := fun y hy ↦
    hB_pos y (Subtype.coe_ne_coe.mpr hy)
  obtain ⟨ψ, hψ_inner⟩ :=
    exists_continuousLinearEquiv_euclidean_of_posDef_bilinForm B𝔮 hB𝔮_symm hB𝔮_pos
  let d : ℕ := Module.finrank ℝ 𝔮
  let Ad_𝔮 : H → (𝔮 →ₗ[ℝ] 𝔮) := fun h ↦
    ((TauCeti.Lie.Ad (I := I) (h : G)).toLinearEquiv.toLinearMap.comp 𝔮.subtype).codRestrict 𝔮
      fun y ↦ hAd_𝔮 h.2 y.2
  let ρH : H → (EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) := fun h ↦
    { toLinearMap := ψ.toLinearMap.comp ((Ad_𝔮 h).comp ψ.symm.toLinearMap)
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change ⟪ψ (Ad_𝔮 h (ψ.symm v)), ψ (Ad_𝔮 h (ψ.symm v))⟫_ℝ = ⟪v, v⟫_ℝ
        have hv : v = ψ (ψ.symm v) := (ψ.apply_symm_apply v).symm
        conv_rhs => rw [hv]
        rw [hψ_inner, hψ_inner]
        exact hB_inv (h : G) (ψ.symm v) (ψ.symm v) }
  refine ⟨d, 𝔮, ψ, ρH, hcompl, fun h v ↦ ?_⟩
  change ((ψ.symm (ψ (Ad_𝔮 h (ψ.symm v))) : 𝔮) : LeftInvariantDerivation I G) = _
  rw [ψ.symm_apply_apply]
  rfl

/-- Exponential slice tubular neighborhood around a closed subgroup `H` of a finite-dimensional
smooth Lie group `G`: given a complementary subspace `𝔮` to `Lie(H)` and `ψ : 𝔮 ≃L[ℝ] V`, produces
`δ > 0` and a smooth slice projection `π : G → V` on the open tube `T_δ = Φ '' (ball 0 δ ×ˢ univ)`
such that every `T_ρ` (`0 < ρ ≤ δ`) is open, `π(Φ(v, h)) = v`, and right-multiplying by `H`
preserves `T_δ` and `π`. -/
private lemma exists_exponential_slice_tube_of_isClosed
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    ∀ (𝔮 : Submodule ℝ (LeftInvariantDerivation I G)) (ψ : 𝔮 ≃L[ℝ] V),
      IsCompl 𝔮 (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) H).toSubmodule →
      ∃ (δ : ℝ) (π : G → V), 0 < δ ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
          IsOpen ((fun p : V × H ↦
            _root_.lieExp (I := I) (ψ.symm p.1 : LeftInvariantDerivation I G) * (p.2 : G)) ''
              (ball (0 : V) ρ ×ˢ univ))) ∧
        (∀ {v : V} (h : H), v ∈ ball (0 : V) δ →
          π (_root_.lieExp (I := I) (ψ.symm v : LeftInvariantDerivation I G) * (h : G)) = v) ∧
        (∀ g ∈ (fun p : V × H ↦
            _root_.lieExp (I := I) (ψ.symm p.1 : LeftInvariantDerivation I G) * (p.2 : G)) ''
              (ball (0 : V) δ ×ˢ univ),
          ContMDiffAt I 𝓘(ℝ, V) ∞ π g) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  dsimp only
  intro 𝔮 ψ hcompl
  let 𝔥 : Submodule ℝ (LeftInvariantDerivation I G) :=
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) H).toSubmodule
  let ιV : V →L[ℝ] LeftInvariantDerivation I G := 𝔮.subtypeL.comp ψ.symm.toContinuousLinearMap
  have hιV_apply : ∀ v : V, ιV v = (ψ.symm v : LeftInvariantDerivation I G) := fun _ ↦ rfl
  let F₀ : 𝔮 × 𝔥 → G := Submodule.lieExpMulLieExp (I := I) (G := G) 𝔮 𝔥
  have hF₀_diffeo0 : IsLocalDiffeomorphAt 𝓘(ℝ, 𝔮 × 𝔥) I ∞ F₀ 0 :=
    Submodule.isLocalDiffeomorphAt_lieExpMulLieExp_zero_of_isCompl (I := I) (G := G) 𝔮 𝔥 hcompl
  let eV : (V × 𝔥) ≃L[ℝ] (𝔮 × 𝔥) := ψ.symm.prodCongr (ContinuousLinearEquiv.refl ℝ 𝔥)
  let eV_diffeo : (V × 𝔥) ≃ₘ^∞⟮𝓘(ℝ, V × 𝔥), 𝓘(ℝ, 𝔮 × 𝔥)⟯ (𝔮 × 𝔥) := eV.toDiffeomorph
  let F : V × 𝔥 → G := F₀ ∘ eV
  have hF_apply : ∀ (v : V) (X : 𝔥),
      F (v, X) = _root_.lieExp (I := I) (ιV v) *
        _root_.lieExp (I := I) (X : LeftInvariantDerivation I G) := fun v X ↦ by
    simp [F, F₀, eV, hιV_apply]
  have hF_zero : F 0 = 1 := by
    change F (0, 0) = 1
    rw [hF_apply, map_zero, Submodule.coe_zero, _root_.lieExp_zero, mul_one]
  have hF_diffeo0 : IsLocalDiffeomorphAt 𝓘(ℝ, V × 𝔥) I ∞ F 0 := by
    have h0 : eV 0 = 0 := map_zero eV
    have heV0 : IsLocalDiffeomorphAt 𝓘(ℝ, V × 𝔥) 𝓘(ℝ, 𝔮 × 𝔥) ∞ eV 0 :=
      eV_diffeo.isLocalDiffeomorph 0
    have hF₀_eV0 : IsLocalDiffeomorphAt 𝓘(ℝ, 𝔮 × 𝔥) I ∞ F₀ (eV 0) := by
      rwa [h0]
    exact heV0.comp I G hF₀_eV0
  obtain ⟨W_F, hW_F_open, h0_W_F, hF_injOn, hF_diffeoOn⟩ :=
    (Set.injOn_singleton F (0 : V × 𝔥)).exists_isOpen_superset_isLocalDiffeomorphOn
      isCompact_singleton (fun x hx ↦ by rwa [mem_singleton_iff.mp hx])
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (hW_F_open.mem_nhds (h0_W_F rfl))
  obtain ⟨ε_sep, hε_sep_pos, hsep⟩ :=
    TauCeti.Lie.exists_pos_forall_norm_lt_lieExp_mem_iff_eq_zero_of_disjoint (I := I) hH 𝔮
      hcompl.disjoint
  let Ψ₀ := hF_diffeo0.localInverse
  have h1_Ψ₀_src : (1 : G) ∈ Ψ₀.source := hF_zero ▸ hF_diffeo0.localInverse_mem_source
  have hΨ₀_one : Ψ₀ 1 = 0 := by
    simpa only [hF_zero] using hF_diffeo0.localInverse_left_inv hF_diffeo0.localInverse_mem_target
  let A_C : Set (V × 𝔥) :=
    {p : V × 𝔥 | ‖p.1‖ < δ₀ ∧ ‖p.2‖ < δ₀ ∧ ‖ιV p.1‖ < ε_sep}
  have hA_C_nhds : A_C ∈ 𝓝 (0 : V × 𝔥) := by
    have h1 : {p : V × 𝔥 | ‖p.1‖ < δ₀} ∈ 𝓝 (0 : V × 𝔥) :=
      continuous_fst.norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa using hδ₀_pos))
    have h2 : {p : V × 𝔥 | ‖p.2‖ < δ₀} ∈ 𝓝 (0 : V × 𝔥) :=
      continuous_snd.norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa using hδ₀_pos))
    have h3 : {p : V × 𝔥 | ‖ιV p.1‖ < ε_sep} ∈ 𝓝 (0 : V × 𝔥) :=
      (ιV.continuous.comp continuous_fst).norm.continuousAt.preimage_mem_nhds
        (gt_mem_nhds (by simpa using hε_sep_pos))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  let U_H : Set G := Ψ₀.source ∩ Ψ₀ ⁻¹' A_C
  have hU_H_nhds : U_H ∈ 𝓝 (1 : G) := by
    refine Filter.inter_mem (hF_diffeo0.localInverse_open_source.mem_nhds h1_Ψ₀_src) ?_
    have hcont : ContinuousAt Ψ₀ 1 := hF_zero ▸ hF_diffeo0.continuousAt_localInverse
    exact hcont.preimage_mem_nhds (hΨ₀_one ▸ hA_C_nhds)
  have hU_H_cartan : ∀ x ∈ U_H, x ∈ H → ∃ X : 𝔥, ‖X‖ < δ₀ ∧
      _root_.lieExp (I := I) (X : LeftInvariantDerivation I G) = x := by
    intro x ⟨hx_src, hx_A⟩ hxH
    let p : V × 𝔥 := Ψ₀ x
    have hp_prod : F p = x := hF_diffeo0.localInverse_right_inv hx_src
    rw [show p = (p.1, p.2) from rfl, hF_apply] at hp_prod
    have hexp_p2 : _root_.lieExp (I := I) (p.2 : LeftInvariantDerivation I G) ∈ H :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH p.2.2
    have hexp_p1 : _root_.lieExp (I := I) (ιV p.1) ∈ H := by
      have hmul := H.mul_mem hxH (H.inv_mem hexp_p2)
      rwa [← hp_prod, mul_inv_cancel_right] at hmul
    have hp1_mem_𝔮 : ιV p.1 ∈ 𝔮 := (ψ.symm p.1).2
    have hp1_zero : ιV p.1 = 0 := (hsep (ιV p.1) hp1_mem_𝔮 hx_A.2.2).mp hexp_p1
    refine ⟨p.2, hx_A.2.1, ?_⟩
    rw [hp1_zero, _root_.lieExp_zero, one_mul] at hp_prod
    exact hp_prod
  have hexp_ιV_smooth : ContMDiff 𝓘(ℝ, V) I ∞ (fun v : V ↦ _root_.lieExp (I := I) (ιV v)) :=
    (_root_.contMDiff_lieExp (I := I) (G := G)).comp ιV.contDiff.contMDiff
  let μ_exp : V × V → G := fun q ↦
    (_root_.lieExp (I := I) (ιV q.2))⁻¹ * _root_.lieExp (I := I) (ιV q.1)
  have hμ_exp_cont : Continuous μ_exp :=
    ((hexp_ιV_smooth.continuous.comp continuous_snd).inv).mul
      (hexp_ιV_smooth.continuous.comp continuous_fst)
  have hμ_exp_nhds : μ_exp ⁻¹' U_H ∈ 𝓝 ((0 : V), (0 : V)) := by
    refine hμ_exp_cont.continuousAt.preimage_mem_nhds ?_
    simpa [μ_exp] using hU_H_nhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁_U_H⟩ := Metric.mem_nhds_iff.mp hμ_exp_nhds
  let δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_right _ _
  let Φ : V × H → G := fun p ↦
    _root_.lieExp (I := I) (ψ.symm p.1 : LeftInvariantDerivation I G) * (p.2 : G)
  have hΦ_inj : InjOn Φ (ball (0 : V) δ ×ˢ univ) := by
    rintro ⟨v₁, h₁⟩ ⟨hv₁, -⟩ ⟨v₂, h₂⟩ ⟨hv₂, -⟩ h_eq
    dsimp only [Φ] at h_eq
    have hquot_eq : (_root_.lieExp (I := I) (ιV v₂))⁻¹ *
        _root_.lieExp (I := I) (ιV v₁) = (h₂ : G) * (h₁ : G)⁻¹ := by
      simp only [hιV_apply]
      calc
        (_root_.lieExp (I := I) (ψ.symm v₂ : LeftInvariantDerivation I G))⁻¹ *
            _root_.lieExp (I := I) (ψ.symm v₁ : LeftInvariantDerivation I G)
            = (_root_.lieExp (I := I) (ψ.symm v₂ : LeftInvariantDerivation I G))⁻¹ *
                (_root_.lieExp (I := I) (ψ.symm v₁ : LeftInvariantDerivation I G) * (h₁ : G)) *
                  (h₁ : G)⁻¹ := by group
        _ = (_root_.lieExp (I := I) (ψ.symm v₂ : LeftInvariantDerivation I G))⁻¹ *
                (_root_.lieExp (I := I) (ψ.symm v₂ : LeftInvariantDerivation I G) * (h₂ : G)) *
                  (h₁ : G)⁻¹ := by rw [h_eq]
        _ = (h₂ : G) * (h₁ : G)⁻¹ := by group
    have hpair_ball : (v₁, v₂) ∈ ball ((0 : V), (0 : V)) δ₁ := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (mem_ball.mp hv₁) hδ_le_δ₁)
        (lt_of_lt_of_le (mem_ball.mp hv₂) hδ_le_δ₁)
    have hquot_U_H : μ_exp (v₁, v₂) ∈ U_H := hδ₁_U_H hpair_ball
    have hquot_H : μ_exp (v₁, v₂) ∈ H := by
      dsimp only [μ_exp]
      rw [hquot_eq]
      exact H.mul_mem h₂.2 (H.inv_mem h₁.2)
    obtain ⟨X, hX_norm, hX_exp⟩ := hU_H_cartan _ hquot_U_H hquot_H
    have hF_eq : F (v₁, 0) = F (v₂, X) := by
      rw [hF_apply, hF_apply, Submodule.coe_zero, _root_.lieExp_zero, mul_one, hX_exp]
      dsimp only [μ_exp]
      group
    have hv₁_W : (v₁, (0 : 𝔥)) ∈ W_F := by
      apply hδ₀_sub
      change (v₁, (0 : 𝔥)) ∈ ball ((0 : V), (0 : 𝔥)) δ₀
      rw [mem_ball, Prod.dist_eq]
      simp only [dist_zero_right, dist_self]
      exact max_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hv₁) hδ_le_δ₀) hδ₀_pos
    have hv₂_W : (v₂, X) ∈ W_F := by
      apply hδ₀_sub
      change (v₂, X) ∈ ball ((0 : V), (0 : 𝔥)) δ₀
      rw [mem_ball, Prod.dist_eq]
      simp only [dist_zero_right]
      exact max_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hv₂) hδ_le_δ₀) hX_norm
    have hp_eq := hF_injOn hv₁_W hv₂_W hF_eq
    have hv_eq : v₁ = v₂ := (Prod.ext_iff.mp hp_eq).1
    subst hv_eq
    have hh_eq : (h₁ : G) = (h₂ : G) := mul_left_cancel h_eq
    exact Prod.ext rfl (Subtype.ext hh_eq)
  have hT_open : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → IsOpen (Φ '' (ball (0 : V) ρ ×ˢ univ)) := by
    intro ρ _ hρ_le
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨⟨v₀, h₀⟩, ⟨hv₀, -⟩, rfl⟩
    let S_v₀ : Set (V × 𝔥) := ball (0 : V) ρ ×ˢ ball (0 : 𝔥) δ₀
    have hS_v₀_open : IsOpen S_v₀ := isOpen_ball.prod isOpen_ball
    have hS_v₀_sub : S_v₀ ⊆ W_F := by
      rintro ⟨v, X⟩ ⟨hv, hX⟩
      apply hδ₀_sub
      change (v, X) ∈ ball ((0 : V), (0 : 𝔥)) δ₀
      rw [mem_ball, Prod.dist_eq]
      exact max_lt ((lt_of_lt_of_le (mem_ball.mp hv) hρ_le).trans_le hδ_le_δ₀) (mem_ball.mp hX)
    have hF_local : IsLocalHomeomorphOn F W_F := hF_diffeoOn.isLocalHomeomorphOn
    have himg_F_open : IsOpen (F '' S_v₀) :=
      (hF_local.mono hS_v₀_sub).isOpen_image hS_v₀_open
    have hv₀_mem : (v₀, (0 : 𝔥)) ∈ S_v₀ := ⟨hv₀, mem_ball_self hδ₀_pos⟩
    let R_h₀ := Homeomorph.mulRight (h₀ : G)
    have himg_R_open : IsOpen (R_h₀ '' (F '' S_v₀)) := R_h₀.isOpenMap _ himg_F_open
    have hz_mem : Φ (v₀, h₀) ∈ R_h₀ '' (F '' S_v₀) := by
      refine ⟨F (v₀, 0), mem_image_of_mem F hv₀_mem, ?_⟩
      simp [R_h₀, Φ, hF_apply, hιV_apply]
    refine Filter.mem_of_superset (himg_R_open.mem_nhds hz_mem) ?_
    rintro _ ⟨_, ⟨⟨v, X⟩, ⟨hv, -⟩, rfl⟩, rfl⟩
    have hexpX_H : _root_.lieExp (I := I) (X : LeftInvariantDerivation I G) ∈ H :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH X.2
    let h' : H := ⟨_root_.lieExp (I := I) (X : LeftInvariantDerivation I G) * (h₀ : G),
      H.mul_mem hexpX_H h₀.2⟩
    refine ⟨(v, h'), ⟨hv, mem_univ _⟩, ?_⟩
    simp [R_h₀, Φ, h', hF_apply, hιV_apply, mul_assoc]
  let π : G → V := fun g ↦ (invFunOn Φ (ball (0 : V) δ ×ˢ univ) g).1
  have hπ_eq_of_mem : ∀ {v : V} (h : H), v ∈ ball (0 : V) δ → π (Φ (v, h)) = v := by
    intro v h hv
    have hp : (v, h) ∈ ball (0 : V) δ ×ˢ (univ : Set H) := ⟨hv, mem_univ h⟩
    exact congrArg Prod.fst (hΦ_inj.leftInvOn_invFunOn hp)
  refine ⟨δ, π, hδ_pos, hT_open, hπ_eq_of_mem, ?_⟩
  rintro g₀ ⟨⟨v₀, h₀⟩, ⟨hv₀, -⟩, rfl⟩
  have hv₀_ball : v₀ ∈ ball (0 : V) δ := hv₀
  have hv₀_W : (v₀, (0 : 𝔥)) ∈ W_F := by
    apply hδ₀_sub
    change (v₀, (0 : 𝔥)) ∈ ball ((0 : V), (0 : 𝔥)) δ₀
    rw [mem_ball, Prod.dist_eq]
    simp only [dist_zero_right, dist_self]
    exact max_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hv₀_ball) hδ_le_δ₀) hδ₀_pos
  let R_diffeo := mulRightDiffeomorph (I := I) (h₀ : G)
  have hF_v₀ : IsLocalDiffeomorphAt 𝓘(ℝ, V × 𝔥) I ∞ F (v₀, 0) := hF_diffeoOn ⟨(v₀, 0), hv₀_W⟩
  have hRF_v₀ : IsLocalDiffeomorphAt 𝓘(ℝ, V × 𝔥) I ∞ (R_diffeo ∘ F) (v₀, 0) :=
    hF_v₀.comp I G (R_diffeo.isLocalDiffeomorph (F (v₀, 0)))
  have hRF_val : (R_diffeo ∘ F) (v₀, 0) = Φ (v₀, h₀) := by
    simp [R_diffeo, Φ, hF_apply, hιV_apply]
  let Θ := hRF_v₀.localInverse
  have hg₀_src : Φ (v₀, h₀) ∈ Θ.source := hRF_val ▸ hRF_v₀.localInverse_mem_source
  have hΘ_g₀ : Θ (Φ (v₀, h₀)) = (v₀, 0) := by
    simpa only [hRF_val] using hRF_v₀.localInverse_left_inv hRF_v₀.localInverse_mem_target
  have hΘ_smooth : ContMDiffAt I 𝓘(ℝ, V × 𝔥) ∞ Θ (Φ (v₀, h₀)) :=
    hRF_val ▸ hRF_v₀.contMDiffAt_localInverse
  have hfst_Θ_smooth : ContMDiffAt I 𝓘(ℝ, V) ∞ (Prod.fst ∘ Θ) (Φ (v₀, h₀)) :=
    (contDiff_fst.contMDiff.contMDiffAt).comp (Φ (v₀, h₀)) hΘ_smooth
  refine hfst_Θ_smooth.congr_of_eventuallyEq ?_
  have hball_pre : Θ ⁻¹' (ball (0 : V) δ ×ˢ univ) ∈ 𝓝 (Φ (v₀, h₀)) := by
    refine hΘ_smooth.continuousAt.preimage_mem_nhds ?_
    rw [hΘ_g₀]
    exact (isOpen_ball.prod isOpen_univ).mem_nhds ⟨hv₀_ball, mem_univ 0⟩
  filter_upwards [hRF_v₀.localInverse_open_source.mem_nhds hg₀_src, hball_pre]
    with g hg_src hg_ball
  let q : V × 𝔥 := Θ g
  have hq_ball : q.1 ∈ ball (0 : V) δ := hg_ball.1
  have hq_right : (R_diffeo ∘ F) q = g := hRF_v₀.localInverse_right_inv hg_src
  have hexp_q2 : _root_.lieExp (I := I) (q.2 : LeftInvariantDerivation I G) ∈ H :=
    TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH q.2.2
  let h' : H := ⟨_root_.lieExp (I := I) (q.2 : LeftInvariantDerivation I G) * (h₀ : G),
    H.mul_mem hexp_q2 h₀.2⟩
  have hg_Φ : g = Φ (q.1, h') := by
    rw [← hq_right, show q = (q.1, q.2) from rfl]
    simp [R_diffeo, Φ, h', hF_apply, hιV_apply, mul_assoc]
  change π g = q.1
  rw [hg_Φ, hπ_eq_of_mem h' hq_ball]

/-- **Montgomery–Zippin subgroup neighborhood theorem (explicit `LieGroup` model).**
Let $G$ be a compact smooth finite-dimensional real Lie group and $H \le G$ be a closed subgroup.
Then there exists an open subset $O \subseteq G$ containing $H$ such that every subgroup $K \le G$
with $(K : \mathrm{Set}\,G) \subseteq O$ is subconjugate to $H$, i.e.,
$K \le \mathrm{ConjAct.toConjAct}\,g \bullet H$ (equivalently $g^{-1} k g \in H$ for all $k \in K$)
for some $g \in G$. -/
theorem exists_isOpen_subconjugate_of_isClosed
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ O : Set G, IsOpen O ∧ (H : Set G) ⊆ O ∧
      ∀ K : Subgroup G, (K : Set G) ⊆ O → ∃ g : G, K ≤ ConjAct.toConjAct g • H := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨d, 𝔮, ψ, ρH, hcompl, hιV_ρH⟩ := exists_euclidean_complement_action_of_isClosed (I := I) H
  let V := EuclideanSpace ℝ (Fin d)
  obtain ⟨δ, π, hδ_pos, hT_open, hπ_eq_of_mem, hπ_smooth_at⟩ :=
    exists_exponential_slice_tube_of_isClosed (I := I) (V := V) hH 𝔮 ψ hcompl
  let ιV : V →L[ℝ] LeftInvariantDerivation I G := 𝔮.subtypeL.comp ψ.symm.toContinuousLinearMap
  have hιV_apply : ∀ v : V, ιV v = (ψ.symm v : LeftInvariantDerivation I G) := fun _ ↦ rfl
  let Φ : V × H → G := fun p ↦
    _root_.lieExp (I := I) (ψ.symm p.1 : LeftInvariantDerivation I G) * (p.2 : G)
  let T_δ : Set G := Φ '' (ball (0 : V) δ ×ˢ univ)
  have hT_δ_open : IsOpen T_δ := hT_open δ hδ_pos le_rfl
  have hπ_decomp : ∀ {g : G}, g ∈ T_δ →
      π g ∈ ball (0 : V) δ ∧ ∃ h : H, g = Φ (π g, h) := by
    rintro _ ⟨⟨v, h⟩, ⟨hv, -⟩, rfl⟩
    rw [hπ_eq_of_mem h hv]
    exact ⟨hv, h, rfl⟩
  have hπ_mul_H : ∀ {g : G} (_ : g ∈ T_δ) (h : H),
      g * (h : G) ∈ T_δ ∧ π (g * (h : G)) = π g := by
    intro g hg h
    obtain ⟨hv, h₁, hg_eq⟩ := hπ_decomp hg
    have hprod_eq : g * (h : G) = Φ (π g, h₁ * h) :=
      calc
        g * (h : G) = Φ (π g, h₁) * (h : G) := congrArg (· * (h : G)) hg_eq
        _ = Φ (π g, h₁ * h) := by simp [Φ, mul_assoc]
    exact ⟨hprod_eq ▸ mem_image_of_mem Φ ⟨hv, mem_univ _⟩,
      by rw [hprod_eq, hπ_eq_of_mem _ hv]⟩
  have hπ_contOn : ContinuousOn π T_δ := fun g hg ↦
    (hπ_smooth_at g hg).continuousAt.continuousWithinAt
  have hexp_ιV_smooth : ContMDiff 𝓘(ℝ, V) I ∞
      (fun v : V ↦ _root_.lieExp (I := I) (ιV v)) :=
    (_root_.contMDiff_lieExp (I := I) (G := G)).comp ιV.contDiff.contMDiff
  let prodExp : V × V → G := fun p ↦
    _root_.lieExp (I := I) (ιV p.1) * _root_.lieExp (I := I) (ιV p.2)
  have hprodExp_smooth : ContMDiff 𝓘(ℝ, V × V) I ∞ prodExp :=
    (hexp_ιV_smooth.comp contDiff_fst.contMDiff).mul (hexp_ιV_smooth.comp contDiff_snd.contMDiff)
  have h1_T_δ : (1 : G) ∈ T_δ := ⟨(0, 1), ⟨mem_ball_self hδ_pos, mem_univ _⟩, by simp [Φ]⟩
  have hprodExp_pre_nhds : prodExp ⁻¹' T_δ ∈ 𝓝 ((0 : V), (0 : V)) :=
    hprodExp_smooth.continuous.continuousAt.preimage_mem_nhds
      (hT_δ_open.mem_nhds (by simpa [prodExp] using h1_T_δ))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_T⟩ := Metric.mem_nhds_iff.mp hprodExp_pre_nhds
  let δ_prod : ℝ := min δ δ₂
  have hδ_prod_pos : 0 < δ_prod := lt_min hδ_pos hδ₂_pos
  let β : V × V → V := π ∘ prodExp
  have hβ_smooth0 : ContDiffAt ℝ 2 β (0, 0) := by
    have hm0 : prodExp (0, 0) = 1 := by simp [prodExp]
    have hπ_at1 : ContMDiffAt I 𝓘(ℝ, V) ∞ π (prodExp (0, 0)) := hm0.symm ▸ hπ_smooth_at 1 h1_T_δ
    have hβ_mdiff : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, V) ∞ β (0, 0) :=
      hπ_at1.comp (0, 0) hprodExp_smooth.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hβ_mdiff).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hβ_zero_ev : ∀ᶠ w in 𝓝 (0 : V), β (0, w) = w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw
    dsimp only [β, Function.comp_apply, prodExp]
    rw [map_zero, _root_.lieExp_zero, one_mul]
    have hΦ1 : _root_.lieExp (I := I) (ιV w) = Φ (w, 1) := by simp [Φ, hιV_apply]
    rw [hΦ1, hπ_eq_of_mem 1 hw]
  obtain ⟨r, η, hr_pos, hr_lt_δ_prod, hη_pos, hη_lt_r8, hβ_sc, hβ_sub⟩ :=
    exists_radius_strictConvexOn_and_sub_bound_of_contDiffAt hδ_prod_pos hβ_smooth0 hβ_zero_ev
  have hr_lt_δ : r < δ := lt_of_lt_of_le hr_lt_δ_prod (min_le_left _ _)
  have hr_lt_δ₂ : r < δ₂ := lt_of_lt_of_le hr_lt_δ_prod (min_le_right _ _)
  have hη_lt_r : η < r := by linarith
  let T_η : Set G := Φ '' (ball (0 : V) η ×ˢ univ)
  have hT_η_open : IsOpen T_η := hT_open η hη_pos (hη_lt_r.le.trans hr_lt_δ.le)
  have hH_sub_T_η : (H : Set G) ⊆ T_η := fun h hh ↦
    ⟨(0, ⟨h, hh⟩), ⟨mem_ball_self hη_pos, mem_univ _⟩, by simp [Φ]⟩
  obtain ⟨O, hO_open, hH_sub_O, hclO_sub_T_η⟩ :=
    hH.isCompact.exists_isOpen_closure_subset (hT_η_open.mem_nhdsSet.mpr hH_sub_T_η)
  refine ⟨O, hO_open, hH_sub_O, fun K hKO ↦ ?_⟩
  let Γ : Subgroup G := K.topologicalClosure
  have hΓ_closed : IsClosed (Γ : Set G) := Subgroup.isClosed_topologicalClosure K
  have _ : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ_closed.isCompact
  have hΓ_sub_T_η : (Γ : Set G) ⊆ T_η := by
    rw [Subgroup.topologicalClosure_coe]
    exact (closure_mono hKO).trans hclO_sub_T_η
  have hγ_decomp : ∀ γ : Γ, ∃ (z : V) (h : H),
      z ∈ ball (0 : V) η ∧ π (γ : G) = z ∧
      ∀ {y : V}, y ∈ closedBall (0 : V) r →
        (γ : G) * _root_.lieExp (I := I) (ιV y) ∈ T_δ ∧
          π ((γ : G) * _root_.lieExp (I := I) (ιV y)) = β (z, ρH h y) := by
    intro γ
    obtain ⟨⟨z, h⟩, ⟨hz_η, -⟩, hγ_eq⟩ := hΓ_sub_T_η γ.2
    have hz_δ : z ∈ ball (0 : V) δ := ball_subset_ball (hη_lt_r.le.trans hr_lt_δ.le) hz_η
    have hπ_γ : π (γ : G) = z := by rw [← hγ_eq, hπ_eq_of_mem h hz_δ]
    refine ⟨z, h, hz_η, hπ_γ, fun {y} hy ↦ ?_⟩
    have hconj_eq : (h : G) * _root_.lieExp (I := I) (ιV y) * (h : G)⁻¹ =
        _root_.lieExp (I := I) (ιV (ρH h y)) := by
      rw [TauCeti.Lie.conj_lieExp, hιV_apply, hιV_apply, hιV_ρH]
    have hmul_eq : (γ : G) * _root_.lieExp (I := I) (ιV y) =
        prodExp (z, ρH h y) * (h : G) := by
      rw [← hγ_eq]
      dsimp only [Φ, prodExp]
      rw [← hιV_apply z]
      calc
        _root_.lieExp (I := I) (ιV z) * (h : G) * _root_.lieExp (I := I) (ιV y)
            = _root_.lieExp (I := I) (ιV z) *
                ((h : G) * _root_.lieExp (I := I) (ιV y) * (h : G)⁻¹) * (h : G) := by group
        _ = _root_.lieExp (I := I) (ιV z) *
              _root_.lieExp (I := I) (ιV (ρH h y)) * (h : G) := by rw [hconj_eq]
    have hw_norm : ‖ρH h y‖ ≤ r := by
      rw [(ρH h).norm_map]
      exact mem_closedBall_zero_iff.mp hy
    have hzw_δ₂ : (z, ρH h y) ∈ ball ((0 : V), (0 : V)) δ₂ := by
      rw [mem_ball, Prod.dist_eq]
      simp only [dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hz_η).trans (hη_lt_r.trans hr_lt_δ₂))
        (lt_of_le_of_lt hw_norm hr_lt_δ₂)
    have hprod_T_δ : prodExp (z, ρH h y) ∈ T_δ := hδ₂_T hzw_δ₂
    obtain ⟨hmem_T, hπ_mul⟩ := hπ_mul_H hprod_T_δ h
    exact ⟨hmul_eq ▸ hmem_T, by rw [hmul_eq, hπ_mul]; rfl⟩
  let α : Γ → V → V := fun γ y ↦ π ((γ : G) * _root_.lieExp (I := I) (ιV y))
  have hα_cont : ContinuousOn (fun p : Γ × V ↦ α p.1 p.2) (univ ×ˢ closedBall (0 : V) r) := by
    have hact_cont : Continuous (fun p : Γ × V ↦
        (p.1 : G) * _root_.lieExp (I := I) (ιV p.2)) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (hexp_ιV_smooth.continuous.comp continuous_snd)
    exact hπ_contOn.comp hact_cont.continuousOn fun p hp ↦
      let ⟨_, _, _, _, hact⟩ := hγ_decomp p.1; (hact hp.2).1
  have hα_sc : ∀ γ : Γ, StrictConvexOn ℝ (closedBall (0 : V) r)
      (fun y ↦ (1 / 2 : ℝ) * ‖α γ y‖ ^ 2) := by
    intro γ
    obtain ⟨z, h₀, hz_η, _, hact⟩ := hγ_decomp γ
    have hsc_z := hβ_sc z (ball_subset_closedBall hz_η)
    refine ⟨convex_closedBall 0 r, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
    have hw₁ : ρH h₀ y₁ ∈ closedBall (0 : V) r := by
      rw [mem_closedBall_zero_iff, (ρH h₀).norm_map]
      exact mem_closedBall_zero_iff.mp hy₁
    have hw₂ : ρH h₀ y₂ ∈ closedBall (0 : V) r := by
      rw [mem_closedBall_zero_iff, (ρH h₀).norm_map]
      exact mem_closedBall_zero_iff.mp hy₂
    have hw_ne : ρH h₀ y₁ ≠ ρH h₀ y₂ := (ρH h₀).injective.ne hne
    have hy_comb : a • y₁ + b • y₂ ∈ closedBall (0 : V) r :=
      (convex_closedBall 0 r) hy₁ hy₂ ha.le hb.le hab
    have hmap_comb : ρH h₀ (a • y₁ + b • y₂) = a • ρH h₀ y₁ + b • ρH h₀ y₂ := by
      rw [map_add, map_smul, map_smul]
    have hineq := hsc_z.2 hw₁ hw₂ hw_ne ha hb hab
    simpa only [α, (hact hy₁).2, (hact hy₂).2, (hact hy_comb).2, hmap_comb] using hineq
  have hα_zero : ∀ γ : Γ, ‖α γ 0‖ ≤ η := by
    intro γ
    obtain ⟨z, _, hz_η, hπ_γ, _⟩ := hγ_decomp γ
    have h0 : α γ 0 = z := by simpa [α] using hπ_γ
    rw [h0]
    exact (mem_ball_zero_iff.mp hz_η).le
  have hα_norm_sub : ∀ γ : Γ, ∀ y ∈ closedBall (0 : V) r, |‖α γ y‖ - ‖y‖| ≤ r / 8 := by
    intro γ y hy
    obtain ⟨z, h, hz_η, _, hact⟩ := hγ_decomp γ
    have hw_cl : ρH h y ∈ closedBall (0 : V) r := by
      rw [mem_closedBall_zero_iff, (ρH h).norm_map]
      exact mem_closedBall_zero_iff.mp hy
    have hsub := hβ_sub z (ball_subset_closedBall hz_η) (ρH h y) hw_cl
    have hnorm_eq : ‖y‖ = ‖ρH h y‖ := ((ρH h).norm_map y).symm
    dsimp only [α]
    rw [(hact hy).2, hnorm_eq]
    exact (abs_norm_sub_norm_le _ _).trans hsub
  have hα_mul : ∀ (γ₁ γ₂ : Γ) {y : V}, y ∈ closedBall (0 : V) r →
      α γ₂ y ∈ closedBall (0 : V) r → α (γ₁ * γ₂) y = α γ₁ (α γ₂ y) := by
    intro γ₁ γ₂ y hy hα₂_cl
    obtain ⟨_, _, _, _, hact₂⟩ := hγ_decomp γ₂
    obtain ⟨_, _, _, _, hact₁⟩ := hγ_decomp γ₁
    obtain ⟨_, h₂, hdecomp₂⟩ := hπ_decomp (hact₂ hy).1
    have hmul_assoc : ((γ₁ * γ₂ : Γ) : G) * _root_.lieExp (I := I) (ιV y) =
        ((γ₁ : G) * _root_.lieExp (I := I) (ιV (α γ₂ y))) * (h₂ : G) := by
      rw [Subgroup.coe_mul, mul_assoc, hdecomp₂]
      dsimp only [Φ, α]
      rw [← hιV_apply, mul_assoc]
    dsimp only [α]
    rw [hmul_assoc, (hπ_mul_H (hact₁ hα₂_cl).1 h₂).2]
  obtain ⟨y_star, hy_star_cl, hy_star_fix⟩ :=
    exists_fixedPoint_of_localAction_strictConvexOn hr_pos hη_lt_r8 hα_cont hα_sc hα_zero
      hα_norm_sub hα_mul
  let g : G := _root_.lieExp (I := I) (ιV y_star)
  refine ⟨g, Subgroup.le_toConjAct_smul_iff.mpr fun k hk ↦ ?_⟩
  let γ_k : Γ := ⟨k, Subgroup.le_topologicalClosure K hk⟩
  obtain ⟨_, _, _, _, hact_k⟩ := hγ_decomp γ_k
  obtain ⟨_, h_k, hdecomp_k⟩ := hπ_decomp (hact_k hy_star_cl).1
  have hfix_k : π (k * g) = y_star := hy_star_fix γ_k
  rw [hfix_k] at hdecomp_k
  have hg_def : _root_.lieExp (I := I) (ψ.symm y_star : LeftInvariantDerivation I G) = g := rfl
  dsimp only [Φ] at hdecomp_k
  rw [hg_def] at hdecomp_k
  have h_eq_hk : g⁻¹ * k * g = (h_k : G) := by
    calc
      g⁻¹ * k * g = g⁻¹ * (k * g) := by group
      _ = g⁻¹ * (g * (h_k : G)) := by rw [hdecomp_k]
      _ = (h_k : G) := inv_mul_cancel_left g (h_k : G)
  rw [h_eq_hk]
  exact h_k.2

end LieGroup

/-! ### Section 5: `IsFiniteDimRealLieGroup` Montgomery–Zippin and Tube Isotropy Subconjugacy -/

namespace LieGroup

/-- `Subgroup.IsSubconjugate` formulation of `LieGroup.exists_isOpen_subconjugate_of_isClosed`:
every subgroup $K \le G$ contained in $O$ satisfies `K.IsSubconjugate H`. -/
theorem exists_isOpen_isSubconjugate_of_isClosed
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ O : Set G, IsOpen O ∧ (H : Set G) ⊆ O ∧
      ∀ K : Subgroup G, (K : Set G) ⊆ O → K.IsSubconjugate H := by
  obtain ⟨O, hO_open, hH_sub, hsub⟩ := exists_isOpen_subconjugate_of_isClosed (I := I) hH
  exact ⟨O, hO_open, hH_sub, fun K hKO ↦
    Subgroup.isSubconjugate_iff_exists_le_toConjAct_smul.mpr (hsub K hKO)⟩

end LieGroup

namespace TopologicalGroup.IsFiniteDimRealLieGroup

/-- **Montgomery–Zippin subgroup neighborhood theorem (`IsFiniteDimRealLieGroup` formulation).**
Let $G$ be a compact finite-dimensional real Lie group (`CompactSpace G` and
`TopologicalGroup.IsFiniteDimRealLieGroup G`) and $H \le G$ be a closed subgroup. Then there exists
an open subset $O \subseteq G$ containing $H$ such that every subgroup $K \le G$ with
$(K : \mathrm{Set}\,G) \subseteq O$ satisfies $K \le \mathrm{ConjAct.toConjAct}\,g \bullet H$ for
some $g \in G$ (equivalently `K.IsSubconjugate H`). -/
theorem exists_isOpen_subconjugate_of_isClosed
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ O : Set G, IsOpen O ∧ (H : Set G) ⊆ O ∧
      ∀ K : Subgroup G, (K : Set G) ⊆ O → ∃ g : G, K ≤ ConjAct.toConjAct g • H := by
  obtain ⟨_, d, cs, hlie⟩ := hG
  exact @LieGroup.exists_isOpen_subconjugate_of_isClosed
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    _ _ _ _ (𝓡 d) G _ cs _ hlie _ H hH

/-- `Subgroup.IsSubconjugate` variant of
`TopologicalGroup.IsFiniteDimRealLieGroup.exists_isOpen_subconjugate_of_isClosed`. -/
theorem exists_isOpen_isSubconjugate_of_isClosed
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ O : Set G, IsOpen O ∧ (H : Set G) ⊆ O ∧
      ∀ K : Subgroup G, (K : Set G) ⊆ O → K.IsSubconjugate H := by
  obtain ⟨_, d, cs, hlie⟩ := hG
  exact @LieGroup.exists_isOpen_isSubconjugate_of_isClosed
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    _ _ _ _ (𝓡 d) G _ cs _ hlie _ H hH

end TopologicalGroup.IsFiniteDimRealLieGroup

namespace MulAction

/-- General proper-action reduction: if the stabilizer `MulAction.stabilizer G x` admits an open
neighborhood `O ⊆ G` in which every subgroup is subconjugate to `MulAction.stabilizer G x`, then the
orbit `MulAction.orbit G x` admits a `G`-invariant open neighborhood `W ⊆ X` whose stabilizers are
all subconjugate to `MulAction.stabilizer G x`. -/
private lemma exists_isOpen_invariant_isotropy_subconjugate_of_stabilizer_nhds
    {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X)
    (hsubconj : ∃ O : Set G, IsOpen O ∧ (MulAction.stabilizer G x : Set G) ⊆ O ∧
      ∀ K : Subgroup G, (K : Set G) ⊆ O →
        ∃ g : G, K ≤ ConjAct.toConjAct g • MulAction.stabilizer G x) :
    ∃ W : Set X, IsOpen W ∧ MulAction.orbit G x ⊆ W ∧ (∀ g : G, g • W ⊆ W) ∧
      ∀ y ∈ W, ∃ g : G,
        MulAction.stabilizer G y ≤ ConjAct.toConjAct g • MulAction.stabilizer G x := by
  have _ : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  obtain ⟨O, hO_open, hstab_sub_O, hO_subconj⟩ := hsubconj
  have hO_nhdsSet : O ∈ 𝓝ˢ (MulAction.stabilizer G x : Set G) :=
    hO_open.mem_nhdsSet.mpr hstab_sub_O
  obtain ⟨U₀, hU₀_nhds, hU₀_O⟩ := ProperSMul.mem_nhdsSet_stabilizer_iff.mp hO_nhdsSet
  let U : Set X := interior U₀
  have hU_open : IsOpen U := isOpen_interior
  have hx_U : x ∈ U := mem_interior_iff_mem_nhds.mpr hU₀_nhds
  let W : Set X := ⋃ g : G, g • U
  have hW_open : IsOpen W := isOpen_iUnion fun g ↦ (Homeomorph.smul g).isOpenMap U hU_open
  have horb_sub : MulAction.orbit G x ⊆ W := by
    rintro _ ⟨g, rfl⟩
    exact mem_iUnion.mpr ⟨g, ⟨x, hx_U, rfl⟩⟩
  have hW_inv : ∀ g : G, g • W ⊆ W := by
    rintro g _ ⟨w, hw, rfl⟩
    obtain ⟨g', u, hu, rfl⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨g * g', ⟨u, hu, mul_smul g g' u⟩⟩
  refine ⟨W, hW_open, horb_sub, hW_inv, fun y hy ↦ ?_⟩
  obtain ⟨g₀, u, hu_U, rfl⟩ := mem_iUnion.mp hy
  have hu_U₀ : u ∈ U₀ := interior_subset hu_U
  have hstab_u_sub_O : (MulAction.stabilizer G u : Set G) ⊆ O := by
    intro k hk
    apply hU₀_O
    rw [Set.mem_ofPred_eq]
    exact ⟨u, ⟨u, hu_U₀, hk⟩, hu_U₀⟩
  obtain ⟨g₁, hg₁⟩ := hO_subconj (MulAction.stabilizer G u) hstab_u_sub_O
  refine ⟨g₀ * g₁, Subgroup.le_toConjAct_smul_iff.mpr fun k hk ↦ ?_⟩
  have hk_conj_u : g₀⁻¹ * k * g₀ ∈ MulAction.stabilizer G u := by
    rw [MulAction.mem_stabilizer_iff] at hk ⊢
    have hact : (g₀⁻¹ * k * g₀) • u = g₀⁻¹ • (k • (g₀ • u)) := by simp [mul_smul]
    rw [hact, hk, inv_smul_smul]
  have hk_H := Subgroup.le_toConjAct_smul_iff.mp hg₁ (g₀⁻¹ * k * g₀) hk_conj_u
  have hassoc : (g₀ * g₁)⁻¹ * k * (g₀ * g₁) = g₁⁻¹ * (g₀⁻¹ * k * g₀) * g₁ := by group
  rwa [hassoc]

/-- **Tube isotropy subconjugacy theorem (`IsFiniteDimRealLieGroup` formulation).**
Let $G$ be a compact finite-dimensional real Lie group acting continuously on a Hausdorff space $X$,
and let $x \in X$. Then there exists a $G$-invariant open neighborhood $W \subseteq X$ of the orbit
$\mathrm{MulAction.orbit}\,G\,x$ (in particular $x \in W$) such that for every $y \in W$, the
stabilizer $\mathrm{MulAction.stabilizer}\,G\,y$ is subconjugate to
$\mathrm{MulAction.stabilizer}\,G\,x$, i.e., there exists $g \in G$ with
$\mathrm{MulAction.stabilizer}\,G\,y \le \mathrm{ConjAct.toConjAct}\,g \bullet
\mathrm{MulAction.stabilizer}\,G\,x$. -/
theorem exists_isOpen_invariant_isotropy_subconjugate
    {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    ∃ W : Set X, IsOpen W ∧ MulAction.orbit G x ⊆ W ∧ (∀ g : G, g • W ⊆ W) ∧
      ∀ y ∈ W, ∃ g : G,
        MulAction.stabilizer G y ≤ ConjAct.toConjAct g • MulAction.stabilizer G x := by
  let _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have hstab_closed : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  exact exists_isOpen_invariant_isotropy_subconjugate_of_stabilizer_nhds x
    (hG.exists_isOpen_subconjugate_of_isClosed hstab_closed)

/-- `Subgroup.IsSubconjugate` formulation of
`MulAction.exists_isOpen_invariant_isotropy_subconjugate`. -/
theorem exists_isOpen_invariant_isotropy_isSubconjugate
    {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    ∃ W : Set X, IsOpen W ∧ MulAction.orbit G x ⊆ W ∧ (∀ g : G, g • W ⊆ W) ∧
      ∀ y ∈ W, (MulAction.stabilizer G y).IsSubconjugate (MulAction.stabilizer G x) := by
  obtain ⟨W, hW_open, horb_sub, hW_inv, hsub⟩ :=
    exists_isOpen_invariant_isotropy_subconjugate hG x
  exact ⟨W, hW_open, horb_sub, hW_inv, fun y hy ↦
    Subgroup.isSubconjugate_iff_exists_le_toConjAct_smul.mpr (hsub y hy)⟩

/-- **Tube isotropy subconjugacy theorem (explicit `LieGroup` formulation).**
Let $G$ be a compact smooth finite-dimensional real Lie group acting continuously on a Hausdorff
space $X$, and let $x \in X$. Then there exists a $G$-invariant open neighborhood $W \subseteq X$ of
$\mathrm{MulAction.orbit}\,G\,x$ such that for every $y \in W$,
$\mathrm{MulAction.stabilizer}\,G\,y$ is subconjugate to $\mathrm{MulAction.stabilizer}\,G\,x$. -/
theorem exists_isOpen_invariant_isotropy_subconjugate_of_lieGroup
    {E M G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    ∃ W : Set X, IsOpen W ∧ MulAction.orbit G x ⊆ W ∧ (∀ g : G, g • W ⊆ W) ∧
      ∀ y ∈ W, ∃ g : G,
        MulAction.stabilizer G y ≤ ConjAct.toConjAct g • MulAction.stabilizer G x := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hstab_closed : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  exact exists_isOpen_invariant_isotropy_subconjugate_of_stabilizer_nhds x
    (LieGroup.exists_isOpen_subconjugate_of_isClosed (I := I) hstab_closed)

/-- **Concrete positive witness**: for any continuous action of `Circle` on a Hausdorff space $X$
and any $x \in X$, the orbit `MulAction.orbit Circle x` admits a `Circle`-invariant open
neighborhood whose stabilizers are subconjugate to `MulAction.stabilizer Circle x`. -/
theorem exists_isOpen_invariant_isotropy_subconjugate_circle
    {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
    (x : X) :
    ∃ W : Set X, IsOpen W ∧ MulAction.orbit Circle x ⊆ W ∧ (∀ g : Circle, g • W ⊆ W) ∧
      ∀ y ∈ W, ∃ g : Circle,
        MulAction.stabilizer Circle y ≤
          ConjAct.toConjAct g • MulAction.stabilizer Circle x :=
  exists_isOpen_invariant_isotropy_subconjugate TopologicalGroup.isFiniteDimRealLieGroup_circle x

end MulAction

namespace TopologicalGroup

/-- **Sharpness of the Lie-group hypothesis in Montgomery–Zippin:**
In the compact Hausdorff non-Lie group `CantorGroup = ∀ _ : ℕ, Multiplicative (ZMod 2)`, the closed
trivial subgroup $\bot$ admits **no** open neighborhood $O$ in which every subgroup is subconjugate
to $\bot$. -/
theorem not_exists_isOpen_subconjugate_bot_cantorGroup :
    ¬ ∃ O : Set CantorGroup, IsOpen O ∧ ((⊥ : Subgroup CantorGroup) : Set CantorGroup) ⊆ O ∧
      ∀ K : Subgroup CantorGroup, (K : Set CantorGroup) ⊆ O →
        ∃ g : CantorGroup, K ≤ ConjAct.toConjAct g • (⊥ : Subgroup CantorGroup) := by
  rintro ⟨O, hO_open, h1_O, hsub⟩
  have hO_nhds : O ∈ 𝓝 (1 : CantorGroup) := hO_open.mem_nhds (h1_O (Subgroup.one_mem ⊥))
  have hnss : HasNoSmallSubgroups CantorGroup := ⟨O, hO_nhds, fun K hKO ↦ by
    obtain ⟨g, hg⟩ := hsub K hKO
    rw [Subgroup.smul_bot] at hg
    exact le_bot_iff.mp hg⟩
  exact not_hasNoSmallSubgroups_cantorGroup hnss

/-- Continuous shear `MulAction` of the discrete $0$-dimensional Lie group `Multiplicative ℤ` on
the Hausdorff cylinder `ℝ × AddCircle (1 : ℝ)`, given by
`g • (r, θ) = (r, θ + QuotientAddGroup.mk ((Multiplicative.toAdd g : ℤ) • r))`. -/
@[instance_reducible]
def cylinderShearMulAction : MulAction (Multiplicative ℤ) (ℝ × AddCircle (1 : ℝ)) where
  smul g p := (p.1, p.2 + QuotientAddGroup.mk (Multiplicative.toAdd g • p.1))
  one_smul p := by
    ext
    · rfl
    · change p.2 + QuotientAddGroup.mk ((0 : ℤ) • p.1) = p.2
      simp
  mul_smul g₁ g₂ p := by
    ext
    · rfl
    · change p.2 + QuotientAddGroup.mk (Multiplicative.toAdd (g₁ * g₂) • p.1) =
        (p.2 + QuotientAddGroup.mk (Multiplicative.toAdd g₂ • p.1)) +
          QuotientAddGroup.mk (Multiplicative.toAdd g₁ • p.1)
      rw [toAdd_mul, add_zsmul, QuotientAddGroup.mk_add, add_comm
        (QuotientAddGroup.mk (Multiplicative.toAdd g₁ • p.1)), ← add_assoc]

/-- Definitional action formula for `TopologicalGroup.cylinderShearMulAction`. -/
lemma cylinderShearMulAction_smul_def (g : Multiplicative ℤ) (p : ℝ × AddCircle (1 : ℝ)) :
    (@HSMul.hSMul _ _ _ (@ instHSMul _ _ cylinderShearMulAction.toSMul) g p) =
      (p.1, p.2 + QuotientAddGroup.mk (Multiplicative.toAdd g • p.1)) := by
  rfl

/-- Continuity of the cylinder shear action `TopologicalGroup.cylinderShearMulAction`. -/
theorem continuousSMul_cylinderShearMulAction :
    let _ := cylinderShearMulAction
    ContinuousSMul (Multiplicative ℤ) (ℝ × AddCircle (1 : ℝ)) := by
  let _ := cylinderShearMulAction
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨g, p⟩ ↦ ?_⟩
  have hcont_g : Continuous (fun q : ℝ × AddCircle (1 : ℝ) ↦ g • q) :=
    continuous_fst.prodMk
      (continuous_snd.add
        (QuotientAddGroup.continuous_mk.comp (continuous_fst.zsmul (Multiplicative.toAdd g))))
  have hev : (fun x : Multiplicative ℤ × (ℝ × AddCircle (1 : ℝ)) ↦ x.1 • x.2) =ᶠ[𝓝 (g, p)]
      fun x ↦ g • x.2 := by
    have hg_open : IsOpen ({g} : Set (Multiplicative ℤ)) := isOpen_discrete _
    filter_upwards [(hg_open.prod isOpen_univ).mem_nhds ⟨rfl, mem_univ p⟩] with x hx
    rw [mem_singleton_iff.mp hx.1]
  exact (hcont_g.comp continuous_snd).continuousAt.congr_of_eventuallyEq hev

/-- **Sharpness of compactness in Tube Isotropy Subconjugacy:**
The non-compact discrete $0$-dimensional real Lie group `Multiplicative ℤ` satisfies
`IsFiniteDimRealLieGroup (Multiplicative ℤ)` and acts continuously on the Hausdorff cylinder
`ℝ × AddCircle (1 : ℝ)` via `cylinderShearMulAction`, yet at `x = (√2, 0)` there is **no** open
neighborhood `W ∋ x` whose stabilizers are subconjugate to `MulAction.stabilizer _ x = ⊥`. -/
theorem not_exists_isOpen_isotropy_subconjugate_cylinderShear :
    let _ := cylinderShearMulAction
    IsFiniteDimRealLieGroup (Multiplicative ℤ) ∧
      ContinuousSMul (Multiplicative ℤ) (ℝ × AddCircle (1 : ℝ)) ∧
      ¬ ∃ W : Set (ℝ × AddCircle (1 : ℝ)), IsOpen W ∧ ((√2 : ℝ), (0 : AddCircle (1 : ℝ))) ∈ W ∧
        ∀ y ∈ W, ∃ g : Multiplicative ℤ,
          MulAction.stabilizer (Multiplicative ℤ) y ≤
            ConjAct.toConjAct g •
              MulAction.stabilizer (Multiplicative ℤ) ((√2 : ℝ), (0 : AddCircle (1 : ℝ))) := by
  let _ := cylinderShearMulAction
  refine ⟨isFiniteDimRealLieGroup_of_discreteTopology (Multiplicative ℤ),
    continuousSMul_cylinderShearMulAction, ?_⟩
  rintro ⟨W, hW_open, hx_W, hsub⟩
  have hstab_irr :
      MulAction.stabilizer (Multiplicative ℤ) ((√2 : ℝ), (0 : AddCircle (1 : ℝ))) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    let n : ℤ := Multiplicative.toAdd g
    rw [MulAction.mem_stabilizer_iff] at hg
    have hg2 : QuotientAddGroup.mk (n • (√2 : ℝ)) = (0 : AddCircle (1 : ℝ)) := by
      have hp := (Prod.ext_iff.mp hg).2
      change (0 : AddCircle (1 : ℝ)) + QuotientAddGroup.mk (n • (√2 : ℝ)) = 0 at hp
      simpa using hp
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hg2
    have hk1 : √2 * (n : ℝ) = (k : ℝ) := by
      have h' : (n : ℝ) * √2 = (k : ℝ) := by simpa [zsmul_eq_mul, mul_one] using hk.symm
      linarith
    by_contra hg_ne
    have hn_ne : (n : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (by simpa [n] using toAdd_eq_zero.not.mpr hg_ne)
    have hrat : √2 = (((k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact eq_div_of_mul_eq hn_ne hk1
    exact irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), hrat.symm⟩
  have hslice_open : IsOpen ((fun r : ℝ ↦ (r, (0 : AddCircle (1 : ℝ)))) ⁻¹' W) :=
    hW_open.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε_pos, hε_W⟩ := Metric.mem_nhds_iff.mp (hslice_open.mem_nhds hx_W)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (√2) hε_pos)
  have hq_mem_W : ((q : ℝ), (0 : AddCircle (1 : ℝ))) ∈ W := by
    apply hε_W
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let g_q : Multiplicative ℤ := Multiplicative.ofAdd (q.den : ℤ)
  have hg_q_ne : g_q ≠ 1 := by
    intro h1
    have h0 : (q.den : ℤ) = 0 := toAdd_eq_zero.mp h1
    exact Nat.cast_ne_zero.mpr q.pos.ne' h0
  have hg_q_stab :
      g_q ∈ MulAction.stabilizer (Multiplicative ℤ) ((q : ℝ), (0 : AddCircle (1 : ℝ))) := by
    rw [MulAction.mem_stabilizer_iff]
    refine Prod.ext rfl ?_
    change (0 : AddCircle (1 : ℝ)) + QuotientAddGroup.mk ((q.den : ℤ) • (q : ℝ)) = 0
    rw [zero_add]
    refine (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨q.num, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_natCast, mul_one]
    have hq_mul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num q
    linarith
  obtain ⟨g, hg⟩ := hsub _ hq_mem_W
  rw [hstab_irr, Subgroup.smul_bot] at hg
  exact hg_q_ne (Subgroup.mem_bot.mp (hg hg_q_stab))

end TopologicalGroup

end MontgomeryZippin

end
