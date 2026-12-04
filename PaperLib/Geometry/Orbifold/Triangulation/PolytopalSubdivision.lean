module

public import CslibFrontier.Foundations.Analysis.Brouwer
public import CslibFrontier.Foundations.Geometry.Polyhedra.Complex
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import all CslibFrontier.Foundations.Geometry.Polyhedra.Complex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivariant Polytopal Subdivision and Brouwer Perturbation Covering

This module provides three geometric and polytopal building blocks for orbifold triangulation:

1. **Brouwer perturbation covering lemma** on `EuclideanSpace ℝ (Fin dim)`: a continuous map
   close to the identity on a coordinate box (or closed ball) covers a concentric box (or ball)
   of half the radius.
2. **Equivariant compact convex polytope neighborhoods**: given a finite orthogonal group action
   `ρ : H →* (E ≃ₗᵢ[ℝ] E)` and `r > 0`, constructs an `H`-invariant compact convex polytope
   `Q ⊆ Metric.ball 0 r` with `0 ∈ interior Q`, together with scaling and interior contraction
   properties.
3. **Equivariant hyperplane-sliced polytopal complexes and isotropy-separated barycentric
   subdivision**: constructs an `H`-invariant `Cslib.Polyhedra.PolytopalComplex E` refining a
   finite `H`-invariant family of polytopes along all bounding hyperplanes and isotropy walls, so
   that its barycentric subdivision satisfies the Bredon condition and isotropy constancy on open
   simplices.

## Main definitions

* `PaperLib.Geometry.Orbifold.coordBox`: closed coordinate box
  `{z | ∀ a, |z.ofLp a - y.ofLp a| ≤ ρ}`.

## Main results

* `PaperLib.Geometry.Orbifold.coordBox_subset_image_of_norm_sub_le` and
  `PaperLib.Geometry.Orbifold.exists_ball_subset_image_of_norm_sub_le`: Brouwer perturbation
  covering lemmas on boxes and balls.
* `PaperLib.Geometry.Orbifold.exists_equivariant_polytope_nhds`: existence of an `H`-invariant
  polytope neighborhood inside any ball around `0`.
* `PaperLib.Geometry.Orbifold.exists_equivariant_polytopal_barycentricSubdivision`: equivariant
  hyperplane-sliced polytopal complex with the isotropy wall property and its Bredon barycentric
  subdivision.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter III.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer, 1972.
-/

public section

namespace PaperLib.Geometry.Orbifold

open Set Finset
open scoped Pointwise

/-! ### 1. Brouwer Perturbation Covering Lemma -/

section BrouwerCovering

/-- The closed coordinate box of half-side `ρ` centered at `y` in `EuclideanSpace ℝ (Fin dim)`. -/
@[expose] def coordBox {dim : ℕ} (y : EuclideanSpace ℝ (Fin dim)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin dim)) :=
  {z | ∀ a, |z.ofLp a - y.ofLp a| ≤ ρ}

theorem mem_coordBox_iff {dim : ℕ} {y z : EuclideanSpace ℝ (Fin dim)} {ρ : ℝ} :
    z ∈ coordBox y ρ ↔ ∀ a, |z.ofLp a - y.ofLp a| ≤ ρ := Iff.rfl

private theorem norm_sub_le_sqrt_max_mul_of_mem_coordBox {dim : ℕ}
    {y z : EuclideanSpace ℝ (Fin dim)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : z ∈ coordBox y ρ) :
    ‖z - y‖ ≤ Real.sqrt (max dim 1 : ℕ) * ρ := by
  have hsq : ‖z - y‖ ^ 2 ≤ ((max dim 1 : ℕ) : ℝ) * ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ a : Fin dim, ‖(z - y).ofLp a‖ ^ 2
        ≤ ∑ _a : Fin dim, ρ ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg ((z - y).ofLp a), hz a]) (hz a)
      _ = (dim : ℝ) * ρ ^ 2 := by simp
      _ ≤ ((max dim 1 : ℕ) : ℝ) * ρ ^ 2 := by gcongr; exact_mod_cast le_max_left dim 1
  have hprod : (Real.sqrt (max dim 1 : ℕ) * ρ) ^ 2 = ((max dim 1 : ℕ) : ℝ) * ρ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [norm_nonneg (z - y), Real.sqrt_nonneg (max dim 1 : ℕ),
    mul_nonneg (Real.sqrt_nonneg (max dim 1 : ℕ)) hρ]

theorem coordBox_subset_closedBall {dim : ℕ} (y : EuclideanSpace ℝ (Fin dim)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    coordBox y ρ ⊆ Metric.closedBall y (Real.sqrt (max dim 1 : ℕ) * ρ) := fun _ hz => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_le_sqrt_max_mul_of_mem_coordBox hρ hz

theorem closedBall_subset_coordBox {dim : ℕ} (y : EuclideanSpace ℝ (Fin dim)) (ρ : ℝ) :
    Metric.closedBall y ρ ⊆ coordBox y ρ := fun z hz a => by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - y) a).trans hz

/-- **Brouwer perturbation covering lemma (box form)**: if `g` is continuous on `coordBox y ρ`
(`ρ > 0`) and moves each coordinate by at most `ρ / 2`, then `coordBox y (ρ / 2)` is covered by
the image `g '' coordBox y ρ`. -/
theorem coordBox_subset_image_of_norm_sub_le {dim : ℕ} {y : EuclideanSpace ℝ (Fin dim)} {ρ : ℝ}
    (hρ : 0 < ρ) {g : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (hg : ContinuousOn g (coordBox y ρ))
    (hclose : ∀ z ∈ coordBox y ρ, ∀ a, |(g z - z).ofLp a| ≤ ρ / 2) :
    coordBox y (ρ / 2) ⊆ g '' coordBox y ρ := by
  intro w hw
  let φ : (Fin dim → ℝ) → EuclideanSpace ℝ (Fin dim) :=
    fun t => WithLp.toLp 2 fun a => y.ofLp a + ρ * (2 * t a - 1)
  let ψ : EuclideanSpace ℝ (Fin dim) → Fin dim → ℝ :=
    fun z a => ((z.ofLp a - y.ofLp a) / ρ + 1) / 2
  have hφ_cont : Continuous φ :=
    (EuclideanSpace.equiv (Fin dim) ℝ).symm.continuous.comp
      (continuous_pi fun a => continuous_const.add
        (continuous_const.mul ((continuous_const.mul (continuous_apply a)).sub continuous_const)))
  have hψ_cont : Continuous ψ :=
    continuous_pi fun a =>
      ((((continuous_apply a).comp (EuclideanSpace.equiv (Fin dim) ℝ).continuous).sub
        continuous_const).div_const ρ |>.add continuous_const).div_const 2
  have hφ_maps : MapsTo φ (Icc (0 : Fin dim → ℝ) 1) (coordBox y ρ) := fun t ht a => by
    have h0 : 0 ≤ t a := ht.1 a; have h1 : t a ≤ 1 := ht.2 a
    have hsub : (φ t).ofLp a - y.ofLp a = ρ * (2 * t a - 1) := by simp [φ]
    have hab : |2 * t a - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [hsub, abs_mul, abs_of_pos hρ]; nlinarith
  have hφψ : ∀ z, φ (ψ z) = z := fun z => by
    ext a; simp only [φ, ψ]; have hρ0 : ρ ≠ 0 := hρ.ne'; field_simp; ring
  let f : (Fin dim → ℝ) → Fin dim → ℝ := fun t => ψ (φ t - g (φ t) + w)
  have hf_maps : MapsTo f (Icc (0 : Fin dim → ℝ) 1) (Icc (0 : Fin dim → ℝ) 1) := fun t ht => by
    have hbd : ∀ a, |(φ t - g (φ t) + w).ofLp a - y.ofLp a| ≤ ρ := fun a => by
      have h1 := abs_le.1 (hclose (φ t) (hφ_maps ht) a)
      have h2 := abs_le.1 (hw a)
      have e1 : (g (φ t) - φ t).ofLp a = (g (φ t)).ofLp a - (φ t).ofLp a := rfl
      have e2 : (φ t - g (φ t) + w).ofLp a = (φ t).ofLp a - (g (φ t)).ofLp a + w.ofLp a := rfl
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have hdiv : -1 ≤ ((φ t - g (φ t) + w).ofLp a - y.ofLp a) / ρ :=
        (le_div_iff₀ hρ).2 (by linarith [(abs_le.1 (hbd a)).1])
      simp only [f, ψ, Pi.zero_apply]; linarith
    · have hdiv : ((φ t - g (φ t) + w).ofLp a - y.ofLp a) / ρ ≤ 1 :=
        (div_le_iff₀ hρ).2 (by linarith [(abs_le.1 (hbd a)).2])
      simp only [f, ψ, Pi.one_apply]; linarith
  have hf_cont : ContinuousOn f (Icc (0 : Fin dim → ℝ) 1) :=
    hψ_cont.comp_continuousOn
      ((hφ_cont.continuousOn.sub (hg.comp hφ_cont.continuousOn hφ_maps)).add continuousOn_const)
  obtain ⟨t, ht, hfix⟩ := Cslib.Brouwer.exists_isFixedPt_cube hf_maps hf_cont
  refine ⟨φ t, hφ_maps ht, ?_⟩
  have hEq : φ t = φ t - g (φ t) + w := (congrArg φ hfix.symm).trans (hφψ _)
  ext a
  have ha : (φ t).ofLp a = (φ t).ofLp a - (g (φ t)).ofLp a + w.ofLp a :=
    congrArg (fun u : EuclideanSpace ℝ (Fin dim) => u.ofLp a) hEq
  linarith

/-- **Brouwer perturbation covering lemma (explicit ball form)**: if `g` is continuous on
`Metric.closedBall y r` (`r > 0`) and `‖g z - z‖ ≤ r / (2 * √(max dim 1))` there, then
`Metric.closedBall y (r / (2 * √(max dim 1))) ⊆ g '' Metric.closedBall y r`. -/
theorem exists_mem_image_of_norm_sub_le {dim : ℕ} {y : EuclideanSpace ℝ (Fin dim)} {r : ℝ}
    (hr : 0 < r) {g : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (hg : ContinuousOn g (Metric.closedBall y r))
    (hclose : ∀ z ∈ Metric.closedBall y r,
      ‖g z - z‖ ≤ r / (2 * Real.sqrt (max dim 1 : ℕ))) :
    Metric.closedBall y (r / (2 * Real.sqrt (max dim 1 : ℕ))) ⊆ g '' Metric.closedBall y r := by
  have hm_pos : (0 : ℝ) < ((max dim 1 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right dim 1)
  have hs_pos : 0 < Real.sqrt (max dim 1 : ℕ) := Real.sqrt_pos.2 hm_pos
  set ρ : ℝ := r / Real.sqrt (max dim 1 : ℕ)
  have hρ_pos : 0 < ρ := div_pos hr hs_pos
  have hρ_half : ρ / 2 = r / (2 * Real.sqrt (max dim 1 : ℕ)) := by dsimp [ρ]; rw [div_div, mul_comm]
  have hbox_sub : coordBox y ρ ⊆ Metric.closedBall y r :=
    (coordBox_subset_closedBall y hρ_pos.le).trans (by
      rw [show Real.sqrt (max dim 1 : ℕ) * ρ = r by dsimp [ρ]; exact mul_div_cancel₀ r hs_pos.ne'])
  have hcov := coordBox_subset_image_of_norm_sub_le hρ_pos (hg.mono hbox_sub) fun z hz a =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (g z - z) a).trans
      ((hclose z (hbox_sub hz)).trans_eq hρ_half.symm)
  exact (closedBall_subset_coordBox y _).trans ((hρ_half ▸ hcov).trans (Set.image_mono hbox_sub))

/-- **Brouwer perturbation covering lemma (existential ball form)**: for any `y` and `r > 0`,
there exists `δ > 0` such that every continuous map on `Metric.closedBall y r` moving points by
at most `δ` covers `Metric.ball y δ`. -/
theorem exists_ball_subset_image_of_norm_sub_le {dim : ℕ} (y : EuclideanSpace ℝ (Fin dim)) {r : ℝ}
    (hr : 0 < r) :
    ∃ δ > 0, ∀ g : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim),
      ContinuousOn g (Metric.closedBall y r) →
      (∀ z ∈ Metric.closedBall y r, ‖g z - z‖ ≤ δ) →
      Metric.ball y δ ⊆ g '' Metric.closedBall y r := by
  have hm_pos : (0 : ℝ) < ((max dim 1 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right dim 1)
  exact ⟨_, div_pos hr (mul_pos two_pos (Real.sqrt_pos.2 hm_pos)), fun _ hg hclose =>
    Metric.ball_subset_closedBall.trans (exists_mem_image_of_norm_sub_le hr hg hclose)⟩

end BrouwerCovering

/-! ### 2. Equivariant Compact Convex Polytope Neighborhoods -/

section EquivariantPolytopeNhds

/-- Every closed coordinate box `coordBox y ε` (`ε ≥ 0`) is a compact convex polytope. -/
theorem isPolytope_coordBox {dim : ℕ} (y : EuclideanSpace ℝ (Fin dim)) {ε : ℝ} (hε : 0 ≤ ε) :
    Cslib.Polyhedra.IsPolytope (coordBox y ε) := by
  rw [Cslib.Polyhedra.isPolytope_iff_isHPolytope]
  refine ⟨Metric.isBounded_closedBall.subset (coordBox_subset_closedBall y hε), ?_⟩
  let ℓpos : Fin dim → (EuclideanSpace ℝ (Fin dim) →ᵃ[ℝ] ℝ) := fun a =>
    (EuclideanSpace.proj a).toLinearMap.toAffineMap - AffineMap.const ℝ _ (y.ofLp a + ε)
  let ℓneg : Fin dim → (EuclideanSpace ℝ (Fin dim) →ᵃ[ℝ] ℝ) := fun a =>
    (-(EuclideanSpace.proj a).toLinearMap).toAffineMap + AffineMap.const ℝ _ (y.ofLp a - ε)
  have hpos : ∀ a z, ℓpos a z = z.ofLp a - (y.ofLp a + ε) := fun _ _ => rfl
  have hneg : ∀ a z, ℓneg a z = -(z.ofLp a) + (y.ofLp a - ε) := fun _ _ => rfl
  refine ⟨Set.range ℓpos ∪ Set.range ℓneg,
    (Set.finite_range ℓpos).union (Set.finite_range ℓneg), ?_⟩
  ext z
  simp only [mem_coordBox_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range,
    or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff, hpos, hneg]
  exact ⟨fun h => ⟨fun a => by linarith [(abs_le.1 (h a)).2],
      fun a => by linarith [(abs_le.1 (h a)).1]⟩,
    fun ⟨h1, h2⟩ a => abs_le.2 ⟨by linarith [h2 a], by linarith [h1 a]⟩⟩

private theorem isPolytope_biInter_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {P : ι → Set E}
    (hP : ∀ i ∈ s, Cslib.Polyhedra.IsPolytope (P i)) :
    Cslib.Polyhedra.IsPolytope (⋂ i ∈ s, P i) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' _ ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'ne
    · simpa using hP a (Finset.mem_insert_self a ∅)
    · rw [Finset.set_biInter_insert]
      exact (hP a (Finset.mem_insert_self a s')).inter
        (ih hs'ne fun i hi => hP i (Finset.mem_insert_of_mem hi))

/-- Scalar multiplication preserves compact convex polytopes. -/
theorem isPolytope_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Cslib.Polyhedra.IsPolytope P) (c : ℝ) :
    Cslib.Polyhedra.IsPolytope (c • P) := by
  have hEq : c • P = (c • LinearMap.id (R := ℝ) (M := E)).toAffineMap '' P := by
    ext x; simp [Set.mem_smul_set]
  exact hEq ▸ hP.image _

/-- Scaling an `H`-invariant set preserves `H`-invariance under linear maps. -/
theorem image_smul_eq_smul_of_invariant {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : H → (E ≃ₗᵢ[ℝ] E)) {Q : Set E} (hQ : ∀ h : H, ρ h '' Q = Q) (c : ℝ) (h : H) :
    ρ h '' (c • Q) = c • Q := by
  ext x; simp only [Set.mem_image, Set.mem_smul_set]; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨ρ h y, hQ h ▸ ⟨y, hy, rfl⟩, ((ρ h).map_smul c y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (hQ h).symm ▸ hy
    exact ⟨c • z, ⟨z, hz, rfl⟩, (ρ h).map_smul c z⟩

/-- If `Q` is convex and `0 ∈ interior Q`, then `c • Q ⊆ interior Q` for every `0 < c < 1`. -/
theorem smul_subset_interior_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hQ : Convex ℝ Q) (h0 : (0 : E) ∈ interior Q) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    c • Q ⊆ interior Q := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  rintro _ ⟨x, hxQ, rfl⟩
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  refine interior_maximal (s := Q) (t := Metric.ball (c • x) ((1 - c) * δ)) (fun z hz => ?_)
    Metric.isOpen_ball (Metric.mem_ball_self (mul_pos h1c hδ))
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let y : E := (1 - c)⁻¹ • (z - c • x)
  have hy_ball : y ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1c.le)]
    exact (mul_lt_mul_of_pos_left hz (inv_pos.2 h1c)).trans_eq (inv_mul_cancel_left₀ h1c.ne' δ)
  have hcomb : c • x + (1 - c) • y = z := by
    dsimp [y]; rw [smul_smul, mul_inv_cancel₀ h1c.ne', one_smul, add_sub_cancel]
  exact hcomb ▸ hQ hxQ (interior_subset (hball hy_ball)) hc0.le h1c.le (add_sub_cancel c 1)

/-- Given a finite group `H` acting by linear isometries on `EuclideanSpace ℝ (Fin dim)` and
`r > 0`, there exists an `H`-invariant compact convex polytope `Q ⊆ Metric.ball 0 r` with
`0 ∈ interior Q`. -/
theorem exists_equivariant_polytope_nhds {dim : ℕ} {H : Type*} [Finite H] [Group H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {r : ℝ} (hr : 0 < r) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin dim)),
      Cslib.Polyhedra.IsPolytope Q ∧ Q ⊆ Metric.ball 0 r ∧
      (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q ∧ ∀ h : H, ρ h '' Q = Q := by
  let _ : Fintype H := Fintype.ofFinite H
  let s : ℝ := Real.sqrt (max dim 1 : ℕ)
  have hden_pos : 0 < 2 * s + 1 := by linarith [Real.sqrt_nonneg (max dim 1 : ℕ)]
  let ε : ℝ := r / (2 * s + 1)
  have hε_pos : 0 < ε := div_pos hr hden_pos
  let C : Set (EuclideanSpace ℝ (Fin dim)) := coordBox 0 ε
  let Q : Set (EuclideanSpace ℝ (Fin dim)) := ⋂ h : H, ρ h '' C
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · rw [show Q = ⋂ h ∈ (Finset.univ : Finset H), ρ h '' C by simp [Q]]
    exact isPolytope_biInter_finset ⟨1, Finset.mem_univ 1⟩ fun h _ =>
      (isPolytope_coordBox 0 hε_pos.le).image (ρ h).toLinearEquiv.toLinearMap.toAffineMap
  · intro z hz
    have hCmem : z ∈ C := by simpa [map_one] using Set.mem_iInter.1 hz 1
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := norm_sub_le_sqrt_max_mul_of_mem_coordBox hε_pos.le hCmem
    rw [sub_zero] at h1
    refine h1.trans_lt ?_
    dsimp [ε]; rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    nlinarith [Real.sqrt_nonneg (max dim 1 : ℕ)]
  · refine interior_maximal (t := Metric.ball 0 ε) (fun z hz => Set.mem_iInter.2 fun h => ?_)
      Metric.isOpen_ball (Metric.mem_ball_self hε_pos)
    refine ⟨(ρ h).symm z, closedBall_subset_coordBox 0 ε ?_, (ρ h).apply_symm_apply z⟩
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < ε).le
  · intro h; ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      refine Set.mem_iInter.2 fun g => ?_
      obtain ⟨y, hy, hyz⟩ := Set.mem_iInter.1 hz (h⁻¹ * g)
      refine ⟨y, hy, ?_⟩
      have hmul : ρ g y = ρ h (ρ (h⁻¹ * g) y) := by
        have := congrArg (fun f : _ ≃ₗᵢ[ℝ] _ => f y) (map_mul ρ h (h⁻¹ * g))
        rw [mul_inv_cancel_left] at this
        exact this
      rw [hmul, hyz]
    · intro hx
      refine ⟨(ρ h).symm x, Set.mem_iInter.2 fun g => ?_, (ρ h).apply_symm_apply x⟩
      obtain ⟨y, hy, hyx⟩ := Set.mem_iInter.1 hx (h * g)
      refine ⟨y, hy, (ρ h).injective ?_⟩
      rw [(ρ h).apply_symm_apply]
      have hmul : ρ h (ρ g y) = ρ (h * g) y :=
        (congrArg (fun f : _ ≃ₗᵢ[ℝ] _ => f y) (map_mul ρ h g)).symm
      rw [hmul, hyx]

end EquivariantPolytopeNhds

/-! ### 3. Equivariant Hyperplane-Sliced Polytopal Complex & Barycentric Subdivision -/

section EquivariantPolytopalComplex

open Cslib.Polyhedra

/-- Linear equivalences commute with taking extreme points. -/
theorem extremePoints_image_linearEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E ≃ₗ[ℝ] E) (P : Set E) :
    (L '' P).extremePoints ℝ = L '' P.extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := L.surjective y
  rw [L.injective.mem_set_image]
  simp only [mem_extremePoints, L.injective.mem_set_image]
  constructor
  · rintro ⟨hxP, h⟩
    refine ⟨hxP, fun u hu v hv ⟨a, b, ha, hb, hab, hc⟩ => ?_⟩
    have ⟨h1, h2⟩ := h (L u) ⟨u, hu, rfl⟩ (L v) ⟨v, hv, rfl⟩
      ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hc]⟩
    exact ⟨L.injective h1, L.injective h2⟩
  · rintro ⟨hxP, h⟩
    refine ⟨hxP, ?_⟩
    rintro _ ⟨u', hu', rfl⟩ _ ⟨v', hv', rfl⟩ ⟨a, b, ha, hb, hab, hc⟩
    have ⟨h1, h2⟩ := h u' hu' v' hv'
      ⟨a, b, ha, hb, hab, L.injective (by rw [map_add, map_smul, map_smul, hc])⟩
    exact ⟨congrArg L h1, congrArg L h2⟩

/-- Linear equivalences commute with `Cslib.Polyhedra.vertexCentroid` on nonempty polytopes. -/
theorem vertexCentroid_image_linearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] E) {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    vertexCentroid (L '' P) = L (vertexCentroid P) := by
  classical
  have hLP : IsPolytope (L '' P) := hP.image L.toLinearMap.toAffineMap
  rw [vertexCentroid_eq_centroid hLP, vertexCentroid_eq_centroid hP]
  have hfinEq : hLP.finite_extremePoints.toFinset = hP.finite_extremePoints.toFinset.image L := by
    ext y; simp [Set.Finite.mem_toFinset, extremePoints_image_linearEquiv L P]
  rw [hfinEq]
  set V := hP.finite_extremePoints.toFinset
  have hVne : V.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hE : P.extremePoints ℝ = ∅ := by
      ext x; simpa [V, hmt] using (Set.Finite.mem_toFinset hP.finite_extremePoints).symm
    obtain ⟨x, hx⟩ := hPne
    rw [hP.eq_convexHull_extremePoints, hE, convexHull_empty] at hx
    exact hx
  rw [Finset.centroid_def, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (hVne.image L)),
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hVne),
    Finset.sum_image (fun _ _ _ _ h => L.injective h), map_sum]
  exact Finset.sum_congr rfl fun v _ => by
    simp only [Finset.centroidWeights_apply, Finset.card_image_of_injective _ L.injective,
      id_eq, map_smul]

/-- Linear equivalences preserve and reflect polytope faces. -/
theorem isPolytopeFace_image_linearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃ₗ[ℝ] E) (P F : Set E) :
    IsPolytopeFace (L '' P) (L '' F) ↔ IsPolytopeFace P F := by
  constructor
  · rintro ⟨hExt, hConv⟩
    refine ⟨⟨fun _ hx => L.injective.mem_set_image.1 (hExt.subset ⟨_, hx, rfl⟩),
      fun u hu v hv x hx ⟨a, b, ha, hb, hab, hc⟩ => L.injective.mem_set_image.1
        (hExt.2 ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨x, hx, rfl⟩
          ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hc]⟩)⟩, ?_⟩
    have hEq : F = L.symm '' (L '' F) := by ext x; simp
    exact hEq ▸ hConv.linear_image L.symm.toLinearMap
  · rintro ⟨hExt, hConv⟩
    refine ⟨⟨Set.image_mono hExt.subset, ?_⟩, hConv.linear_image L.toLinearMap⟩
    rintro _ ⟨u', hu', rfl⟩ _ ⟨v', hv', rfl⟩ _ ⟨x', hx', rfl⟩ ⟨a, b, ha, hb, hab, hc⟩
    exact ⟨_, hExt.2 hu' hv' hx'
      ⟨a, b, ha, hb, hab, L.injective (by rw [map_add, map_smul, map_smul, hc])⟩, rfl⟩

/-- Splitting a polytopal complex by two hyperplanes commutes on the cell collection. -/
theorem splitComplex_comm_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : PolytopalComplex E) (ℓ₁ ℓ₂ : E →ᵃ[ℝ] ℝ) :
    ((C.splitComplex ℓ₁).splitComplex ℓ₂).cells =
      ((C.splitComplex ℓ₂).splitComplex ℓ₁).cells := by
  ext Q; simp only [PolytopalComplex.splitComplex, splitCells, Set.mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨P, hP, k₁, rfl, _⟩, k₂, rfl, ⟨x, ⟨hxP, hx1⟩, hx2⟩⟩
    exact ⟨P ∩ halfSpaceSet ℓ₂ k₂, ⟨P, hP, k₂, rfl, ⟨x, hxP, hx2⟩⟩, k₁,
      Set.inter_right_comm P _ _, ⟨x, ⟨hxP, hx1⟩, hx2⟩⟩
  · rintro ⟨_, ⟨P, hP, k₂, rfl, _⟩, k₁, rfl, ⟨x, ⟨hxP, hx2⟩, hx1⟩⟩
    exact ⟨P ∩ halfSpaceSet ℓ₁ k₁, ⟨P, hP, k₁, rfl, ⟨x, hxP, hx1⟩⟩, k₂,
      Set.inter_right_comm P _ _, ⟨x, ⟨hxP, hx2⟩, hx1⟩⟩

private lemma splitComplex_idem_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : PolytopalComplex E) (ℓ : E →ᵃ[ℝ] ℝ) :
    ((C.splitComplex ℓ).splitComplex ℓ).cells = (C.splitComplex ℓ).cells := by
  ext Q; simp only [PolytopalComplex.splitComplex, splitCells, Set.mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨P, hP, k₁, rfl, _⟩, k₂, rfl, hne⟩
    by_cases hk : k₁ = k₂
    · subst hk; exact ⟨P, hP, k₁, by rw [Set.inter_assoc, Set.inter_self], hne⟩
    · have hinter : halfSpaceSet ℓ k₁ ∩ halfSpaceSet ℓ k₂ = halfSpaceSet ℓ 2 := by
        ext x; fin_cases k₁ <;> fin_cases k₂ <;> simp only [halfSpaceSet, Set.mem_inter_iff,
          Set.mem_ofPred_eq] <;> (try exact absurd rfl hk) <;>
          exact ⟨fun ⟨a, b⟩ => by linarith, fun hx => ⟨by linarith, by linarith⟩⟩
      exact ⟨P, hP, 2, by rw [Set.inter_assoc, hinter], hne⟩
  · rintro ⟨P, hP, k, rfl, hne⟩
    exact ⟨P ∩ halfSpaceSet ℓ k, ⟨P, hP, k, rfl, hne⟩, k,
      by rw [Set.inter_assoc, Set.inter_self], hne⟩

private lemma splitList_cells_congr_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C₁ C₂ : PolytopalComplex E} (hC : C₁.cells = C₂.cells)
    (ls : List (E →ᵃ[ℝ] ℝ)) : (C₁.splitList ls).cells = (C₂.splitList ls).cells := by
  induction ls generalizing C₁ C₂ with
  | nil => exact hC
  | cons ℓ _ ih => exact ih (by ext Q; simp [PolytopalComplex.splitComplex, splitCells, hC])

private lemma splitList_cells_cons_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : PolytopalComplex E) (ℓ : E →ᵃ[ℝ] ℝ) (ls : List (E →ᵃ[ℝ] ℝ)) :
    ((C.splitComplex ℓ).splitList ls).cells = ((C.splitList ls).splitComplex ℓ).cells := by
  induction ls generalizing C with
  | nil => rfl
  | cons m ls ih =>
    exact (splitList_cells_congr_left (splitComplex_comm_cells C ℓ m) ls).trans
      (ih (C.splitComplex m))

private lemma splitList_cells_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : PolytopalComplex E) (ls₁ ls₂ : List (E →ᵃ[ℝ] ℝ)) :
    ((C.splitList ls₁).splitList ls₂).cells = ((C.splitList ls₂).splitList ls₁).cells := by
  induction ls₁ generalizing C with
  | nil => rfl
  | cons ℓ ls₁ ih =>
    exact (ih (C.splitComplex ℓ)).trans
      (splitList_cells_congr_left (splitList_cells_cons_comm C ℓ ls₂) ls₁)

private lemma splitList_cells_absorb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : PolytopalComplex E) {ls₁ ls₂ : List (E →ᵃ[ℝ] ℝ)}
    (hsub : ∀ ℓ ∈ ls₁, ℓ ∈ ls₂) :
    ((C.splitList ls₂).splitList ls₁).cells = (C.splitList ls₂).cells := by
  have hidem : ∀ (D : PolytopalComplex E) (ls : List (E →ᵃ[ℝ] ℝ)) {ℓ : E →ᵃ[ℝ] ℝ}, ℓ ∈ ls →
      ((D.splitList ls).splitComplex ℓ).cells = (D.splitList ls).cells := by
    intro D ls; induction ls generalizing D with
    | nil => intro _ h; simp at h
    | cons m ls ih =>
      intro ℓ hℓ
      rcases List.mem_cons.1 hℓ with rfl | hm
      · exact (splitList_cells_cons_comm (D.splitComplex ℓ) ℓ ls).symm.trans
          (splitList_cells_congr_left (splitComplex_idem_cells D ℓ) ls)
      · exact ih (D.splitComplex m) hm
  induction ls₁ generalizing C with
  | nil => rfl
  | cons ℓ ls₁ ih =>
    exact (splitList_cells_congr_left (hidem C ls₂ (hsub ℓ List.mem_cons_self)) ls₁).trans
      (ih C fun m hm => hsub m (List.mem_cons_of_mem _ hm))

/-- `splitList` depends on the hyperplane list only through its underlying set of functionals. -/
theorem splitList_cells_eq_of_mem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : PolytopalComplex E) {ls₁ ls₂ : List (E →ᵃ[ℝ] ℝ)}
    (h : ∀ ℓ, ℓ ∈ ls₁ ↔ ℓ ∈ ls₂) :
    (C.splitList ls₁).cells = (C.splitList ls₂).cells :=
  (splitList_cells_absorb C fun ℓ hℓ => (h ℓ).2 hℓ).symm.trans
    ((splitList_cells_comm C ls₁ ls₂).trans (splitList_cells_absorb C fun ℓ hℓ => (h ℓ).1 hℓ))

private lemma ofPolytope_cells_image_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] E) {P : Set E} (hP : IsPolytope P) :
    (PolytopalComplex.ofPolytope (hP.image L.toLinearMap.toAffineMap)).cells =
      (L '' ·) '' (PolytopalComplex.ofPolytope hP).cells := by
  ext Q; simp only [PolytopalComplex.ofPolytope, Set.mem_ofPred_eq, Set.mem_image]; constructor
  · rintro ⟨hPF, hQne⟩
    refine ⟨L.symm '' Q, ⟨?_, hQne.image L.symm⟩, by ext x; simp⟩
    have hQeq : L '' (L.symm '' Q) = Q := by ext x; simp
    exact (isPolytopeFace_image_linearEquiv L P (L.symm '' Q)).1 (hQeq.symm ▸ hPF)
  · rintro ⟨F, ⟨hPF, hFne⟩, rfl⟩
    exact ⟨(isPolytopeFace_image_linearEquiv L P F).2 hPF, hFne.image L⟩

private lemma splitList_cells_image_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] E) {C D : PolytopalComplex E}
    (hCD : D.cells = (L '' ·) '' C.cells) (ls : List (E →ᵃ[ℝ] ℝ)) :
    (D.splitList (ls.map fun ℓ => ℓ.comp L.symm.toLinearMap.toAffineMap)).cells =
      (L '' ·) '' (C.splitList ls).cells := by
  have himg : ∀ (P : Set E) (ℓ : E →ᵃ[ℝ] ℝ) (k : Fin 3),
      L '' (P ∩ halfSpaceSet ℓ k) =
        (L '' P) ∩ halfSpaceSet (ℓ.comp L.symm.toLinearMap.toAffineMap) k := by
    intro P ℓ k; ext y; obtain ⟨x, rfl⟩ := L.surjective y
    simp only [Set.mem_image, Set.mem_inter_iff, L.injective.eq_iff, exists_eq_right]
    refine and_congr Iff.rfl ?_; fin_cases k <;> simp [halfSpaceSet]
  induction ls generalizing C D with
  | nil => exact hCD
  | cons ℓ ls ih =>
    refine ih ?_; ext Q
    simp only [PolytopalComplex.splitComplex, splitCells, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, hP', k, rfl, hne⟩
      rcases hCD ▸ hP' with ⟨P, hP, rfl⟩
      rw [← himg P ℓ k] at hne ⊢
      exact ⟨P ∩ halfSpaceSet ℓ k, ⟨P, hP, k, rfl, hne.of_image⟩, rfl⟩
    · rintro ⟨_, ⟨P, hP, k, rfl, hne⟩, rfl⟩
      rw [himg P ℓ k]
      exact ⟨L '' P, hCD ▸ ⟨P, hP, rfl⟩, k, rfl, himg P ℓ k ▸ hne.image L⟩

/-- If a hyperplane list `ls` is invariant under precomposition by an `H`-action, then the union
of the sliced cell families `((ofPolytope P).splitList ls).cells` over an `H`-invariant family
`ℱ` of polytopes is `H`-invariant. -/
theorem splitList_image_linearEquiv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group H] (ρ : H →* (E ≃ₗᵢ[ℝ] E))
    {ℱ : Set (Set E)} (hpoly : ∀ P ∈ ℱ, IsPolytope P)
    (hH : ∀ h : H, ∀ P ∈ ℱ, ρ h '' P ∈ ℱ)
    {ls : List (E →ᵃ[ℝ] ℝ)}
    (hls : ∀ h : H, ∀ ℓ ∈ ls, ℓ.comp (ρ h).toLinearEquiv.toLinearMap.toAffineMap ∈ ls)
    (h : H) {R : Set E}
    (hR : R ∈ ⋃ P ∈ ℱ, ⋃ (hP : P ∈ ℱ),
      ((PolytopalComplex.ofPolytope (hpoly P hP)).splitList ls).cells) :
    ρ h '' R ∈ ⋃ P ∈ ℱ, ⋃ (hP : P ∈ ℱ),
      ((PolytopalComplex.ofPolytope (hpoly P hP)).splitList ls).cells := by
  simp only [Set.mem_iUnion, exists_prop] at hR ⊢
  rcases hR with ⟨P, hP, _, hRcell⟩
  let L : E ≃ₗ[ℝ] E := (ρ h).toLinearEquiv
  have hLsymm : L.symm = (ρ h⁻¹).toLinearEquiv := by
    ext x; exact L.injective (by simp [L])
  have hP' : ρ h '' P ∈ ℱ := hH h P hP
  refine ⟨ρ h '' P, hP', hP', ?_⟩
  have hmem_iff : ∀ m, m ∈ ls.map (fun ℓ => ℓ.comp L.symm.toLinearMap.toAffineMap) ↔ m ∈ ls := by
    intro m; simp only [List.mem_map]
    exact ⟨fun ⟨ℓ, hℓ, hEq⟩ => hEq ▸ hLsymm ▸ hls h⁻¹ ℓ hℓ,
      fun hm => ⟨m.comp (ρ h).toLinearEquiv.toLinearMap.toAffineMap, hls h m hm, by
        ext x; simp [L]⟩⟩
  have hof : (PolytopalComplex.ofPolytope (hpoly (ρ h '' P) hP')).cells =
      (L '' ·) '' (PolytopalComplex.ofPolytope (hpoly P hP)).cells :=
    ofPolytope_cells_image_linearEquiv L (hpoly P hP)
  rw [← splitList_cells_eq_of_mem_iff (PolytopalComplex.ofPolytope (hpoly (ρ h '' P) hP')) hmem_iff,
    splitList_cells_image_linearEquiv L hof ls]
  exact ⟨R, hRcell, rfl⟩

private lemma set_eq_of_subset_image_finite_order {H E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite H] [Group H]
    (ρ : H →* (E ≃ₗᵢ[ℝ] E)) (h : H) {R : Set E} (hsub : R ⊆ ρ h '' R) :
    ρ h '' R = R := by
  have hpow : ∀ n : ℕ, R ⊆ ρ (h ^ n) '' R := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hyx⟩ := ih hx; obtain ⟨z, hz, hzy⟩ := hsub hy
      refine ⟨z, hz, ?_⟩
      have hmul : ρ (h ^ (n + 1)) z = ρ (h ^ n) (ρ h z) := by
        rw [pow_succ]; exact congrArg (fun f : _ ≃ₗᵢ[ℝ] _ => f z) (map_mul ρ (h ^ n) h)
      rw [hmul, hzy, hyx]
  refine Set.Subset.antisymm (fun _ hx => ?_) hsub
  rcases hx with ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hpow (orderOf h - 1) hy
  have hEq : ρ h y = z := by
    rw [← hzy]
    have h1 : ρ h (ρ (h ^ (orderOf h - 1)) z) = ρ (h * h ^ (orderOf h - 1)) z :=
      (congrArg (fun f : _ ≃ₗᵢ[ℝ] _ => f z) (map_mul ρ h (h ^ (orderOf h - 1)))).symm
    rw [h1, ← pow_succ', Nat.sub_add_cancel (orderOf_pos h), pow_orderOf_eq_one, map_one]
    rfl
  rwa [hEq]

private noncomputable def wallFunc {dim : ℕ} {H : Type*} [Group H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (h : H) (a : Fin dim) : EuclideanSpace ℝ (Fin dim) →ᵃ[ℝ] ℝ :=
  ((EuclideanSpace.proj a).toLinearMap.comp (ρ h).toLinearMap -
    (EuclideanSpace.proj a).toLinearMap).toAffineMap

private lemma eq_of_wallFunc_signs {dim : ℕ} {H : Type*} [Group H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {R : Set (EuclideanSpace ℝ (Fin dim))} (hR : IsPolytope R) (hRne : R.Nonempty) (h : H)
    (hsigns : ∀ a : Fin dim,
      (∀ x ∈ R, wallFunc ρ h a x ≤ 0) ∨ (∀ x ∈ R, 0 ≤ wallFunc ρ h a x))
    (hfix : ρ h (vertexCentroid R) = vertexCentroid R) :
    ∀ x ∈ R, ρ h x = x := by
  intro x hx; ext a
  have h0 : wallFunc ρ h a (vertexCentroid R) = 0 := by
    change (ρ h (vertexCentroid R)).ofLp a - (vertexCentroid R).ofLp a = 0; simp [hfix]
  refine sub_eq_zero.1 ?_
  change wallFunc ρ h a x = 0
  rcases hsigns a with hle | hge
  · by_contra hne
    linarith [hR.apply_vertexCentroid_lt hRne hle hx ((hle x hx).lt_of_ne hne)]
  · by_contra hne
    have hlt := hR.apply_vertexCentroid_lt hRne (ℓ := -wallFunc ρ h a)
      (fun z hz => by simpa [FunLike.coe_neg] using hge z hz) hx
      (by simpa [FunLike.coe_neg] using (hge x hx).lt_of_ne' hne)
    simp only [FunLike.coe_neg, Pi.neg_apply, neg_lt_zero] at hlt; linarith

/-- **Equivariant hyperplane-sliced polytopal complex & isotropy-separated barycentric
subdivision**: given a finite group `H` acting by linear isometries on
`E := EuclideanSpace ℝ (Fin dim)` and a finite `H`-invariant family `ℱ` of compact convex
polytopes, constructs an `H`-invariant polytopal complex `C_H` covering `⋃ P ∈ ℱ, P` with the
isotropy wall property, such that its barycentric subdivision `T := C_H.barycentricSubdivision`
is finite, `H`-invariant, satisfies the Bredon condition, has simplex cardinalities `≤ dim + 1`,
and has constant isotropy on open simplices. -/
theorem exists_equivariant_polytopal_barycentricSubdivision {dim : ℕ} {H : Type*}
    [Finite H] [Group H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin dim)))} (hℱ : ℱ.Finite)
    (hpoly : ∀ P ∈ ℱ, IsPolytope P)
    (hH : ∀ h : H, ∀ P ∈ ℱ, ρ h '' P ∈ ℱ) :
    ∃ C_H : PolytopalComplex (EuclideanSpace ℝ (Fin dim)),
      C_H.space = ⋃ P ∈ ℱ, P ∧
      (∀ h : H, ∀ R ∈ C_H.cells, ρ h '' R ∈ C_H.cells) ∧
      (∀ R ∈ C_H.cells, ∃ P ∈ ℱ, R ⊆ P) ∧
      (∀ R ∈ C_H.cells, ∀ P ∈ ℱ, vertexCentroid R ∈ P → R ⊆ P) ∧
      (∀ h : H, ∀ R ∈ C_H.cells,
        ρ h (vertexCentroid R) = vertexCentroid R → ∀ x ∈ R, ρ h x = x) ∧
      let T := C_H.barycentricSubdivision
      T.space = ⋃ P ∈ ℱ, P ∧
      (∀ P ∈ ℱ, ∀ x ∈ P, ∃ s ∈ T.faces, (s : Set _) ⊆ P ∧ x ∈ convexHull ℝ (s : Set _)) ∧
      T.faces.Finite ∧ (∀ s ∈ T.faces, s.card ≤ dim + 1) ∧
      (∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces) ∧
      (∀ h : H, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v) ∧
      (∀ s ∈ T.faces, ∀ h : H, ∀ w : EuclideanSpace ℝ (Fin dim) → ℝ,
        (∀ v ∈ s, 0 < w v) → (∑ v ∈ s, w v = 1) →
        (ρ h (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • v ↔ ∀ v ∈ s, ρ h v = v)) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let E := EuclideanSpace ℝ (Fin dim)
  let L₀ : Finset (E →ᵃ[ℝ] ℝ) := allHyperplanes hℱ ∪
    (Finset.univ : Finset H).biUnion fun h =>
      (Finset.univ : Finset (Fin dim)).image fun a => wallFunc ρ h a
  let L_H : Finset (E →ᵃ[ℝ] ℝ) :=
    (Finset.univ : Finset H).biUnion fun g =>
      L₀.image fun ℓ => ℓ.comp (ρ g).toLinearEquiv.toLinearMap.toAffineMap
  have hL₀_sub : ∀ ℓ ∈ L₀, ℓ ∈ L_H := fun ℓ hℓ =>
    Finset.mem_biUnion.2 ⟨1, Finset.mem_univ 1, Finset.mem_image.2 ⟨ℓ, hℓ, by ext x; simp⟩⟩
  let ls_H : List (E →ᵃ[ℝ] ℝ) := L_H.toList
  have hls_inv : ∀ h : H, ∀ ℓ ∈ ls_H,
      ℓ.comp (ρ h).toLinearEquiv.toLinearMap.toAffineMap ∈ ls_H := by
    intro h ℓ hℓ
    obtain ⟨g, _, hℓg⟩ := Finset.mem_biUnion.1 (Finset.mem_toList.1 hℓ)
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hℓg
    exact Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨g * h, Finset.mem_univ _,
      Finset.mem_image.2 ⟨m, hm, by ext x; simp⟩⟩)
  let pieces : Set E → PolytopalComplex E := fun P =>
    if h : P ∈ ℱ then (PolytopalComplex.ofPolytope (hpoly P h)).splitList ls_H else
      PolytopalComplex.empty
  let C_H : PolytopalComplex E :=
    { cells := ⋃ P ∈ ℱ, (pieces P).cells
      finite_cells := hℱ.biUnion fun P _ => (pieces P).finite_cells
      isPolytope_of_mem := fun hQ =>
        let ⟨P, _, hQP⟩ := Set.mem_iUnion₂.1 hQ; (pieces P).isPolytope_of_mem hQP
      nonempty_of_mem := fun hQ =>
        let ⟨P, _, hQP⟩ := Set.mem_iUnion₂.1 hQ; (pieces P).nonempty_of_mem hQP
      face_mem := fun hQ hQF hFne =>
        let ⟨P, hP, hQP⟩ := Set.mem_iUnion₂.1 hQ
        Set.mem_biUnion hP ((pieces P).face_mem hQP hQF hFne)
      inter_face := by
        rintro Q₁ Q₂ hQ₁ hQ₂
        rcases Set.mem_iUnion₂.1 hQ₁ with ⟨P₁, hP₁, hQ₁P⟩
        rcases Set.mem_iUnion₂.1 hQ₂ with ⟨P₂, hP₂, hQ₂P⟩
        let M : Set (E →ᵃ[ℝ] ℝ) := (L_H : Set _) ∪ Neg.neg '' (L_H : Set _)
        have hQ₁p : Q₁ ∈ ((PolytopalComplex.ofPolytope (hpoly P₁ hP₁)).splitList ls_H).cells := by
          simpa only [pieces, dite_eq_left hP₁] using hQ₁P
        have hQ₂p : Q₂ ∈ ((PolytopalComplex.ofPolytope (hpoly P₂ hP₂)).splitList ls_H).cells := by
          simpa only [pieces, dite_eq_left hP₂] using hQ₂P
        have hrep : ∀ R ∈ (PolytopalComplex.ofPolytope (hpoly P₂ hP₂)).cells, IsHRepIn M R := by
          intro R hR
          have hHP : IsHPolytope P₂ := isPolytope_iff_isHPolytope.1 (hpoly P₂ hP₂)
          have hsub : hHP.2.choose ⊆ (L_H : Set _) := fun ℓ hℓ =>
            Finset.mem_coe.2 (hL₀_sub ℓ (Finset.mem_union_left _
              (mem_allHyperplanes_of_hPoly hℱ hP₂ hHP hℓ)))
          exact isHRepIn_mono (union_subset (hsub.trans Set.subset_union_left)
              ((image_mono hsub).trans Set.subset_union_right))
            (isHRepIn_ofPolytope hHP.2.choose_spec.1 hHP.2.choose_spec.2 (hpoly P₂ hP₂) hR.1 hR.2)
        refine inter_face_of_split_hRep ((pieces P₁).isPolytope_of_mem hQ₁P)
          (isHRepIn_mono (by
            rintro m (hm | ⟨ℓ, hℓ, rfl | rfl⟩)
            · exact hm
            · exact .inl (Finset.mem_coe.2 (Finset.mem_toList.1 hℓ))
            · exact .inr ⟨ℓ, Finset.mem_coe.2 (Finset.mem_toList.1 hℓ), rfl⟩)
            (isHRepIn_splitList hrep ls_H Q₂ hQ₂p)) ?_
        rintro m (hm | ⟨ℓ, hℓ, rfl⟩)
        · exact PolytopalComplex.splitList_signs _ ls_H
            (Finset.mem_toList.2 (Finset.mem_coe.1 hm)) hQ₁p
        · exact (PolytopalComplex.splitList_signs _ ls_H
            (Finset.mem_toList.2 (Finset.mem_coe.1 hℓ)) hQ₁p).symm.imp
              (fun h x hx => by simpa [FunLike.coe_neg] using h x hx)
              fun h x hx => by simpa [FunLike.coe_neg] using h x hx }
  have hmem_CH : ∀ {Q : Set E}, Q ∈ C_H.cells ↔
      ∃ P, ∃ hP : P ∈ ℱ,
        Q ∈ ((PolytopalComplex.ofPolytope (hpoly P hP)).splitList ls_H).cells := fun {Q} => by
    change Q ∈ ⋃ P ∈ ℱ, (pieces P).cells ↔ _
    simp only [Set.mem_iUnion₂, exists_prop]
    exact ⟨fun ⟨P, hP, hQP⟩ => ⟨P, hP, by simpa only [pieces, dite_eq_left hP] using hQP⟩,
      fun ⟨P, hP, hQP⟩ => ⟨P, hP, by simpa only [pieces, dite_eq_left hP] using hQP⟩⟩
  have hCH_space : C_H.space = ⋃ P ∈ ℱ, P := by
    ext x; simp only [PolytopalComplex.mem_space_iff, hmem_CH, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨_, ⟨P, hP, hQp⟩, hx⟩ =>
        let ⟨_, hFP, hQF⟩ := PolytopalComplex.splitList_subset _ _ hQp
        ⟨P, hP, hFP.1.subset (hQF hx)⟩, fun ⟨P, hP, hx⟩ => ?_⟩
    have hsp : x ∈ ((PolytopalComplex.ofPolytope (hpoly P hP)).splitList ls_H).space := by
      rwa [PolytopalComplex.space_splitList, PolytopalComplex.space_ofPolytope]
    obtain ⟨Q, hQ, hxQ⟩ := PolytopalComplex.mem_space_iff.1 hsp
    exact ⟨Q, ⟨P, hP, hQ⟩, hxQ⟩
  have hCH_inv : ∀ h : H, ∀ R ∈ C_H.cells, ρ h '' R ∈ C_H.cells := fun h R hR => by
    obtain ⟨P, hP, hRp⟩ := hmem_CH.1 hR
    have hImg := splitList_image_linearEquiv ρ hpoly hH hls_inv h
      (Set.mem_biUnion hP (Set.mem_iUnion.2 ⟨hP, hRp⟩))
    simp only [Set.mem_iUnion, exists_prop] at hImg
    rcases hImg with ⟨P', hP', _, hRp'⟩; exact hmem_CH.2 ⟨P', hP', hRp'⟩
  have hCH_sub : ∀ R ∈ C_H.cells, ∃ P ∈ ℱ, R ⊆ P := fun R hR =>
    let ⟨P, hP, hRp⟩ := hmem_CH.1 hR
    let ⟨_, hFP, hRF⟩ := PolytopalComplex.splitList_subset _ _ hRp
    ⟨P, hP, hRF.trans hFP.1.subset⟩
  have hCH_cent : ∀ R ∈ C_H.cells, ∀ P ∈ ℱ, vertexCentroid R ∈ P → R ⊆ P := fun R hR P hP hbP => by
    obtain ⟨_, _, hRp⟩ := hmem_CH.1 hR
    let hHP : IsHPolytope P := isPolytope_iff_isHPolytope.1 (hpoly P hP)
    exact split_subset_of_vertexCentroid_mem (C_H.isPolytope_of_mem hR) (C_H.nonempty_of_mem hR)
      hHP.2.choose_spec.2 (fun ℓ hℓ => PolytopalComplex.splitList_signs _ ls_H
        (Finset.mem_toList.2 (hL₀_sub ℓ (Finset.mem_union_left _
          (mem_allHyperplanes_of_hPoly hℱ hP hHP hℓ)))) hRp) hbP
  have hCH_wall : ∀ h : H, ∀ R ∈ C_H.cells,
      ρ h (vertexCentroid R) = vertexCentroid R → ∀ x ∈ R, ρ h x = x := fun h R hR hfix => by
    obtain ⟨_, _, hRp⟩ := hmem_CH.1 hR
    exact eq_of_wallFunc_signs ρ (C_H.isPolytope_of_mem hR) (C_H.nonempty_of_mem hR) h
      (fun a => PolytopalComplex.splitList_signs _ ls_H
        (Finset.mem_toList.2 (hL₀_sub _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨h, Finset.mem_univ h, Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩⟩)))) hRp) hfix
  let T := C_H.barycentricSubdivision
  have hT_card : ∀ s ∈ T.faces, s.card ≤ dim + 1 := fun s hs => by
    have hle := AffineIndependent.card_le_finrank_succ (T.indep hs)
    rw [Fintype.card_coe] at hle
    exact hle.trans (Nat.add_le_add_right
      ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ))) 1)
  have hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces := by
    rintro h s ⟨𝒞, h𝒞, rfl⟩
    refine ⟨𝒞.image (fun R => ρ h '' R), ⟨?_, h𝒞.2.1.image _, ?_⟩, ?_⟩
    · intro R' hR'
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hR') with ⟨R, hR𝒞, rfl⟩
      exact hCH_inv h R (h𝒞.1 hR𝒞)
    · intro A hA B hB hne
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hA) with ⟨R₁, hR₁, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hB) with ⟨R₂, hR₂, rfl⟩
      exact (h𝒞.2.2 hR₁ hR₂ fun hEq => hne (hEq ▸ rfl)).imp (Set.image_mono ·) (Set.image_mono ·)
    · ext v; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨R, hR𝒞, rfl⟩, rfl⟩
        exact ⟨ρ h '' R, ⟨R, hR𝒞, rfl⟩, vertexCentroid_image_linearEquiv (ρ h).toLinearEquiv
          (C_H.isPolytope_of_mem (h𝒞.1 hR𝒞)) (C_H.nonempty_of_mem (h𝒞.1 hR𝒞))⟩
      · rintro ⟨_, ⟨R, hR𝒞, rfl⟩, rfl⟩
        exact ⟨vertexCentroid R, ⟨R, hR𝒞, rfl⟩, (vertexCentroid_image_linearEquiv
          (ρ h).toLinearEquiv (C_H.isPolytope_of_mem (h𝒞.1 hR𝒞))
          (C_H.nonempty_of_mem (h𝒞.1 hR𝒞))).symm⟩
  have hT_bredon : ∀ h : H, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v := by
    rintro h s ⟨𝒞, h𝒞, rfl⟩ v hv hhv
    simp only [Finset.mem_image] at hv hhv
    rcases hv with ⟨R₁, hR₁, rfl⟩; rcases hhv with ⟨R₂, hR₂, hEq⟩
    have hEq' : vertexCentroid (ρ h '' R₁) = vertexCentroid R₂ := by
      change vertexCentroid ((ρ h).toLinearEquiv '' R₁) = vertexCentroid R₂
      rw [vertexCentroid_image_linearEquiv (ρ h).toLinearEquiv (C_H.isPolytope_of_mem (h𝒞.1 hR₁))
        (C_H.nonempty_of_mem (h𝒞.1 hR₁))]
      exact hEq.symm
    have hImgEq : ρ h '' R₁ = R₂ :=
      vertexCentroid_injOn_cells C_H (hCH_inv h R₁ (h𝒞.1 hR₁)) (h𝒞.1 hR₂) hEq'
    have hR₁R₂ : R₁ = R₂ := by
      by_cases hne : R₁ = R₂
      · exact hne
      · rcases h𝒞.2.2 hR₁ hR₂ hne with hsub | hsub
        · exact (set_eq_of_subset_image_finite_order ρ h (hImgEq ▸ hsub)).symm.trans hImgEq
        · have hsub' : R₁ ⊆ ρ h⁻¹ '' R₁ := fun x hx =>
            ⟨ρ h x, (hImgEq ▸ hsub) ⟨x, hx, rfl⟩, by simp⟩
          have hEqInv := set_eq_of_subset_image_finite_order ρ h⁻¹ hsub'
          have hEqPos : ρ h '' R₁ = R₁ := by
            calc
              ρ h '' R₁ = ρ h '' (ρ h⁻¹ '' R₁) := by rw [hEqInv]
              _ = R₁ := by
                ext x; constructor
                · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                  have : ρ h (ρ h⁻¹ y) = y := by simp
                  rwa [this]
                · intro hx; exact ⟨ρ h⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
          exact hEqPos.symm.trans hImgEq
    rw [← hEq, hR₁R₂]
  have hT_iso : ∀ s ∈ T.faces, ∀ h : H, ∀ w : E → ℝ,
      (∀ v ∈ s, 0 < w v) → (∑ v ∈ s, w v = 1) →
      (ρ h (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • v ↔ ∀ v ∈ s, ρ h v = v) := by
    intro s hs h w hwpos hw1
    refine ⟨fun hfix => ?_, fun hall => by
      rw [map_sum]; exact Finset.sum_congr rfl fun v hv => by rw [map_smul, hall v hv]⟩
    have hhs : s.image (ρ h) ∈ T.faces := hT_inv h s hs
    have hx_s : ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) :=
      Finset.mem_convexHull'.2 ⟨w, fun v hv => (hwpos v hv).le, hw1, rfl⟩
    have hx_hs : ∑ v ∈ s, w v • v ∈ convexHull ℝ ((s.image (ρ h) : Finset E) : Set E) := by
      rw [← hfix, map_sum]
      refine Finset.mem_convexHull'.2 ⟨fun u => w ((ρ h).symm u), fun u hu => ?_, ?_, ?_⟩
      · rcases Finset.mem_image.1 hu with ⟨v, hv, rfl⟩
        dsimp only; rw [(ρ h).symm_apply_apply]; exact (hwpos v hv).le
      · rw [Finset.sum_image (fun _ _ _ _ heq => (ρ h).injective heq)]
        simpa only [(ρ h).symm_apply_apply] using hw1
      · rw [Finset.sum_image (fun _ _ _ _ heq => (ρ h).injective heq)]
        exact Finset.sum_congr rfl fun v _ => by
          dsimp only; rw [(ρ h).symm_apply_apply, map_smul]
    obtain ⟨u, _, hu1, hux⟩ := Finset.mem_convexHull'.1
      (Finset.coe_inter s (s.image (ρ h)) ▸ T.inter_subset_convexHull hs hhs ⟨hx_s, hx_hs⟩)
    let t := s ∩ s.image (ρ h)
    let c : s → ℝ := fun v => w v.1
    let d : s → ℝ := fun v => if v.1 ∈ t then u v.1 else 0
    have hc1 : ∑ v : s, c v = 1 := (Finset.sum_coe_sort s w).trans hw1
    have hd1 : ∑ v : s, d v = 1 := by
      rw [Finset.sum_coe_sort s (fun v => if v ∈ t then u v else 0),
        ← Finset.sum_subset (s₁ := t) (s₂ := s) Finset.inter_subset_left
          fun _ _ hn => ite_eq_right hn]
      exact (Finset.sum_congr rfl fun _ hv => ite_eq_left hv).trans hu1
    have hcomb : Finset.univ.affineCombination ℝ ((↑) : s → E) c =
        Finset.univ.affineCombination ℝ ((↑) : s → E) d := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hc1,
        Finset.affineCombination_eq_linear_combination _ _ _ hd1,
        Finset.sum_coe_sort s (fun v => w v • v),
        Finset.sum_coe_sort s (fun v => (if v ∈ t then u v else 0) • v), ← hux]
      symm
      rw [← Finset.sum_subset (s₁ := t) (s₂ := s) Finset.inter_subset_left
        fun _ _ hn => by simp [hn]]
      exact Finset.sum_congr rfl fun _ hv => by rw [ite_eq_left (show _ ∈ t from hv)]
    have hcd := (T.indep hs).injOn_affineCombination_fintypeAffineCoords
      (mem_fintypeAffineCoords_iff_sum.2 hc1) (mem_fintypeAffineCoords_iff_sum.2 hd1) hcomb
    have hs_sub : s ⊆ s.image (ρ h) := fun v hv => by
      by_contra hnot
      have h1 := congrFun hcd ⟨v, hv⟩
      dsimp [c, d] at h1
      rw [ite_eq_right (fun hm => hnot (Finset.mem_inter.1 hm).2)] at h1
      linarith [hwpos v hv]
    have hs_eq : s.image (ρ h) = s :=
      (Finset.eq_of_subset_of_card_le hs_sub
        (by rw [Finset.card_image_of_injective s (ρ h).injective])).symm
    exact fun v hv => hT_bredon h s hs v hv (hs_eq ▸ Finset.mem_image_of_mem (ρ h) hv)
  have hT_cover : ∀ P ∈ ℱ, ∀ x ∈ P,
      ∃ s ∈ T.faces, (s : Set E) ⊆ P ∧ x ∈ convexHull ℝ (s : Set E) := by
    intro P hP x hx
    let C_P := (PolytopalComplex.ofPolytope (hpoly P hP)).splitList ls_H
    have hx_sp : x ∈ C_P.barycentricSubdivision.space := by
      rw [C_P.barycentricSubdivision_space, PolytopalComplex.space_splitList,
        PolytopalComplex.space_ofPolytope]
      exact hx
    obtain ⟨s, ⟨𝒞, h𝒞, hs⟩, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx_sp
    refine ⟨s, ⟨𝒞, ⟨fun R hR => hmem_CH.2 ⟨P, hP, h𝒞.1 hR⟩, h𝒞.2⟩, hs⟩, ?_, hxs⟩
    intro v hv
    have hv' : v ∈ vertexCentroid '' (𝒞 : Set (Set E)) := by simpa [hs] using hv
    rcases hv' with ⟨R, hR, rfl⟩
    obtain ⟨_, hFP, hRF⟩ := PolytopalComplex.splitList_subset _ _ (h𝒞.1 hR)
    exact hFP.1.subset (hRF (vertexCentroid_mem (C_P.isPolytope_of_mem (h𝒞.1 hR))
      (C_P.nonempty_of_mem (h𝒞.1 hR))))
  exact ⟨C_H, hCH_space, hCH_inv, hCH_sub, hCH_cent, hCH_wall,
    C_H.barycentricSubdivision_space.trans hCH_space, hT_cover,
    C_H.barycentricSubdivision_faces_finite, hT_card, hT_inv, hT_bredon, hT_iso⟩

end EquivariantPolytopalComplex

end PaperLib.Geometry.Orbifold
