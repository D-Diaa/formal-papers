module

public import PaperLib.Geometry.Orbifold.Chart
public import PaperLib.Geometry.Orbifold.Triangulation.BredonQuotient
public import PaperLib.Geometry.Orbifold.Triangulation.CenteredAtlas
public import PaperLib.Geometry.Orbifold.Triangulation.PolytopalSubdivision
public import PaperLib.Geometry.Orbifold.Triangulation.SubdivisionExtension

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Geometry.Manifold.SmoothTriangulation.Secant
import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion

/-!
# Orbifold Triangulation: Zero-Dimensional Case, Brouwer Coverage, and Affine Gluing

This module collects the self-contained geometric building blocks used in the chart-by-chart
inductive triangulation of compact Hausdorff effective smooth orbifolds:

1. **Zero-dimensional triangulation**: a compact Hausdorff `0`-dimensional orbifold is finite and
   discrete, hence triangulated by the `0`-dimensional complex of singletons.
2. **Concentric polytope separation**: nested positive dilates `a • Q ⊆ interior (b • Q)` of a
   `0`-centered compact convex polytope have uniform positive Euclidean separation and preserve
   polytopality, compactness, and orthogonal group invariance.
3. **Single-chart Brouwer perturbation coverage**: any compact subset `K` of the interior of the
   image of a continuous injective map `g : X → EuclideanSpace ℝ (Fin dim)` on a compact space `X`
   remains covered by `Set.range g'` for every sufficiently small uniform perturbation `g'` of `g`.
4. **Affine simplex lifts and star-derivative injectivity**: injective affine lifts into an
   orbifold chart are automatically `C^∞` simplex immersions and satisfy the `TauCeti`
   star-immersion ray-derivative injectivity condition across shared points.
5. **Bredon quotient chart map**: descending an `H`-invariant geometric simplicial complex
   `T.space ⊆ C.chartSet` (satisfying the Bredon and constant open-simplex isotropy conditions)
   to `Q_T = sd(T) / H → B` produces a continuous, injective map whose simplices lift affinely
   with constant open-simplex isotropy into `C.chartSet`.

## References

* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293, Proposition 1.2.1, doi:10.1016/s0019-3577(99)80021-4.
* J. R. Munkres, *Elementary Differential Topology*, Annals of Mathematics Studies **54**,
  Princeton University Press, 1966.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics
  **46**, Academic Press, 1972.
-/

public section

namespace PaperLib.Geometry.Orbifold

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike Set
open scoped Pointwise Manifold ContDiff

universe u v w

/-! ### 1. Zero-Dimensional Orbifold Triangulation -/

section DimZero

/-- Every compact Hausdorff `0`-dimensional orbifold covered by orbifold charts admits a finite
`0`-dimensional triangulation. -/
theorem exists_triangulation_of_compact_orbifold_dim_zero
    {B : Type u} [TopologicalSpace B] [CompactSpace B] {Index : Type w}
    (charts : Index → OrbifoldChart.{u, v} B 0)
    (cover : ⋃ i : Index, (charts i).targetSet = Set.univ) :
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (K : AbstractSimplicialComplex V),
      (∀ σ ∈ K, σ.card ≤ 0 + 1) ∧ Nonempty (K.Realization ≃ₜ B) := by
  classical
  have hdisc : DiscreteTopology B := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro b
    have hb : b ∈ ⋃ i : Index, (charts i).targetSet := cover.symm ▸ Set.mem_univ b
    obtain ⟨i, hbi⟩ := Set.mem_iUnion.1 hb
    have hsub : (charts i).targetSet.Subsingleton := by
      intro x hx y hy
      obtain ⟨zx, hzx⟩ := (charts i).range_proj.symm ▸ hx
      obtain ⟨zy, hzy⟩ := (charts i).range_proj.symm ▸ hy
      have hzeq : zx = zy := Subtype.ext (Subsingleton.elim zx.1 zy.1)
      rw [← hzx, ← hzy, hzeq]
    have hEq : ({b} : Set B) = (charts i).targetSet :=
      Set.Subset.antisymm (Set.singleton_subset_iff.2 hbi) fun x hx ↦ hsub hx hbi
    rw [hEq]
    exact (charts i).isOpen_targetSet
  let _ : Finite (Set.univ : Set B) := isCompact_univ.finite_of_discrete.to_subtype
  have hfin : Finite B := Finite.of_equiv (Set.univ : Set B) (Equiv.Set.univ B)
  let _ : Fintype B := Fintype.ofFinite B
  let K : AbstractSimplicialComplex B :=
    { faces := {σ : Finset B | σ.card = 1}
      isRelLowerSet_faces := by
        intro σ hσ
        have hσ' : σ.card = 1 := hσ
        refine ⟨Finset.card_pos.1 (by omega), fun τ hτσ hτne ↦ ?_⟩
        have hle : τ.card ≤ 1 := (Finset.card_le_card hτσ).trans hσ'.le
        have hpos : 0 < τ.card := hτne.card_pos
        change τ.card = 1; omega
      singleton_mem := fun b ↦ Finset.card_singleton b }
  have hKdim : ∀ σ ∈ K, σ.card ≤ 0 + 1 := fun σ hσ ↦ le_of_eq hσ
  let toB : K.Realization → B := fun x ↦
    (Finset.card_eq_one.1 (AbstractSimplicialComplex.support_mem K x)).choose
  have htoB_spec : ∀ x : K.Realization, x.1.support = {toB x} := fun x ↦
    (Finset.card_eq_one.1 (AbstractSimplicialComplex.support_mem K x)).choose_spec
  have htoB_vertex : ∀ b : B, toB (AbstractSimplicialComplex.vertex K b) = b := fun b ↦ by
    have hs := htoB_spec (AbstractSimplicialComplex.vertex K b)
    have hv : (AbstractSimplicialComplex.vertex K b).1.support = {b} := by
      rw [AbstractSimplicialComplex.vertex_val]; exact Finsupp.support_single (a := b) one_ne_zero
    exact Finset.singleton_injective (hs.symm.trans hv)
  have hvertex_toB : ∀ x : K.Realization, AbstractSimplicialComplex.vertex K (toB x) = x := by
    intro x
    have hsum : x.1 (toB x) = 1 := by
      have h1 := AbstractSimplicialComplex.Realization.sum_eq_one K x
      rw [Finsupp.sum, htoB_spec x, Finset.sum_singleton] at h1
      exact h1
    exact ((AbstractSimplicialComplex.Realization.eq_vertex_iff K x (toB x)).2 hsum).symm
  have hv_cont : Continuous (AbstractSimplicialComplex.vertex K) := continuous_of_discreteTopology
  have hv_bij : Function.Bijective (AbstractSimplicialComplex.vertex K) :=
    ⟨fun b₁ b₂ h ↦ by simpa [htoB_vertex] using congrArg toB h,
     fun x ↦ ⟨toB x, hvertex_toB x⟩⟩
  let e : B ≃ₜ K.Realization :=
    hv_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hv_bij)
  exact ⟨B, inferInstance, inferInstance, K, hKdim, ⟨e.symm⟩⟩

end DimZero

/-! ### 2. Concentric Polytope Geometry -/

section ConcentricPolytopes

variable {dim : ℕ} {H : Type*} [Group H]

/-- A smaller positive dilate `a • Q` of a `0`-centered convex polytope `Q` sits inside the
interior of any strictly larger dilate `b • Q`. -/
theorem smul_polytope_subset_interior {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) (hQ0 : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a • Q ⊆ interior (b • Q) := by
  have hb : 0 < b := ha.trans hab
  have hsub : (a / b) • Q ⊆ interior Q :=
    smul_subset_interior_of_convex hQpoly.convex hQ0 (div_pos ha hb) ((div_lt_one hb).2 hab)
  have himg : b • interior Q = interior (b • Q) :=
    (Homeomorph.smulOfNeZero b hb.ne').image_interior Q
  intro x hx
  rcases Set.mem_smul_set.1 hx with ⟨q, hq, rfl⟩
  have h1 : (a / b) • q ∈ interior Q := hsub ⟨q, hq, rfl⟩
  rw [← himg]
  refine ⟨(a / b) • q, h1, ?_⟩
  dsimp only
  rw [smul_smul, mul_div_cancel₀ a hb.ne']

/-- Uniform positive Euclidean separation between nested positive dilates `a • Q ⊆ interior (b • Q)`
of a `0`-centered compact convex polytope. -/
theorem exists_pos_ball_subset_interior_smul_polytope {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) (hQ0 : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ δ > 0, ∀ x ∈ a • Q, Metric.ball x δ ⊆ interior (b • Q) := by
  have hcomp : IsCompact (a • Q) := hQpoly.isCompact.image (continuous_const_smul a)
  have hsub : a • Q ⊆ interior (b • Q) := smul_polytope_subset_interior hQpoly hQ0 ha hab
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open isOpen_interior hsub
  exact ⟨δ, hδ, fun x hx y hy ↦ hthick (Metric.mem_thickening_iff.2 ⟨x, hx, by
    simpa [dist_comm] using hy⟩)⟩

/-- Positive dilates of a `G`-invariant set under linear isometries remain `G`-invariant, and so
do their interiors. -/
theorem image_smul_interior_invariant
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {Q : Set (EuclideanSpace ℝ (Fin dim))} (hQinv : ∀ g : H, ρ g '' Q = Q) (a : ℝ) (g : H) :
    ρ g '' (a • Q) = a • Q ∧ ρ g '' interior (a • Q) = interior (a • Q) := by
  have h1 : ρ g '' (a • Q) = a • Q := image_smul_eq_smul_of_invariant ρ hQinv a g
  refine ⟨h1, ?_⟩
  calc
    ρ g '' interior (a • Q) = interior (ρ g '' (a • Q)) :=
      (ρ g).toHomeomorph.image_interior (a • Q)
    _ = interior (a • Q) := by rw [h1]

/-- **Smooth `H`-invariant cutoff between concentric polytopes**: given `0 < a < b` and a finite
group `H` acting by linear isometries preserving a `0`-centered polytope `Q`, there exists a
`C^∞` `H`-invariant cutoff `χ : ℝ^dim → ℝ` with `0 ≤ χ ≤ 1`, `χ = 1` on `a • Q`, and `χ = 0`
outside `interior (b • Q)`. -/
theorem exists_invariant_smooth_cutoff [Finite H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) (hQ0 : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q)
    (hQinv : ∀ g : H, ρ g '' Q = Q) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ χ : EuclideanSpace ℝ (Fin dim) → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ g z, χ (ρ g z) = χ z) ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ a • Q, χ z = 1) ∧
      (∀ z, z ∉ interior (b • Q) → χ z = 0) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨δ, hδ, hball⟩ := exists_pos_ball_subset_interior_smul_polytope hQpoly hQ0 ha hab
  have hKcomp : IsCompact (a • Q) := hQpoly.isCompact.image (continuous_const_smul a)
  obtain ⟨s, hsK, hscov⟩ := hKcomp.elim_nhds_subcover (fun c ↦ Metric.ball c (δ / 2))
    (fun c _ ↦ Metric.ball_mem_nhds c (half_pos hδ))
  let φ : EuclideanSpace ℝ (Fin dim) → ContDiffBump (0 : EuclideanSpace ℝ (Fin dim)) :=
    fun _ ↦ ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let bump : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) → ℝ :=
    fun c z ↦ (φ c) (z - c)
  have hbump_diff : ∀ c, ContDiff ℝ ∞ (bump c) := fun c ↦
    (φ c).contDiff.comp (contDiff_id.sub contDiff_const)
  have hbump_01 : ∀ c z, 0 ≤ bump c z ∧ bump c z ≤ 1 := fun c z ↦
    ⟨(φ c).nonneg, (φ c).le_one⟩
  have hbump_one : ∀ c z, z ∈ Metric.ball c (δ / 2) → bump c z = 1 := fun c z hz ↦ by
    apply (φ c).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Metric.mem_ball.1 hz).le.trans (by simp [φ])
  have hbump_zero : ∀ c z, z ∉ Metric.ball c δ → bump c z = 0 := fun c z hz ↦ by
    apply (φ c).zero_of_le_dist
    rw [dist_zero_right]
    have hge : δ ≤ dist z c := not_lt.1 (by simpa [Metric.mem_ball] using hz)
    simpa [φ, dist_eq_norm] using hge
  let ψ : EuclideanSpace ℝ (Fin dim) → ℝ := fun z ↦ 1 - ∏ c ∈ s, (1 - bump c z)
  have hψ_diff : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub (contDiff_prod fun c _ ↦ contDiff_const.sub (hbump_diff c))
  have hψ_01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z ↦ by
    have hprod_nn : 0 ≤ ∏ c ∈ s, (1 - bump c z) :=
      Finset.prod_nonneg fun c _ ↦ sub_nonneg.2 (hbump_01 c z).2
    have hprod_le : ∀ t : Finset (EuclideanSpace ℝ (Fin dim)),
        ∏ c ∈ t, (1 - bump c z) ≤ 1 := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert c s' hc ih =>
        rw [Finset.prod_insert hc]
        have h1 : 0 ≤ 1 - bump c z := sub_nonneg.2 (hbump_01 c z).2
        have h2 : 1 - bump c z ≤ 1 := sub_le_self 1 (hbump_01 c z).1
        have h3 : 0 ≤ ∏ c' ∈ s', (1 - bump c' z) :=
          Finset.prod_nonneg fun c' _ ↦ sub_nonneg.2 (hbump_01 c' z).2
        nlinarith
    exact ⟨sub_nonneg.2 (hprod_le s), sub_le_self 1 hprod_nn⟩
  have hψ_one : ∀ z ∈ a • Q, ψ z = 1 := fun z hz ↦ by
    obtain ⟨c, hcs, hzc⟩ := Set.mem_iUnion₂.1 (hscov hz)
    have hzero : ∏ c' ∈ s, (1 - bump c' z) = 0 :=
      Finset.prod_eq_zero hcs (by rw [hbump_one c z hzc, sub_self])
    simp [ψ, hzero]
  have hψ_zero : ∀ z, z ∉ interior (b • Q) → ψ z = 0 := fun z hz ↦ by
    have hone : ∏ c ∈ s, (1 - bump c z) = 1 :=
      Finset.prod_eq_one fun c hc ↦ by
        have hnot : z ∉ Metric.ball c δ := fun hmem ↦ hz (hball c (hsK c hc) hmem)
        rw [hbump_zero c z hnot, sub_zero]
    simp [ψ, hone]
  let χ : EuclideanSpace ℝ (Fin dim) → ℝ :=
    fun z ↦ (Fintype.card H : ℝ)⁻¹ * ∑ g : H, ψ (ρ g z)
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (ContDiff.sum fun g _ ↦
      hψ_diff.comp (ρ g).toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
  · intro g z
    simp only [χ]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
    change ψ (ρ h (ρ g z)) = ψ (ρ (h * g) z)
    rw [map_mul]
    rfl
  · intro z
    have hnn : 0 ≤ ∑ g : H, ψ (ρ g z) := Finset.sum_nonneg fun g _ ↦ (hψ_01 _).1
    have hle : ∑ g : H, ψ (ρ g z) ≤ (Fintype.card H : ℝ) := by
      calc ∑ g : H, ψ (ρ g z) ≤ ∑ _g : H, (1 : ℝ) := Finset.sum_le_sum fun g _ ↦ (hψ_01 _).2
        _ = (Fintype.card H : ℝ) := by simp
    exact ⟨mul_nonneg (inv_nonneg.2 hcard_pos.le) hnn,
      (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hcard_pos.le)).trans_eq
        (inv_mul_cancel₀ hcard_pos.ne')⟩
  · intro z hz
    have hall : ∀ g : H, ψ (ρ g z) = 1 := fun g ↦
      hψ_one _ ((image_smul_interior_invariant ρ hQinv a g).1 ▸ ⟨z, hz, rfl⟩)
    simp only [χ, hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hcard_pos.ne']
  · intro z hz
    have hall : ∀ g : H, ψ (ρ g z) = 0 := fun g ↦ hψ_zero _ fun hmem ↦ by
      have hinv := (image_smul_interior_invariant ρ hQinv b g⁻¹).2
      have : z ∈ interior (b • Q) := by
        rw [← hinv]
        exact ⟨ρ g z, hmem, by simp⟩
      exact hz this
    simp [χ, hall]

end ConcentricPolytopes

/-! ### 3. Single-Chart Brouwer Perturbation Coverage -/

section BrouwerCoverage

/-- **Uniform Brouwer perturbation coverage**: let `X` be a compact topological space, let
`g : X → EuclideanSpace ℝ (Fin dim)` be continuous and injective, and let
`K ⊆ interior (Set.range g)` be compact. Then there exists `ε > 0` such that every continuous
perturbation `g'` satisfying `∀ x, ‖g' x - g x‖ ≤ ε` still satisfies `K ⊆ Set.range g'`. -/
theorem exists_pos_subset_range_of_norm_sub_le
    {dim : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {g : X → EuclideanSpace ℝ (Fin dim)} (hg : Continuous g) (hg_inj : Function.Injective g)
    {K : Set (EuclideanSpace ℝ (Fin dim))} (hKcomp : IsCompact K)
    (hKsub : K ⊆ interior (Set.range g)) :
    ∃ ε > 0, ∀ g' : X → EuclideanSpace ℝ (Fin dim), Continuous g' →
      (∀ x, ‖g' x - g x‖ ≤ ε) → K ⊆ Set.range g' := by
  classical
  obtain ⟨δ, hδ, hthick⟩ := hKcomp.exists_thickening_subset_open isOpen_interior hKsub
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let c : ℝ := Real.sqrt (max dim 1 : ℕ)
  have hc : 0 < c :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
  let ε : ℝ := r / (2 * c)
  have hε : 0 < ε := div_pos hr (mul_pos two_pos hc)
  let e : X ≃ₜ Set.range g :=
    (hg.subtype_mk (fun x ↦ ⟨x, rfl⟩)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun x ↦ ⟨g x, ⟨x, rfl⟩⟩)
        ⟨fun x₁ x₂ h ↦ hg_inj (congrArg Subtype.val h),
         fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
  refine ⟨ε, hε, fun g' hg' hclose y hyK ↦ ?_⟩
  have hball_sub : Metric.closedBall y r ⊆ Set.range g := fun z hz ↦
    interior_subset (hthick (Metric.mem_thickening_iff.2 ⟨y, hyK,
      lt_of_le_of_lt (Metric.mem_closedBall.1 hz) (half_lt_self hδ)⟩))
  let φ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := fun z ↦
    if hz : z ∈ Set.range g then g' (e.symm ⟨z, hz⟩) else z
  have hφ_cont : ContinuousOn φ (Metric.closedBall y r) := by
    have hcomp : Continuous (fun z : Metric.closedBall y r ↦
        g' (e.symm ⟨z.1, hball_sub z.2⟩)) :=
      hg'.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcomp.congr fun z ↦ ?_
    simp only [Set.domRestrict_apply, φ, hball_sub z.2, ↓reduceDIte]
  have hφ_close : ∀ z ∈ Metric.closedBall y r,
      ‖φ z - z‖ ≤ r / (2 * Real.sqrt (max dim 1 : ℕ)) := fun z hz ↦ by
    have hzR : z ∈ Set.range g := hball_sub hz
    simp only [φ, hzR, ↓reduceDIte]
    have hge : g (e.symm ⟨z, hzR⟩) = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z, hzR⟩)
    calc
      ‖g' (e.symm ⟨z, hzR⟩) - z‖ = ‖g' (e.symm ⟨z, hzR⟩) - g (e.symm ⟨z, hzR⟩)‖ := by rw [hge]
      _ ≤ ε := hclose (e.symm ⟨z, hzR⟩)
  have hy_mem : y ∈ φ '' Metric.closedBall y r :=
    exists_mem_image_of_norm_sub_le hr hφ_cont hφ_close (Metric.mem_closedBall_self hε.le)
  rcases hy_mem with ⟨z, hz, hφz⟩
  have hzR : z ∈ Set.range g := hball_sub hz
  refine ⟨e.symm ⟨z, hzR⟩, ?_⟩
  simpa only [φ, hzR, ↓reduceDIte] using hφz

end BrouwerCoverage

/-! ### 4. Affine Simplex Lifts and Star-Immersion Derivative Injectivity -/

section AffineStarImmersion

variable {V : Type*} {B : Type u} [TopologicalSpace B] {dim : ℕ}

/-- An injective affine map `StandardSimplex σ → E` (`x ↦ ∑ v : σ, x.1 v • p v`) is a `C^∞`
simplex immersion. -/
theorem isSimplexImmersion_of_affine_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Finset V} (hσne : σ.Nonempty) (p : σ → E)
    (hinj : Function.Injective fun x : StandardSimplex σ ↦ ∑ a : σ, x.1 a • p a) :
    TauCeti.IsSimplexImmersion 𝓘(ℝ, E) ∞ (fun x : StandardSimplex σ ↦ ∑ a : σ, x.1 a • p a) := by
  classical
  let L : (σ → ℝ) →ₗ[ℝ] E :=
    { toFun := fun v ↦ ∑ a : σ, v a • p a
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  refine LinearMap.isSimplexImmersion L fun v hvsum hvL ↦ ?_
  by_contra hv0
  have hcard_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.2 hσne.card_pos
  let b : σ → ℝ := fun _ ↦ (σ.card : ℝ)⁻¹
  have hb_pos : ∀ a : σ, 0 < b a := fun _ ↦ inv_pos.2 hcard_pos
  have hM : 0 < ∑ a : σ, |v a| := by
    have ⟨a₀, ha₀⟩ : ∃ a : σ, v a ≠ 0 := Function.ne_iff.1 hv0
    exact Finset.sum_pos' (fun a _ ↦ abs_nonneg (v a))
      ⟨a₀, Finset.mem_univ a₀, abs_pos.2 ha₀⟩
  let t : ℝ := (σ.card : ℝ)⁻¹ / (∑ a : σ, |v a|)
  have ht_pos : 0 < t := div_pos (inv_pos.2 hcard_pos) hM
  have htv_le : ∀ a : σ, |t * v a| ≤ (σ.card : ℝ)⁻¹ := fun a ↦ by
    rw [abs_mul, abs_of_pos ht_pos]
    calc
      t * |v a| ≤ t * ∑ c : σ, |v c| :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun c _ ↦ abs_nonneg (v c)) (Finset.mem_univ a)) ht_pos.le
      _ = (σ.card : ℝ)⁻¹ := div_mul_cancel₀ _ hM.ne'
  let mkPt : (w : σ → ℝ) → (∀ a, 0 ≤ w a) → (∑ a, w a = 1) → StandardSimplex σ :=
    fun w hwnn hwsum ↦
      ⟨Finsupp.onFinset σ (fun u ↦ if h : u ∈ σ then w ⟨u, h⟩ else 0) (fun u hu ↦ by
        by_contra hnot; exact hu (dite_eq_right hnot)),
       by
        rw [Finset.coe_image, mem_standardSimplex_iff]
        refine ⟨fun u ↦ ?_, ?_, fun u hu ↦ ?_⟩
        · simp only [Finsupp.onFinset_apply]
          split_ifs with h
          · exact hwnn ⟨u, h⟩
          · exact le_rfl
        · rw [Finsupp.sum_of_support_subset _ (s := σ) (fun u hu ↦ by
            rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hu
            by_contra hnot; exact hu (dite_eq_right hnot)) _ (fun _ _ ↦ rfl)]
          simp only [Finsupp.onFinset_apply]
          rw [← Finset.sum_coe_sort σ (fun u ↦ if h : u ∈ σ then w ⟨u, h⟩ else 0)]
          convert hwsum using 2 with a; exact dite_eq_left a.2
        · rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hu
          by_contra hnot; exact hu (dite_eq_right hnot)⟩
  have hb_sum : ∑ a : σ, b a = 1 := by
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne']
  let x₀ : StandardSimplex σ := mkPt b (fun a ↦ (hb_pos a).le) hb_sum
  let x₁ : StandardSimplex σ := mkPt (fun a ↦ b a + t * v a)
    (fun a ↦ by linarith [neg_abs_le (t * v a), htv_le a])
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb_sum, hvsum, mul_zero, add_zero])
  have hx₀_apply : ∀ a : σ, x₀.1 a.1 = b a := fun a ↦ by
    simp only [x₀, mkPt, Finsupp.onFinset_apply, a.2, ↓reduceDIte]
  have hx₁_apply : ∀ a : σ, x₁.1 a.1 = b a + t * v a := fun a ↦ by
    simp only [x₁, mkPt, Finsupp.onFinset_apply, a.2, ↓reduceDIte]
  have heq_img : (∑ a : σ, x₀.1 a.1 • p a) = ∑ a : σ, x₁.1 a.1 • p a := by
    have h0 : (∑ a : σ, x₀.1 a.1 • p a) = L b :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hx₀_apply]
    have h1 : (∑ a : σ, x₁.1 a.1 • p a) = L b + t • L v := by
      calc
        ∑ a : σ, x₁.1 a.1 • p a = ∑ a : σ, (b a + t * v a) • p a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hx₁_apply]
        _ = L (b + t • v) := rfl
        _ = L b + t • L v := by rw [map_add, map_smul]
    rw [h0, h1, hvL, smul_zero, add_zero]
  have hx01 : x₀ = x₁ := hinj heq_img
  apply hv0
  funext a
  have ha := congrArg (fun z : StandardSimplex σ ↦ z.1 a.1) hx01
  rw [hx₀_apply, hx₁_apply] at ha
  have htv0 : t * v a = 0 := by linarith
  exact (mul_eq_zero.1 htv0).resolve_left ht_pos.ne'

/-- Right derivative at `0` along `StandardSimplex.lineMap b x` of an affine map on a simplex
equals the difference of endpoint values `g x - g b`. -/
theorem hasDerivWithinAt_affine_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Finset V} (p : σ → E) (b x : StandardSimplex σ) :
    HasDerivWithinAt
      (Set.IccExtend zero_le_one
        ((fun z : StandardSimplex σ ↦ ∑ a : σ, z.1 a • p a) ∘ StandardSimplex.lineMap b x))
      ((∑ a : σ, x.1 a • p a) - (∑ a : σ, b.1 a • p a)) (Set.Icc (0 : ℝ) 1) 0 := by
  let gb : E := ∑ a : σ, b.1 a • p a
  let gx : E := ∑ a : σ, x.1 a • p a
  have hderiv : HasDerivAt (fun t : ℝ ↦ gb + t • (gx - gb)) (gx - gb) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (gx - gb)) ((1 : ℝ) • (gx - gb)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (gx - gb)
    simpa only [one_smul] using h1.const_add gb
  refine hderiv.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
  · rw [Set.IccExtend_of_mem zero_le_one _ ht]
    change (∑ a : σ, (StandardSimplex.lineMap b x ⟨t, ht⟩).1 a • p a) = gb + t • (gx - gb)
    have hcoord : ∀ a : σ, (StandardSimplex.lineMap b x ⟨t, ht⟩).1 a =
        (1 - t) * b.1 a + t * x.1 a := fun a ↦ by
      simp [AffineMap.lineMap_apply_module, smul_eq_mul, add_comm]
    calc
      ∑ a : σ, (StandardSimplex.lineMap b x ⟨t, ht⟩).1 a • p a
        = ∑ a : σ, ((1 - t) * b.1 a + t * x.1 a) • p a :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hcoord]
      _ = ∑ a : σ, ((1 - t) • (b.1 a • p a) + t • (x.1 a • p a)) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [add_smul, mul_smul, mul_smul]
      _ = (1 - t) • gb + t • gx := by
            rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      _ = gb + t • (gx - gb) := by rw [sub_smul, one_smul, smul_sub]; abel
  · rw [Set.IccExtend_of_mem zero_le_one _ ⟨le_rfl, zero_le_one⟩]
    change (∑ a : σ, (StandardSimplex.lineMap b x 0).1 a • p a) = gb + (0 : ℝ) • (gx - gb)
    simp [gb]

/-- **Affine star-immersion derivative injectivity**: if `f : |K| → B` is injective and two faces
`σ, τ : Face K` admit affine lifts `g₁, g₂` into an orbifold chart `C` agreeing at a shared point
`b = b'`, then equal right derivatives along `StandardSimplex.lineMap b x` and
`StandardSimplex.lineMap b' y` imply `(x : V →₀ ℝ) = y ∧ g₁ x = g₂ y`. -/
theorem affine_star_deriv_injective {K : AbstractSimplicialComplex V} {f : K.Realization → B}
    (hf_inj : Function.Injective f) (C : OrbifoldChart.{u, v} B dim)
    {σ τ : Face K}
    {g₁ : StandardSimplex σ.1 → C.chartSet} {g₂ : StandardSimplex τ.1 → C.chartSet}
    (p₁ : σ.1 → EuclideanSpace ℝ (Fin dim)) (p₂ : τ.1 → EuclideanSpace ℝ (Fin dim))
    (hg₁_aff : ∀ z, (g₁ z).1 = ∑ a : σ.1, z.1 a • p₁ a)
    (hg₂_aff : ∀ z, (g₂ z).1 = ∑ a : τ.1, z.1 a • p₂ a)
    (hg₁_proj : ∀ z, C.proj (g₁ z) = f (K.faceInclusion σ z))
    (hg₂_proj : ∀ z, C.proj (g₂ z) = f (K.faceInclusion τ z))
    {b x : StandardSimplex σ.1} {b' y : StandardSimplex τ.1}
    {u : EuclideanSpace ℝ (Fin dim)}
    (hgb : (g₁ b).1 = (g₂ b').1)
    (hdu₁ : HasDerivWithinAt
      (Set.IccExtend zero_le_one (Subtype.val ∘ g₁ ∘ StandardSimplex.lineMap b x))
      u (Set.Icc (0 : ℝ) 1) 0)
    (hdu₂ : HasDerivWithinAt
      (Set.IccExtend zero_le_one (Subtype.val ∘ g₂ ∘ StandardSimplex.lineMap b' y))
      u (Set.Icc (0 : ℝ) 1) 0) :
    (x : V →₀ ℝ) = y ∧ g₁ x = g₂ y := by
  have hu₁ : u = (g₁ x).1 - (g₁ b).1 := by
    have h1 := hasDerivWithinAt_affine_lineMap p₁ b x
    have hfun : Set.IccExtend zero_le_one (Subtype.val ∘ g₁ ∘ StandardSimplex.lineMap b x) =
        Set.IccExtend zero_le_one
          ((fun z : StandardSimplex σ.1 ↦ ∑ a : σ.1, z.1 a • p₁ a) ∘
            StandardSimplex.lineMap b x) := by
      congr 1; funext t; exact hg₁_aff _
    rw [hfun] at hdu₁
    rw [hg₁_aff x, hg₁_aff b]
    exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hdu₁ h1
  have hu₂ : u = (g₂ y).1 - (g₂ b').1 := by
    have h2 := hasDerivWithinAt_affine_lineMap p₂ b' y
    have hfun : Set.IccExtend zero_le_one (Subtype.val ∘ g₂ ∘ StandardSimplex.lineMap b' y) =
        Set.IccExtend zero_le_one
          ((fun z : StandardSimplex τ.1 ↦ ∑ a : τ.1, z.1 a • p₂ a) ∘
            StandardSimplex.lineMap b' y) := by
      congr 1; funext t; exact hg₂_aff _
    rw [hfun] at hdu₂
    rw [hg₂_aff y, hg₂_aff b']
    exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hdu₂ h2
  have hgxy : g₁ x = g₂ y := Subtype.ext (by
    have hsub : (g₁ x).1 - (g₁ b).1 = (g₂ y).1 - (g₂ b').1 := hu₁.symm.trans hu₂
    rw [hgb] at hsub
    exact sub_left_inj.1 hsub)
  have hfxy : f (K.faceInclusion σ x) = f (K.faceInclusion τ y) := by
    rw [← hg₁_proj x, ← hg₂_proj y, hgxy]
  have hxy : (x : V →₀ ℝ) = y := by
    rw [← faceInclusion_val K σ x, ← faceInclusion_val K τ y]
    exact congrArg Subtype.val (hf_inj hfxy)
  exact ⟨hxy, hgxy⟩

end AffineStarImmersion

/-! ### 5. Bredon Quotient Chart Map and Affine Stratified Lifts -/

section BredonChartMap

variable {B : Type u} [TopologicalSpace B] {dim : ℕ}

/-- Given an `H`-invariant finite geometric simplicial complex `T` inside `C.chartSet` satisfying
the Bredon condition, descend `C.proj` along `geometricBredonQuotientHomeomorph` to obtain a map
`|(sd T) / H| → B`. -/
noncomputable def bredonQuotientChartMap
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hTsub : T.space ⊆ C.chartSet)
    (hT_inv : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel C.IsotropyGroup _ _
      (@faceMulAction C.IsotropyGroup (GeometricVertex T) _
        (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
        (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))] :
    (@bredonQuotientComplex C.IsotropyGroup (GeometricVertex T) _
      (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
      (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _).Realization → B :=
  let _ := geometricSpaceMulAction ρ T hT_inv
  let desc : Quotient (MulAction.orbitRel C.IsotropyGroup T.space) → B :=
    Quotient.lift (fun p : T.space ↦ C.proj ⟨p.1, hTsub p.2⟩) fun p₁ p₂ ⟨h, hp⟩ ↦ by
      have hp' : (⟨p₁.1, hTsub p₁.2⟩ : C.chartSet) = h • ⟨p₂.1, hTsub p₂.2⟩ := by
        apply Subtype.ext
        rw [hρ]
        exact (congrArg Subtype.val hp).symm
      rw [hp', C.proj_smul]
  desc ∘ (geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon).symm

/-- Evaluation of `bredonQuotientChartMap` on the simplicial orbit image of any point
`u ∈ |sd(T)|`. -/
theorem bredonQuotientChartMap_apply_mk
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hTsub : T.space ⊆ C.chartSet)
    (hT_inv : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel C.IsotropyGroup _ _
      (@faceMulAction C.IsotropyGroup (GeometricVertex T) _
        (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
        (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))]
    (u : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (toAbstractSimplicialComplex T).toPreAbstractSimplicialComplex).Realization) :
    bredonQuotientChartMap C ρ hρ T hTfin hTsub hT_inv hBredon
      ((@bredonQuotientSimplicialMap C.IsotropyGroup (GeometricVertex T) _
        (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
        (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _).realizationMap u) =
      C.proj ⟨(realizationHomeomorphSpace T hTfin
        (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
          (toAbstractSimplicialComplex T) u)).1,
        hTsub (realizationHomeomorphSpace T hTfin
          (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
            (toAbstractSimplicialComplex T) u)).2⟩ := by
  simp only [bredonQuotientChartMap, Function.comp_apply,
    geometricBredonQuotientHomeomorph_symm_apply]
  rfl

/-- `bredonQuotientChartMap` is continuous. -/
theorem bredonQuotientChartMap_continuous
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hTsub : T.space ⊆ C.chartSet)
    (hT_inv : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel C.IsotropyGroup _ _
      (@faceMulAction C.IsotropyGroup (GeometricVertex T) _
        (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
        (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))] :
    Continuous (bredonQuotientChartMap C ρ hρ T hTfin hTsub hT_inv hBredon) := by
  let _ := geometricSpaceMulAction ρ T hT_inv
  have hdesc : Continuous (Quotient.lift (s := MulAction.orbitRel C.IsotropyGroup T.space)
      (fun p : T.space ↦ C.proj ⟨p.1, hTsub p.2⟩)
      (fun p₁ p₂ ⟨h, hp⟩ ↦ by
        have hp' : (⟨p₁.1, hTsub p₁.2⟩ : C.chartSet) = h • ⟨p₂.1, hTsub p₂.2⟩ :=
          Subtype.ext (by rw [hρ]; exact (congrArg Subtype.val hp).symm)
        rw [hp', C.proj_smul])) :=
    (C.proj.continuous.comp (continuous_subtype_val.subtype_mk _)).quotient_lift _
  exact hdesc.comp (geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon).symm.continuous

/-- `bredonQuotientChartMap` is injective. -/
theorem bredonQuotientChartMap_injective
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hTsub : T.space ⊆ C.chartSet)
    (hT_inv : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel C.IsotropyGroup _ _
      (@faceMulAction C.IsotropyGroup (GeometricVertex T) _
        (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
        (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))] :
    Function.Injective (bredonQuotientChartMap C ρ hρ T hTfin hTsub hT_inv hBredon) := by
  let _ := geometricSpaceMulAction ρ T hT_inv
  intro z₁ z₂ hz
  apply (geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon).symm.injective
  set q₁ := (geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon).symm z₁
  set q₂ := (geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon).symm z₂
  obtain ⟨p₁, hp₁⟩ := Quotient.exists_rep q₁
  obtain ⟨p₂, hp₂⟩ := Quotient.exists_rep q₂
  rw [← hp₁, ← hp₂]
  have hproj : C.proj ⟨p₁.1, hTsub p₁.2⟩ = C.proj ⟨p₂.1, hTsub p₂.2⟩ := by
    dsimp only [bredonQuotientChartMap, Function.comp_apply] at hz
    change Quotient.lift (s := MulAction.orbitRel C.IsotropyGroup T.space)
        (fun p : T.space ↦ C.proj ⟨p.1, hTsub p.2⟩) _ q₁ =
      Quotient.lift (s := MulAction.orbitRel C.IsotropyGroup T.space)
        (fun p : T.space ↦ C.proj ⟨p.1, hTsub p.2⟩) _ q₂ at hz
    rw [← hp₁, ← hp₂] at hz
    exact hz
  have hq : Quotient.mk'' (⟨p₁.1, hTsub p₁.2⟩ : C.chartSet) =
      Quotient.mk'' (⟨p₂.1, hTsub p₂.2⟩ : C.chartSet) :=
    C.quotientHomeomorph.injective (Subtype.ext hproj)
  obtain ⟨h, hh⟩ := Quotient.exact' hq
  refine Quotient.sound' ⟨h, Subtype.ext ?_⟩
  change ρ h p₂.1 = p₁.1
  rw [← hρ h ⟨p₂.1, hTsub p₂.2⟩]
  exact congrArg Subtype.val hh

/-- The range of `bredonQuotientChartMap` is precisely `C.proj '' {z : C.chartSet | z.1 ∈ T.space}`.
-/
theorem bredonQuotientChartMap_range
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hTsub : T.space ⊆ C.chartSet)
    (hT_inv : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel C.IsotropyGroup _ _
      (@faceMulAction C.IsotropyGroup (GeometricVertex T) _
        (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
        (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))] :
    Set.range (bredonQuotientChartMap C ρ hρ T hTfin hTsub hT_inv hBredon) =
      C.proj '' {z : C.chartSet | z.1 ∈ T.space} := by
  let _ := geometricSpaceMulAction ρ T hT_inv
  ext b
  constructor
  · rintro ⟨z, rfl⟩
    set q := (geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon).symm z
    obtain ⟨p, hp⟩ := Quotient.exists_rep q
    refine ⟨⟨p.1, hTsub p.2⟩, p.2, ?_⟩
    simp only [bredonQuotientChartMap, Function.comp_apply]
    change C.proj ⟨p.1, hTsub p.2⟩ = Quotient.lift _ _ q
    rw [← hp]
    rfl
  · rintro ⟨z, hzT, rfl⟩
    let p : T.space := ⟨z.1, hzT⟩
    let z' := geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon (Quotient.mk'' p)
    refine ⟨z', ?_⟩
    simp only [bredonQuotientChartMap, Function.comp_apply, z', Homeomorph.symm_apply_apply]
    rfl

/-- Every face `τ` of the geometric Bredon quotient `Q_T = sd(T) / H` admits an **affine**
stratified lift into `C.chartSet` (hence a `C^∞` simplex immersion with constant open-simplex
stabilizer). -/
theorem exists_affine_stratifiedLift_bredonQuotientChartMap
    (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hTsub : T.space ⊆ C.chartSet)
    (hT_inv : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : C.IsotropyGroup, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    (hT_iso : ∀ s ∈ T.faces, ∀ h : C.IsotropyGroup,
      ∀ w : EuclideanSpace ℝ (Fin dim) → ℝ,
        (∀ v ∈ s, 0 < w v) → (∑ v ∈ s, w v = 1) →
        (ρ h (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • v ↔ ∀ v ∈ s, ρ h v = v))
    [DecidableEq (Quotient (@MulAction.orbitRel C.IsotropyGroup _ _
      (@faceMulAction C.IsotropyGroup (GeometricVertex T) _
        (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
        (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))]
    (τ : Face (@bredonQuotientComplex C.IsotropyGroup (GeometricVertex T) _
      (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
      (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _)) :
    ∃ (p : τ.1 → EuclideanSpace ℝ (Fin dim)) (g : StandardSimplex τ.1 → C.chartSet),
      (∀ z, (g z).1 = ∑ a : τ.1, z.1 a • p a) ∧
      (∀ z, C.proj (g z) =
        bredonQuotientChartMap C ρ hρ T hTfin hTsub hT_inv hBredon
          ((@bredonQuotientComplex C.IsotropyGroup (GeometricVertex T) _
            (geometricVertexMulAction ρ T hT_inv) _ (toAbstractSimplicialComplex T)
            (fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _).faceInclusion τ z)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g) ∧
      (∀ x y : StandardSimplex τ.1, (∀ v ∈ τ.1, 0 < x.1 v) → (∀ v ∈ τ.1, 0 < y.1 v) →
        ∀ h : C.IsotropyGroup, h • g x = g x ↔ h • g y = g y) := by
  classical
  let _ := geometricVertexMulAction ρ T hT_inv
  let _ := geometricSpaceMulAction ρ T hT_inv
  let K := toAbstractSimplicialComplex T
  let hK_inv : ∀ h : C.IsotropyGroup, ∀ σ ∈ K, σ.image (h • ·) ∈ K :=
    fun h _ hσ ↦ toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ
  let _ := faceMulAction K hK_inv
  let q := @Quotient.mk'' _ (MulAction.orbitRel C.IsotropyGroup
    (Face K.toPreAbstractSimplicialComplex))
  let Q_T := bredonQuotientComplex K hK_inv
  let sdK := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex
  rcases (mem_bredonQuotientComplex_iff K hK_inv).1 τ.2 with ⟨c, hc_sd, hc_img⟩
  have hc_chain : c.Nonempty ∧ IsChain (· ≤ ·) (c : Set (Face K.toPreAbstractSimplicialComplex)) :=
    (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.1 hc_sd)
  -- `q` is injective on `c` because elements of `c` have strictly distinct cardinalities.
  have hq_inj : Set.InjOn q (c : Set (Face K.toPreAbstractSimplicialComplex)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hqeq
    by_contra hne
    obtain ⟨h, hh⟩ := Quotient.exact' hqeq
    have hcard : σ₁.1.card = σ₂.1.card := by
      have hsm : (h • σ₂).1 = σ₂.1.image (h • ·) := rfl
      rw [← hh, hsm, Finset.card_image_of_injective _ (MulAction.injective h)]
    rcases hc_chain.2 hσ₁ hσ₂ hne with hle | hle
    · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hle hcard.ge))
    · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hle hcard.le)).symm
  -- Inverse map `τ.1 → c` along `q`.
  have hmem_c : ∀ a : τ.1, ∃ σ ∈ c, q σ = a.1 := fun a ↦
    Finset.mem_image.1 (hc_img.symm ▸ a.2)
  let liftV : τ.1 → Face K.toPreAbstractSimplicialComplex := fun a ↦ (hmem_c a).choose
  have hliftV_mem : ∀ a : τ.1, liftV a ∈ c := fun a ↦ (hmem_c a).choose_spec.1
  have hliftV_q : ∀ a : τ.1, q (liftV a) = a.1 := fun a ↦ (hmem_c a).choose_spec.2
  have hliftV_inj : Function.Injective liftV := fun a₁ a₂ heq ↦
    Subtype.ext ((hliftV_q a₁).symm.trans ((congrArg q heq).trans (hliftV_q a₂)))
  -- Map `StandardSimplex τ.1 → sdK.Realization` lifting `Q_T.faceInclusion τ`.
  let eSD := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K
  let eSp := realizationHomeomorphSpace T hTfin
  let uOf : StandardSimplex τ.1 → sdK.Realization := fun z ↦
    ⟨Finsupp.mapDomain (fun a : τ.1 ↦ liftV a) (Finsupp.subtypeDomain (· ∈ τ.1) z.1), by
      refine TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨?_, ?_, ?_⟩
      · intro σ
        by_cases hσ : σ ∈ Set.range liftV
        · obtain ⟨a, rfl⟩ := hσ
          rw [Finsupp.mapDomain_apply_of_injective hliftV_inj]
          exact StandardSimplex.nonneg z a.1
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hσ]
      · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        have hsub : z.1.support ⊆ τ.1 := StandardSimplex.support_subset z
        calc
          (Finsupp.subtypeDomain (· ∈ τ.1) z.1).sum (fun _ r ↦ r)
            = ∑ a : τ.1, z.1 a.1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl
          _ = ∑ a ∈ τ.1, z.1 a := Finset.sum_coe_sort τ.1 (fun a ↦ z.1 a)
          _ = z.1.sum (fun _ r ↦ r) :=
                (Finsupp.sum_of_support_subset z.1 hsub (fun _ r ↦ r) (fun _ _ ↦ rfl)).symm
          _ = 1 := StandardSimplex.sum_eq_one z
      · refine sdK.isRelLowerSet_faces.mem_of_le hc_sd ?_ ?_
        · intro σ hσ
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
          exact hliftV_mem a
        · rw [Finsupp.support_nonempty_iff]
          intro h0
          have h1 := StandardSimplex.sum_eq_one z
          have hzero : ∀ a : τ.1, z.1 a.1 = 0 := fun a ↦ by
            have := congrArg (fun f : Face K.toPreAbstractSimplicialComplex →₀ ℝ ↦ f (liftV a)) h0
            rw [Finsupp.mapDomain_apply_of_injective hliftV_inj] at this
            exact this
          have hsum0 : z.1.sum (fun _ r ↦ r) = 0 := by
            rw [Finsupp.sum_of_support_subset z.1 (StandardSimplex.support_subset z)
              (fun _ r ↦ r) (fun _ _ ↦ rfl)]
            exact Finset.sum_eq_zero fun a ha ↦ hzero ⟨a, ha⟩
          linarith⟩
  have huOf_proj : ∀ z : StandardSimplex τ.1,
      (bredonQuotientSimplicialMap K hK_inv).realizationMap (uOf z) = Q_T.faceInclusion τ z := by
    intro z
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, faceInclusion_val]
    change Finsupp.mapDomain q
      (Finsupp.mapDomain liftV (Finsupp.subtypeDomain (· ∈ τ.1) z.1)) = z.1
    rw [← Finsupp.mapDomain_comp]
    have hcomp : q ∘ liftV = (Subtype.val : τ.1 → _) := funext hliftV_q
    rw [hcomp]
    ext v
    by_cases hv : v ∈ τ.1
    · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective
        (Finsupp.subtypeDomain (· ∈ τ.1) z.1) ⟨v, hv⟩
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, rfl⟩; exact hv a.2)]
      exact (Finsupp.notMem_support_iff.1 (fun hs ↦ hv (StandardSimplex.support_subset z hs))).symm
  -- Vertex image `p a` of `a : τ.1` is the barycenter of `liftV a` in `EuclideanSpace ℝ (Fin dim)`.
  let p : τ.1 → EuclideanSpace ℝ (Fin dim) := fun a ↦
    ((liftV a).1.card : ℝ)⁻¹ • ∑ v ∈ (liftV a).1, v.1
  have heSD_apply : ∀ z : StandardSimplex τ.1,
      (eSD (uOf z)).1 = (uOf z).1.sum fun σ r ↦ r • K.faceBarycenter σ := fun z ↦ by
    have h1 := congrArg Subtype.val
      (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply K (uOf z))
    rw [h1, AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
      AbstractSimplicialComplex.barycentricSubdivisionLinearMap_eq_linearCombination,
      Finsupp.linearCombination_apply]
    rfl
  have huOf_val : ∀ z : StandardSimplex τ.1,
      (eSp (eSD (uOf z))).1 = ∑ a : τ.1, z.1 a.1 • p a := by
    intro z
    rw [realizationHomeomorphSpace_val, heSD_apply z]
    have hlin : ∀ (μ : GeometricVertex T →₀ ℝ),
        μ.sum (fun v r ↦ r • v.1) =
          Finsupp.linearCombination ℝ (fun v : GeometricVertex T ↦ v.1) μ :=
      fun _ ↦ (Finsupp.linearCombination_apply ℝ _).symm
    have hsum_val : ((uOf z).1.sum fun σ r ↦ r • K.faceBarycenter σ).sum (fun v r ↦ r • v.1) =
        (uOf z).1.sum fun σ r ↦ r • (K.faceBarycenter σ).sum (fun v s ↦ s • v.1) := by
      rw [hlin, map_finsuppSum]
      exact Finsupp.sum_congr fun σ _ ↦ by rw [map_smul, hlin]
    rw [hsum_val]
    change (Finsupp.linearCombination ℝ
        (fun σ ↦ (K.faceBarycenter σ).sum (fun v s ↦ s • v.1)))
        (Finsupp.mapDomain liftV (Finsupp.subtypeDomain (· ∈ τ.1) z.1)) = _
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ (fun i a ↦ a • _) (fun _ ↦ zero_smul ℝ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change z.1 a.1 • (K.faceBarycenter (liftV a)).sum (fun v s ↦ s • v.1) = z.1 a.1 • p a
    congr 1
    have hsupp_b : (K.faceBarycenter (liftV a)).support ⊆ (liftV a).1 := by
      intro v hv
      rw [Finsupp.mem_support_iff, AbstractSimplicialComplex.faceBarycenter_apply] at hv
      by_contra hnot; exact hv (ite_eq_right hnot)
    rw [Finsupp.sum_of_support_subset _ hsupp_b (fun v s ↦ s • v.1) (fun _ _ ↦ zero_smul ℝ _)]
    dsimp only [p]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [AbstractSimplicialComplex.faceBarycenter_apply, ite_eq_left hv]
  let g : StandardSimplex τ.1 → C.chartSet := fun z ↦
    ⟨(eSp (eSD (uOf z))).1, hTsub (eSp (eSD (uOf z))).2⟩
  have hg_aff : ∀ z, (g z).1 = ∑ a : τ.1, z.1 a.1 • p a := huOf_val
  have hg_proj : ∀ z, C.proj (g z) =
      bredonQuotientChartMap C ρ hρ T hTfin hTsub hT_inv hBredon (Q_T.faceInclusion τ z) := by
    intro z
    rw [← huOf_proj z, bredonQuotientChartMap_apply_mk]
  have hg_inj : Function.Injective (Subtype.val ∘ g) := fun z₁ z₂ h ↦ by
    have h1 : g z₁ = g z₂ := Subtype.ext h
    have h2 : Q_T.faceInclusion τ z₁ = Q_T.faceInclusion τ z₂ :=
      bredonQuotientChartMap_injective C ρ hρ T hTfin hTsub hT_inv hBredon
        (by rw [← hg_proj z₁, ← hg_proj z₂, h1])
    exact Subtype.ext (by
      rw [← faceInclusion_val Q_T τ z₁, ← faceInclusion_val Q_T τ z₂, h2])
  have hg_imm :
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g) := by
    have hfn : (Subtype.val ∘ g) = fun z : StandardSimplex τ.1 ↦ ∑ a : τ.1, z.1 a.1 • p a :=
      funext hg_aff
    rw [hfn]
    exact isSimplexImmersion_of_affine_injective (Q_T.isRelLowerSet_faces.prop_of_mem τ.2) p
      (hfn ▸ hg_inj)
  -- Constant open-simplex stabilizer from `hT_iso` on the maximal face `σmax` of the chain `c`.
  have hstab : ∀ x y : StandardSimplex τ.1, (∀ v ∈ τ.1, 0 < x.1 v) → (∀ v ∈ τ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • g x = g x ↔ h • g y = g y := by
    obtain ⟨σmax, hσmax_mem, hσmax_top⟩ :=
      Finset.exists_max_image c (fun σ ↦ σ.1.card) hc_chain.1
    have hsub_max : ∀ σ ∈ c, σ.1 ⊆ σmax.1 := fun σ hσ ↦ by
      by_cases heq : σ = σmax
      · exact heq ▸ Finset.Subset.rfl
      · rcases hc_chain.2 hσ hσmax_mem heq with hle | hle
        · exact hle
        · exact (Finset.eq_of_subset_of_card_le hle (hσmax_top σ hσ)).symm ▸ Finset.Subset.rfl
    have hface_mem : σmax.1.image Subtype.val ∈ T.faces :=
      (mem_toAbstractSimplicialComplex_iff T).1 σmax.2
    have hpt_iff : ∀ z : StandardSimplex τ.1, (∀ v ∈ τ.1, 0 < z.1 v) → ∀ h : C.IsotropyGroup,
        h • g z = g z ↔ ∀ v ∈ σmax.1.image Subtype.val, ρ h v = v := by
      intro z hzpos h
      let w : EuclideanSpace ℝ (Fin dim) → ℝ := fun pt ↦
        if hpt : ∃ v ∈ σmax.1, v.1 = pt then (eSD (uOf z)).1 hpt.choose else 0
      have hw_eq : ∀ v ∈ σmax.1, w v.1 = (eSD (uOf z)).1 v := fun v hv ↦ by
        have hex : ∃ v' ∈ σmax.1, v'.1 = v.1 := ⟨v, hv, rfl⟩
        simp only [w, hex, ↓reduceDIte]
        exact congrArg (eSD (uOf z)).1 (Subtype.ext hex.choose_spec.2)
      have heSD_supp : (eSD (uOf z)).1.support = σmax.1 := by
        ext v
        rw [Finsupp.mem_support_iff]
        have hval : (eSD (uOf z)).1 v =
            ∑ a : τ.1, z.1 a.1 * (if v ∈ (liftV a).1 then ((liftV a).1.card : ℝ)⁻¹ else 0) := by
          rw [heSD_apply z]
          change (Finsupp.applyAddHom v) ((uOf z).1.sum fun σ r ↦ r • K.faceBarycenter σ) = _
          rw [map_finsuppSum]
          change (Finsupp.linearCombination ℝ (fun σ ↦ K.faceBarycenter σ v))
              (Finsupp.mapDomain liftV (Finsupp.subtypeDomain (· ∈ τ.1) z.1)) = _
          rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
          rw [Finsupp.sum_fintype _ (fun i a ↦ a • _) (fun _ ↦ zero_smul ℝ _)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change z.1 a.1 * K.faceBarycenter (liftV a) v = _
          rw [AbstractSimplicialComplex.faceBarycenter_apply]
          by_cases hv : v ∈ (liftV a).1
          · rw [ite_eq_left hv, ite_eq_left hv]
          · rw [ite_eq_right hv, ite_eq_right hv]
        rw [hval]
        constructor
        · intro hne
          by_contra hvnot
          apply hne
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hnm : v ∉ (liftV a).1 := fun hmem ↦ hvnot (hsub_max (liftV a) (hliftV_mem a) hmem)
          rw [ite_eq_right hnm, mul_zero]
        · intro hvmax
          have ha_max : q σmax ∈ τ.1 := hc_img ▸ Finset.mem_image_of_mem q hσmax_mem
          let amax : τ.1 := ⟨q σmax, ha_max⟩
          have hlift_max : liftV amax = σmax :=
            hq_inj (hliftV_mem amax) hσmax_mem (hliftV_q amax)
          have hnn : ∀ a : τ.1, 0 ≤ z.1 a.1 *
              (if v ∈ (liftV a).1 then ((liftV a).1.card : ℝ)⁻¹ else 0) := fun a ↦ by
            refine mul_nonneg (StandardSimplex.nonneg z a.1) ?_
            by_cases hm : v ∈ (liftV a).1
            · rw [ite_eq_left hm]; exact inv_nonneg.2 (Nat.cast_nonneg _)
            · rw [ite_eq_right hm]
          have hterm_pos : 0 < z.1 amax.1 *
              (if v ∈ (liftV amax).1 then ((liftV amax).1.card : ℝ)⁻¹ else 0) := by
            rw [hlift_max, ite_eq_left hvmax]
            exact mul_pos (hzpos amax.1 amax.2)
              (inv_pos.2 (Nat.cast_pos.2 (K.isRelLowerSet_faces.prop_of_mem σmax.2).card_pos))
          exact (Finset.sum_pos' (fun a _ ↦ hnn a) ⟨amax, Finset.mem_univ amax, hterm_pos⟩).ne'
      have hw_pos : ∀ pt ∈ σmax.1.image Subtype.val, 0 < w pt := by
        intro pt hpt
        rcases Finset.mem_image.1 hpt with ⟨v, hv, rfl⟩
        rw [hw_eq v hv]
        exact AbstractSimplicialComplex.Realization.pos_of_mem_support K (eSD (uOf z))
          (heSD_supp.symm ▸ hv)
      have hw_sum : ∑ pt ∈ σmax.1.image Subtype.val, w pt = 1 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        calc
          ∑ v ∈ σmax.1, w v.1 = ∑ v ∈ σmax.1, (eSD (uOf z)).1 v :=
            Finset.sum_congr rfl fun v hv ↦ hw_eq v hv
          _ = (eSD (uOf z)).1.sum (fun _ r ↦ r) := by
            rw [Finsupp.sum, heSD_supp]
          _ = 1 := AbstractSimplicialComplex.Realization.sum_eq_one K (eSD (uOf z))
      have hgz_sum : (g z).1 = ∑ pt ∈ σmax.1.image Subtype.val, w pt • pt := by
        change (eSp (eSD (uOf z))).1 = _
        rw [realizationHomeomorphSpace_val,
          Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Finsupp.sum, heSD_supp]
        exact Finset.sum_congr rfl fun v hv ↦ by rw [hw_eq v hv]
      rw [Subtype.ext_iff, hρ, hgz_sum]
      exact hT_iso (σmax.1.image Subtype.val) hface_mem h w hw_pos hw_sum
    intro x y hx hy h
    rw [hpt_iff x hx h, hpt_iff y hy h]
  exact ⟨p, g, hg_aff, hg_proj, hg_imm, hstab⟩

end BredonChartMap

end PaperLib.Geometry.Orbifold
