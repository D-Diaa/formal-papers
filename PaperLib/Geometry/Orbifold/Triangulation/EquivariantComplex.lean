module

public import PaperLib.Geometry.Orbifold.Chart
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Realization
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Perturbation

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Injective
import TauCeti.Geometry.Manifold.SmoothTriangulation.Edgewise
import TauCeti.Geometry.Manifold.SmoothTriangulation.Subdivision
import TauCeti.Order.Chain

/-!
# Equivariant Simplicial Lifting and Secant Perturbation on Orbifold Charts

This module develops equivariant lifting and smooth secant approximation on linear orthogonal
orbifold charts:

1. Construction of `G`-invariant `C^∞` cutoff functions on `ℝ^dim` for finite orthogonal group
   actions.
2. Uniqueness of continuous lifts of a simplex into a linear orthogonal orbifold chart when the
   isotropy group is constant on the open simplex and matches a distinguished top vertex (as holds
   automatically after barycentric subdivision).
3. Lifting an isotropy-stratified simplicial complex with the top-vertex isotropy property over an
   orbifold chart to a finite `G`-simplicial complex `liftedComplex` with an injective
   `G`-equivariant global lift `liftedMap`, plus preservation of `IsStarImmersion` under injective
   linear subdivisions.
4. `G`-equivariant edgewise subdivision for face-order-preserving `G`-actions and equivariant
   smooth `lineMap`-secant perturbation preserving injectivity, `IsStarImmersion ∞`, and exact
   pointwise stabilizers.

## Main definitions

* `PaperLib.Geometry.Orbifold.stdSimplexVertex`: vertex of a standard closed simplex.
* `PaperLib.Geometry.Orbifold.HasStratifiedLifts`: simplexwise smooth lifts with constant interior
  stabilizers into a linear orthogonal orbifold chart.
* `PaperLib.Geometry.Orbifold.HasTopVertexIsotropy`: every simplex has a vertex whose stabilizer
  matches the open-simplex stabilizer.
* `PaperLib.Geometry.Orbifold.LiftedVertex`, `PaperLib.Geometry.Orbifold.liftedComplex`,
  `PaperLib.Geometry.Orbifold.liftedProj`, `PaperLib.Geometry.Orbifold.liftedMap`: lifted
  `G`-simplicial complex and global equivariant lift over a linear orbifold chart.

## Main results

* `PaperLib.Geometry.Orbifold.exists_contDiff_invariant_cutoff`: existence of `G`-invariant `C^∞`
  bump/cutoff functions separating a closed `G`-invariant set from the exterior of a `G`-invariant
  neighborhood.
* `PaperLib.Geometry.Orbifold.lift_eq_of_eq_at_interior`,
  `PaperLib.Geometry.Orbifold.lift_eq_of_eq_at_top`,
  `PaperLib.Geometry.Orbifold.exists_smul_eq_lift`: uniqueness of continuous simplex lifts.
* `PaperLib.Geometry.Orbifold.hasStratifiedLifts_and_topVertex_barycentricSubdivision`:
  barycentric subdivision preserves stratified lifts and yields the top-vertex isotropy property.
* `PaperLib.Geometry.Orbifold.isStarImmersion_comp_linear_subdivision`: preservation of
  `IsStarImmersion` under injective linear subdivisions.
* `PaperLib.Geometry.Orbifold.liftedMap_injective`, `PaperLib.Geometry.Orbifold.liftedMap_smul`,
  `PaperLib.Geometry.Orbifold.liftedMap_proj`, `PaperLib.Geometry.Orbifold.liftedMap_continuous`:
  properties of the global lift.

## References

* J. R. Munkres, *Elementary Differential Topology*, Annals of Math. Studies **54**, Princeton
  University Press, 1966, Chapter II, §§8–10.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics
  **46**, Academic Press, 1972, Chapter III.
* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293, doi:10.1016/s0019-3577(99)80021-4.
-/

public section

open Filter Function Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex
  TauCeti.SetLike PaperLib.Geometry
open scoped ContDiff Manifold

namespace PaperLib

namespace Geometry

namespace Orbifold

/-! ### 1. Equivariant Smooth Cutoff Functions -/

section InvariantCutoff

/-- Existence of a `G`-invariant `C^∞` cutoff function `ψ : ℝ^dim → [0, 1]` equal to `1` on a
closed `G`-invariant set `s` and `0` outside a `G`-invariant set `t` with `s ⊆ interior t`,
constructed by averaging a smooth Mathlib cutoff over the finite orthogonal group `G`. -/
theorem exists_contDiff_invariant_cutoff {dim : ℕ} {G : Type*} [Group G] [Finite G]
    (ρ : G →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {s t : Set (EuclideanSpace ℝ (Fin dim))} (hs : IsClosed s) (hst : s ⊆ interior t)
    (hsG : ∀ g : G, ∀ x, ρ g x ∈ s ↔ x ∈ s) (htG : ∀ g : G, ∀ x, ρ g x ∈ t ↔ x ∈ t) :
    ∃ ψ : EuclideanSpace ℝ (Fin dim) → ℝ,
      ContDiff ℝ ∞ ψ ∧
      (∀ g : G, ∀ x, ψ (ρ g x) = ψ x) ∧
      (∀ x ∈ s, ψ x = 1) ∧
      (∀ x ∉ t, ψ x = 0) ∧
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (n := (⊤ : ℕ∞)) hs hst
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := hcard_pos.ne'
  let ψ : EuclideanSpace ℝ (Fin dim) → ℝ :=
    fun x ↦ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, f (ρ g x)
  have hf_diff : ContDiff ℝ ∞ (f : EuclideanSpace ℝ (Fin dim) → ℝ) :=
    contMDiff_iff_contDiff.mp f.contMDiff
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · refine contDiff_const.mul (ContDiff.sum fun g _ ↦ ?_)
    exact hf_diff.comp (ρ g).toContinuousLinearEquiv.contDiff
  · intro g₀ x
    simp only [ψ]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g₀) _ _ fun g ↦ ?_
    simp [map_mul]
  · intro x hx
    simp only [ψ]
    have hterm : ∀ g : G, f (ρ g x) = 1 := fun g ↦
      hf1.self_of_nhdsSet _ ((hsG g x).mpr hx)
    simp [hterm, hcard_ne]
  · intro x hx
    simp only [ψ]
    have hterm : ∀ g : G, f (ρ g x) = 0 := fun g ↦
      hf0 _ (fun h ↦ hx ((htG g x).mp h))
    simp [hterm]
  · intro x
    simp only [ψ, Set.mem_Icc]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hcard_pos.le)
        (Finset.sum_nonneg fun g _ ↦ (hf01 (ρ g x)).1)
    · rw [inv_mul_le_iff₀ hcard_pos, mul_one]
      calc ∑ g : G, f (ρ g x) ≤ ∑ _g : G, (1 : ℝ) :=
            Finset.sum_le_sum fun g _ ↦ (hf01 (ρ g x)).2
        _ = (Fintype.card G : ℝ) := by simp

end InvariantCutoff

/-! ### 2. Stratified Simplex Lifts and Uniqueness on Linear Orbifold Charts -/

section SimplexLifts

variable {B : Type*} [TopologicalSpace B] {dim : ℕ}

/-- The vertex `v ∈ σ` of the closed standard simplex `StandardSimplex σ`. -/
@[expose] noncomputable def stdSimplexVertex {ι : Type*} (σ : Finset ι) (v : σ) :
    StandardSimplex σ :=
  ⟨Finsupp.single v.1 (1 : ℝ),
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (by
      classical exact Finset.mem_image_of_mem _ v.2))⟩

/-- The underlying `Finsupp` of `stdSimplexVertex σ v` is `Finsupp.single v.1 1`. -/
@[simp]
theorem stdSimplexVertex_val {ι : Type*} (σ : Finset ι) (v : σ) :
    (stdSimplexVertex σ v : ι →₀ ℝ) = Finsupp.single v.1 (1 : ℝ) :=
  rfl

/-- `faceInclusion` sends `stdSimplexVertex σ.1 v` to `L.vertex v.1`. -/
@[simp]
theorem faceInclusion_stdSimplexVertex {ι : Type*} (L : AbstractSimplicialComplex ι)
    (σ : Face L) (v : σ.1) :
    L.faceInclusion σ (stdSimplexVertex σ.1 v) = L.vertex v.1 := by
  ext w
  rw [faceInclusion_val, stdSimplexVertex_val, vertex_val]

private lemma continuous_stdSimplexLineMap {ι : Type*} {σ : Finset ι}
    (b x : StandardSimplex σ) :
    Continuous (StandardSimplex.lineMap b x) := by
  refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
  have h : (fun t : unitInterval ↦ ((fun y : StandardSimplex σ ↦ (y.1 : ι → ℝ)) ∘
      StandardSimplex.lineMap b x) t v) =
      fun t : unitInterval ↦ (1 - (t : ℝ)) * b.1 v + (t : ℝ) * x.1 v := by
    funext t
    simp only [Function.comp_apply, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

/-- A simplexwise lift condition over an orbifold chart `C`: every closed simplex `σ` of `L`
admits a `C^∞` simplex immersion lift into `C.chartSet` whose isotropy stabilizer is constant on
the open simplex `int(Δ^σ)`. -/
@[expose] def HasStratifiedLifts {ι : Type*} (L : AbstractSimplicialComplex ι)
    (C : OrbifoldChart B dim) (f : L.Realization → B) : Prop :=
  ∀ σ : Face L, ∃ g : StandardSimplex σ.1 → C.chartSet,
    (∀ x, C.proj (g x) = f (L.faceInclusion σ x)) ∧
    TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g) ∧
    ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • g x = g x ↔ h • g y = g y

/-- The top-vertex isotropy property for a simplicial complex `L` over an orbifold chart `C`:
every face `σ` has a vertex `v_top ∈ σ` such that for any continuous lift `g : Δ^σ → C.chartSet`
and any interior point `x ∈ int(Δ^σ)`, the stabilizer of `g x` equals the stabilizer of
`g (v_top)`. -/
@[expose] def HasTopVertexIsotropy {ι : Type*} (L : AbstractSimplicialComplex ι)
    (C : OrbifoldChart B dim) (f : L.Realization → B) : Prop :=
  ∀ σ : Face L, ∃ v : σ.1, ∀ (g : StandardSimplex σ.1 → C.chartSet),
    Continuous g → (∀ x, C.proj (g x) = f (L.faceInclusion σ x)) →
    ∀ x : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) →
      ∀ h : C.IsotropyGroup,
        h • g x = g x ↔ h • g (stdSimplexVertex σ.1 v) = g (stdSimplexVertex σ.1 v)

/-- The canonical barycenter of `StandardSimplex σ` as an interior point when `σ` is nonempty. -/
private noncomputable def stdSimplexBarycenter {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty) :
    StandardSimplex σ := by
  classical
  refine ⟨∑ v ∈ σ, ((σ.card : ℝ)⁻¹) • Finsupp.single v (1 : ℝ), ?_⟩
  rw [Finset.coe_image, mem_standardSimplex_iff]
  have hpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr hσ.card_pos
  have hsupp : (∑ v ∈ σ, ((σ.card : ℝ)⁻¹) • Finsupp.single v (1 : ℝ)).support ⊆ σ := by
    intro v hv
    rw [Finsupp.mem_support_iff, Finset.sum_apply'] at hv
    by_contra hnv
    apply hv
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hne : w ≠ v := fun h ↦ hnv (h ▸ hw)
    simp [hne]
  refine ⟨fun v ↦ ?_, ?_, hsupp⟩
  · rw [Finset.sum_apply']
    refine Finset.sum_nonneg fun w _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (by simp [Finsupp.single_apply]; split_ifs <;> norm_num)
  · rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl)]
    have hval : ∀ v ∈ σ, (∑ w ∈ σ, ((σ.card : ℝ)⁻¹) • Finsupp.single w (1 : ℝ)) v =
        (σ.card : ℝ)⁻¹ := fun v hv ↦ by
      rw [Finset.sum_apply', Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd hv h
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

private lemma stdSimplexBarycenter_pos {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty)
    {v : ι} (hv : v ∈ σ) :
    0 < (stdSimplexBarycenter hσ).1 v := by
  classical
  have hpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr hσ.card_pos
  change 0 < (∑ w ∈ σ, ((σ.card : ℝ)⁻¹) • Finsupp.single w (1 : ℝ)) v
  rw [Finset.sum_apply']
  have heq : (∑ w ∈ σ, (((σ.card : ℝ)⁻¹) • Finsupp.single w (1 : ℝ)) v) = (σ.card : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [hne]
    · intro h; exact absurd hv h
  rw [heq]
  exact inv_pos.mpr hpos

/-- Two points of `C.chartSet` in the same `C.proj` fiber lie in the same `C.IsotropyGroup`-orbit.
-/
private lemma exists_smul_eq_of_proj_eq {C : OrbifoldChart B dim} {x y : C.chartSet}
    (h : C.proj x = C.proj y) :
    ∃ g : C.IsotropyGroup, g • x = y := by
  have hq : C.quotientHomeomorph (Quotient.mk'' x) = C.quotientHomeomorph (Quotient.mk'' y) :=
    Subtype.ext h
  have hmk : (Quotient.mk'' x : Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet)) =
      Quotient.mk'' y := C.quotientHomeomorph.injective hq
  obtain ⟨g, hg⟩ := Quotient.exact' hmk.symm
  exact ⟨g, hg⟩

/-- On a linear orthogonal orbifold chart, around any `y₀ ∈ C.chartSet` there exists `ε > 0` such
that if `y` and `g • y` both lie in `Metric.ball y₀.1 ε`, then `g` stabilizes `y₀`. -/
private lemma exists_ball_smul_mem_stab {C : OrbifoldChart B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (y₀ : C.chartSet) :
    ∃ ε > 0, ∀ (g : C.IsotropyGroup) (y : C.chartSet),
      dist y.1 y₀.1 < ε → dist (g • y).1 y₀.1 < ε → g • y₀ = y₀ := by
  classical
  let _ : Fintype C.IsotropyGroup := Fintype.ofFinite C.IsotropyGroup
  let bad : Finset C.IsotropyGroup := Finset.univ.filter fun g ↦ g • y₀ ≠ y₀
  by_cases hbad : bad.Nonempty
  · let m : ℝ := bad.inf' hbad fun g ↦ dist (g • y₀).1 y₀.1
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro g hg
      have hne : g • y₀ ≠ y₀ := (Finset.mem_filter.mp hg).2
      exact dist_pos.mpr fun heq ↦ hne (Subtype.ext heq)
    refine ⟨m / 2, half_pos hm_pos, fun g y hy hgy ↦ ?_⟩
    by_contra hne
    have hgbad : g ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hmle : m ≤ dist (g • y₀).1 y₀.1 := Finset.inf'_le _ hgbad
    have hiso : dist (g • y₀).1 (g • y).1 = dist y₀.1 y.1 := by
      rw [hρ g y₀, hρ g y, (ρ g).isometry.dist_eq]
    have htri : dist (g • y₀).1 y₀.1 ≤ dist (g • y₀).1 (g • y).1 + dist (g • y).1 y₀.1 :=
      dist_triangle _ _ _
    rw [hiso, dist_comm y₀.1 y.1] at htri
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    refine ⟨1, one_pos, fun g _ _ _ ↦ ?_⟩
    by_contra hne
    have : g ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hbad] at this
    exact Finset.notMem_empty g this

private lemma tendsto_unitInterval_inv_add_two :
    Tendsto
      (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 2), by positivity, by
        rw [div_le_one (by positivity)]; linarith⟩ : unitInterval))
      atTop (𝓝 (0 : unitInterval)) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    h1.comp (tendsto_add_atTop_nat 1)
  refine h2.congr fun n ↦ ?_
  change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((n : ℝ) + 2)
  push_cast
  ring

/-- **Uniqueness of continuous simplex lifts agreeing at an interior point**: if `g₁, g₂` are two
continuous lifts of `f ∘ faceInclusion L σ` into a linear orthogonal orbifold chart `C` whose
stabilizer is constant on `int(Δ^σ)`, and `g₁ x₀ = g₂ x₀` at some interior point `x₀`, then
`g₁ = g₂` everywhere on `StandardSimplex σ.1`. -/
theorem lift_eq_of_eq_at_interior {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {f : L.Realization → B} {σ : Face L}
    {g₁ g₂ : StandardSimplex σ.1 → C.chartSet}
    (hg₁c : Continuous g₁) (hg₂c : Continuous g₂)
    (hg₁ : ∀ x, C.proj (g₁ x) = f (L.faceInclusion σ x))
    (hg₂ : ∀ x, C.proj (g₂ x) = f (L.faceInclusion σ x))
    (hstab : ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • g₁ x = g₁ x ↔ h • g₁ y = g₁ y)
    {x₀ : StandardSimplex σ.1} (hx₀ : ∀ v ∈ σ.1, 0 < x₀.1 v) (heq₀ : g₁ x₀ = g₂ x₀) :
    g₁ = g₂ := by
  classical
  let intS : Set (StandardSimplex σ.1) := {x | ∀ v ∈ σ.1, 0 < x.1 v}
  have hS_eq : ∀ x ∈ intS, g₁ x = g₂ x := by
    let eqSet : Set intS := {x | g₁ x.1 = g₂ x.1}
    have hpath : IsPathConnected (Set.univ : Set intS) := by
      refine ⟨⟨x₀, hx₀⟩, Set.mem_univ _, fun ⟨y, hy⟩ _ ↦ ?_⟩
      refine ⟨{ toFun t := ⟨StandardSimplex.lineMap x₀ y t, fun v hv ↦ by
                  rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
                  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                    smul_eq_mul]
                  have ht0 : 0 ≤ (t : ℝ) := t.2.1
                  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
                  rcases eq_or_lt_of_le ht0 with ht0' | htpos
                  · rw [← ht0']; simp [hx₀ v hv]
                  · have h1 : 0 ≤ (1 - (t : ℝ)) * x₀.1 v := mul_nonneg ht1 (hx₀ v hv).le
                    have h2 : 0 < (t : ℝ) * y.1 v := mul_pos htpos (hy v hv)
                    linarith⟩
                continuous_toFun :=
                  Continuous.subtype_mk (continuous_stdSimplexLineMap x₀ y) _
                source' := Subtype.ext (StandardSimplex.lineMap_zero x₀ y)
                target' := Subtype.ext (StandardSimplex.lineMap_one x₀ y) },
        fun _ ↦ Set.mem_univ _⟩
    have _ : PreconnectedSpace intS :=
      ⟨IsPathConnected.isConnected hpath |>.isPreconnected⟩
    have hclopen : IsClopen eqSet := by
      refine ⟨?_, ?_⟩
      · exact isClosed_eq (hg₁c.comp continuous_subtype_val) (hg₂c.comp continuous_subtype_val)
      · rw [isOpen_iff_mem_nhds]
        rintro ⟨x, hx⟩ hxeq
        obtain ⟨ε, hε, hball⟩ := exists_ball_smul_mem_stab ρ hρ (g₁ x)
        have h1 : (fun z : intS ↦ (g₁ z.1).1) ⁻¹' Metric.ball (g₁ x).1 ε ∈
            𝓝 (⟨x, hx⟩ : intS) :=
          (continuous_subtype_val.comp
            (hg₁c.comp continuous_subtype_val)).continuousAt.preimage_mem_nhds
            (Metric.ball_mem_nhds _ hε)
        have h2 : (fun z : intS ↦ (g₂ z.1).1) ⁻¹' Metric.ball (g₁ x).1 ε ∈
            𝓝 (⟨x, hx⟩ : intS) := by
          have : (g₂ x).1 = (g₁ x).1 := congrArg Subtype.val hxeq.symm
          rw [← this]
          exact (continuous_subtype_val.comp
            (hg₂c.comp continuous_subtype_val)).continuousAt.preimage_mem_nhds
            (Metric.ball_mem_nhds _ hε)
        refine Filter.mem_of_superset (Filter.inter_mem h1 h2) fun z ⟨hz1, hz2⟩ ↦ ?_
        obtain ⟨h, hh⟩ := exists_smul_eq_of_proj_eq ((hg₁ z.1).trans (hg₂ z.1).symm)
        have hstabx : h • g₁ x = g₁ x := hball h (g₁ z.1) hz1 (hh.symm ▸ hz2)
        have hstabz : h • g₁ z.1 = g₁ z.1 := (hstab x z.1 hx z.2 h).mp hstabx
        exact hstabz.symm.trans hh
    have hne : eqSet.Nonempty := ⟨⟨x₀, hx₀⟩, heq₀⟩
    have huniv : eqSet = Set.univ := hclopen.eq_univ hne
    intro x hx
    have : (⟨x, hx⟩ : intS) ∈ eqSet := by rw [huniv]; trivial
    exact this
  funext z
  let γ : unitInterval → StandardSimplex σ.1 := StandardSimplex.lineMap z x₀
  have hγc : Continuous γ := continuous_stdSimplexLineMap z x₀
  let seq : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : unitInterval)) := tendsto_unitInterval_inv_add_two
  have hlim1 : Tendsto (fun n ↦ g₁ (γ (seq n))) atTop (𝓝 (g₁ z)) := by
    have h0 : g₁ (γ 0) = g₁ z := congrArg g₁ (StandardSimplex.lineMap_zero z x₀)
    rw [← h0]
    exact (hg₁c.comp hγc).continuousAt.tendsto.comp hseq_tendsto
  have hlim2 : Tendsto (fun n ↦ g₂ (γ (seq n))) atTop (𝓝 (g₂ z)) := by
    have h0 : g₂ (γ 0) = g₂ z := congrArg g₂ (StandardSimplex.lineMap_zero z x₀)
    rw [← h0]
    exact (hg₂c.comp hγc).continuousAt.tendsto.comp hseq_tendsto
  have heq_seq : ∀ n, g₁ (γ (seq n)) = g₂ (γ (seq n)) := fun n ↦ by
    refine hS_eq (γ (seq n)) fun v hv ↦ ?_
    rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have htpos : (0 : ℝ) < (seq n : ℝ) := by change 0 < 1 / ((n : ℝ) + 2); positivity
    have h1 : 0 ≤ (1 - (seq n : ℝ)) * z.1 v := mul_nonneg (sub_nonneg.mpr (seq n).2.2) (z.nonneg v)
    have h2 : 0 < (seq n : ℝ) * x₀.1 v := mul_pos htpos (hx₀ v hv)
    linarith
  exact tendsto_nhds_unique (hlim1.congr heq_seq) hlim2

private lemma smul_conj_fix_iff {G α : Type*} [Group G] [MulAction G α]
    (h k : G) (z : α) :
    h • (k • z) = k • z ↔ (k⁻¹ * h * k) • z = z := by
  constructor
  · intro heq
    rw [mul_assoc, mul_smul, mul_smul, heq, inv_smul_smul]
  · intro heq
    calc h • (k • z) = (k * (k⁻¹ * h * k)) • z := by simp [mul_assoc, smul_smul]
      _ = k • ((k⁻¹ * h * k) • z) := mul_smul _ _ _
      _ = k • z := by rw [heq]

/-- Any two continuous lifts of a simplex with constant interior stabilizer differ by a constant
group element `k ∈ C.IsotropyGroup`. -/
theorem exists_smul_eq_lift {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {f : L.Realization → B} {σ : Face L}
    {g₁ g₂ : StandardSimplex σ.1 → C.chartSet}
    (hg₁c : Continuous g₁) (hg₂c : Continuous g₂)
    (hg₁ : ∀ x, C.proj (g₁ x) = f (L.faceInclusion σ x))
    (hg₂ : ∀ x, C.proj (g₂ x) = f (L.faceInclusion σ x))
    (hstab : ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • g₁ x = g₁ x ↔ h • g₁ y = g₁ y) :
    ∃ k : C.IsotropyGroup, g₂ = fun x ↦ k • g₁ x := by
  have hσne : σ.1.Nonempty := L.isRelLowerSet_faces.prop_of_mem σ.2
  let b := stdSimplexBarycenter hσne
  obtain ⟨k, hk⟩ := exists_smul_eq_of_proj_eq ((hg₁ b).trans (hg₂ b).symm)
  refine ⟨k, (lift_eq_of_eq_at_interior ρ hρ ?_ hg₂c ?_ hg₂ ?_
    (fun v hv ↦ stdSimplexBarycenter_pos hσne hv) hk).symm⟩
  · exact (continuous_const_smul k).comp hg₁c
  · intro x
    rw [C.proj_smul, hg₁ x]
  · intro x y hx hy h
    rw [smul_conj_fix_iff, smul_conj_fix_iff]
    exact hstab x y hx hy (k⁻¹ * h * k)

/-- **Uniqueness of continuous simplex lifts agreeing at the top vertex**: if `g₁, g₂` agree at a
vertex `v_top ∈ σ.1` whose stabilizer equals the interior stabilizer, then `g₁ = g₂`. -/
theorem lift_eq_of_eq_at_top {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {f : L.Realization → B} {σ : Face L}
    {g₁ g₂ : StandardSimplex σ.1 → C.chartSet}
    (hg₁c : Continuous g₁) (hg₂c : Continuous g₂)
    (hg₁ : ∀ x, C.proj (g₁ x) = f (L.faceInclusion σ x))
    (hg₂ : ∀ x, C.proj (g₂ x) = f (L.faceInclusion σ x))
    (hstab : ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • g₁ x = g₁ x ↔ h • g₁ y = g₁ y)
    {v : σ.1}
    (htop : ∀ x : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) →
      ∀ h : C.IsotropyGroup,
        h • g₁ x = g₁ x ↔ h • g₁ (stdSimplexVertex σ.1 v) = g₁ (stdSimplexVertex σ.1 v))
    (heq_v : g₁ (stdSimplexVertex σ.1 v) = g₂ (stdSimplexVertex σ.1 v)) :
    g₁ = g₂ := by
  have hσne : σ.1.Nonempty := ⟨v.1, v.2⟩
  let b := stdSimplexBarycenter hσne
  let v₀ := stdSimplexVertex σ.1 v
  obtain ⟨ε, hε, hball⟩ := exists_ball_smul_mem_stab ρ hρ (g₁ v₀)
  let γ : unitInterval → StandardSimplex σ.1 := StandardSimplex.lineMap v₀ b
  have hγc : Continuous γ := continuous_stdSimplexLineMap v₀ b
  let seq : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : unitInterval)) := tendsto_unitInterval_inv_add_two
  have h1 : ∀ᶠ n in atTop, dist (g₁ (γ (seq n))).1 (g₁ v₀).1 < ε := by
    have ht1 : Tendsto (fun n ↦ (g₁ (γ (seq n))).1) atTop (𝓝 (g₁ v₀).1) := by
      have h0 : (g₁ (γ 0)).1 = (g₁ v₀).1 := by simp [γ, StandardSimplex.lineMap_zero]
      rw [← h0]
      exact (continuous_subtype_val.comp (hg₁c.comp hγc)).continuousAt.tendsto.comp hseq_tendsto
    exact ht1.eventually (Metric.ball_mem_nhds _ hε)
  have h2 : ∀ᶠ n in atTop, dist (g₂ (γ (seq n))).1 (g₁ v₀).1 < ε := by
    have ht2 : Tendsto (fun n ↦ (g₂ (γ (seq n))).1) atTop (𝓝 (g₁ v₀).1) := by
      have h0 : (g₂ (γ 0)).1 = (g₁ v₀).1 := by
        simpa [γ, StandardSimplex.lineMap_zero] using congrArg Subtype.val heq_v.symm
      rw [← h0]
      exact (continuous_subtype_val.comp (hg₂c.comp hγc)).continuousAt.tendsto.comp hseq_tendsto
    exact ht2.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hγpos : ∀ w ∈ σ.1, 0 < (γ (seq n)).1 w := by
    intro w hw
    rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have htpos : (0 : ℝ) < (seq n : ℝ) := by change 0 < 1 / ((n : ℝ) + 2); positivity
    have hle : 0 ≤ (1 - (seq n : ℝ)) * v₀.1 w :=
      mul_nonneg (sub_nonneg.mpr (seq n).2.2) (v₀.nonneg w)
    have hlt : 0 < (seq n : ℝ) * b.1 w := mul_pos htpos (stdSimplexBarycenter_pos hσne hw)
    linarith
  obtain ⟨h, hh⟩ := exists_smul_eq_of_proj_eq ((hg₁ (γ (seq n))).trans (hg₂ (γ (seq n))).symm)
  have hstabv : h • g₁ v₀ = g₁ v₀ := hball h (g₁ (γ (seq n))) hn1 (hh.symm ▸ hn2)
  have hstabt : h • g₁ (γ (seq n)) = g₁ (γ (seq n)) := (htop (γ (seq n)) hγpos h).mpr hstabv
  exact lift_eq_of_eq_at_interior ρ hρ hg₁c hg₂c hg₁ hg₂ hstab hγpos (hstabt.symm.trans hh)

/-- Barycentric subdivision preserves `HasStratifiedLifts` and automatically yields
`HasTopVertexIsotropy`, with top vertex equal to the maximal face in each chain. -/
theorem hasStratifiedLifts_and_topVertex_barycentricSubdivision {ι : Type*}
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B} (hL : HasStratifiedLifts L C f) :
    let L' := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L.toPreAbstractSimplicialComplex
    let f' : L'.Realization → B := f ∘ L.barycentricSubdivisionRealizationMap
    HasStratifiedLifts L' C f' ∧ HasTopVertexIsotropy L' C f' := by
  classical
  intro L' f'
  have hface : ∀ (ρ : Face L'),
      ∃ (τ_max : ρ.1) (hmax : ∀ τ ∈ ρ.1, τ ≤ τ_max.1),
        (∀ x : StandardSimplex ρ.1, (∀ u ∈ ρ.1, 0 < x.1 u) →
          ∀ w ∈ τ_max.1.1, 0 < (L.barycentricSubdivisionFaceMap τ_max.1 hmax x).1 w) ∧
        (∀ w ∈ τ_max.1.1,
          0 < (L.barycentricSubdivisionFaceMap τ_max.1 hmax (stdSimplexVertex ρ.1 τ_max)).1 w) := by
    intro ρ
    have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ.2
    obtain ⟨σ, hσmem, hσmax⟩ := hρ.2.exists_isGreatest ρ.1.finite_toSet hρ.1
    refine ⟨⟨σ, hσmem⟩, hσmax, fun x hx w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [L.barycentricSubdivisionFaceMap_apply σ hσmax x w]
      have hσpos : 0 < x.1 σ := hx σ hσmem
      have hterm : 0 < x.1 σ * L.faceBarycenter σ w := by
        rw [faceBarycenter_apply, ite_eq_left hw]
        have hc : (0 : ℝ) < σ.1.card :=
          Nat.cast_pos.mpr (L.isRelLowerSet_faces.prop_of_mem σ.2).card_pos
        exact mul_pos hσpos (inv_pos.mpr hc)
      refine lt_of_lt_of_le hterm ?_
      refine Finset.single_le_sum (f := fun τ ↦ x.1 τ * L.faceBarycenter τ w)
        (fun τ _ ↦ mul_nonneg (x.nonneg τ) (by
          rw [faceBarycenter_apply]; split_ifs <;> positivity)) hσmem
    · rw [L.barycentricSubdivisionFaceMap_apply σ hσmax (stdSimplexVertex ρ.1 ⟨σ, hσmem⟩) w]
      have hsum : (∑ τ ∈ ρ.1, (stdSimplexVertex ρ.1 ⟨σ, hσmem⟩).1 τ * L.faceBarycenter τ w) =
          L.faceBarycenter σ w := by
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hne; simp [hne.symm]
        · intro h; exact absurd hσmem h
      refine lt_of_lt_of_eq ?_ hsum.symm
      rw [faceBarycenter_apply, ite_eq_left hw]
      exact inv_pos.mpr (Nat.cast_pos.mpr (L.isRelLowerSet_faces.prop_of_mem σ.2).card_pos)
  constructor
  · intro ρ
    have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ.2
    obtain ⟨τ_max, hmax, hm_int, _⟩ := hface ρ
    obtain ⟨g, hg_proj, hg_imm, hg_stab⟩ := hL τ_max.1
    let m := L.barycentricSubdivisionFaceMap τ_max.1 hmax
    refine ⟨g ∘ m, fun x ↦ ?_, ?_, fun x y hx hy h ↦ ?_⟩
    · simp only [Function.comp_apply, f']
      rw [hg_proj]
      exact congrArg f
        (congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ τ_max.1 hmax) x).symm
    · refine hg_imm.comp_linear
        (Fintype.linearCombination ℝ fun (τ : ρ.1) (b : τ_max.1.1) ↦ L.faceBarycenter τ.1 b.1)
        (fun x ↦ funext fun b ↦ ?_) (fun v _ hv ↦ ?_)
      · simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact (L.barycentricSubdivisionFaceMap_apply τ_max.1 hmax x b).trans
          (Finset.sum_coe_sort _ fun τ ↦ x.1 τ * L.faceBarycenter τ b).symm
      · funext τ
        refine Fintype.linearIndependent_iff.mp (linearIndepOn_faceBarycenter L hρ.2) v ?_ τ
        ext b
        rw [Finset.sum_apply']
        by_cases hb : b ∈ τ_max.1.1
        · have hvb := congrFun hv ⟨b, hb⟩
          simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at hvb
          simp only [Finsupp.smul_apply, smul_eq_mul]
          exact hvb
        · refine Finset.sum_eq_zero fun u _ ↦ ?_
          have hbu : b ∉ u.1.1 := fun hbu ↦ hb (hmax u.1 u.2 hbu)
          simp [hbu]
    · exact hg_stab (m x) (m y) (hm_int x hx) (hm_int y hy) h
  · intro ρ
    obtain ⟨τ_max, hmax, hm_int, hm_top⟩ := hface ρ
    obtain ⟨g₀, hg₀_proj, hg₀_imm, hg₀_stab⟩ := hL τ_max.1
    let m := L.barycentricSubdivisionFaceMap τ_max.1 hmax
    have hm_cont : Continuous m := L.continuous_barycentricSubdivisionFaceMap τ_max.1 hmax
    have hg₀_cont : Continuous g₀ := continuous_induced_rng.mpr hg₀_imm.continuous
    have hg₁_proj : ∀ x, C.proj ((g₀ ∘ m) x) = f' (L'.faceInclusion ρ x) := fun x ↦ by
      simp only [Function.comp_apply, f']
      rw [hg₀_proj]
      exact congrArg f
        (congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ τ_max.1 hmax) x).symm
    refine ⟨τ_max, fun g hg_cont hg_proj x hx h ↦ ?_⟩
    obtain ⟨k, rfl⟩ := exists_smul_eq_lift ρ_act hρ_act (hg₀_cont.comp hm_cont) hg_cont
      hg₁_proj hg_proj (fun a b ha hb ↦ hg₀_stab (m a) (m b) (hm_int a ha) (hm_int b hb))
    rw [smul_conj_fix_iff, smul_conj_fix_iff]
    exact hg₀_stab (m x) (m (stdSimplexVertex ρ.1 τ_max)) (hm_int x hx) hm_top (k⁻¹ * h * k)

end SimplexLifts

/-! ### 3. Preservation of Star Immersions and Lifted `G`-Simplicial Complexes -/

section LiftedComplex

/-- An injective linear subdivision of an injective `C^n` star immersion is again an injective
`C^n` star immersion (`1 ≤ n`). -/
theorem isStarImmersion_comp_linear_subdivision {ι κ E : Type*} [Fintype ι] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {n : WithTop ℕ∞} {f : K.Realization → E} (hf_star : TauCeti.IsStarImmersion n f)
    (hn : 1 ≤ n) (hf_inj : Function.Injective f)
    {φ : L.Realization → K.Realization} (hφ_inj : Function.Injective φ)
    (hφ_lin : L.secantMap (fun x ↦ ((φ x).1 : ι → ℝ)) = fun x ↦ ((φ x).1 : ι → ℝ))
    (hφ_face : ∀ ρ : Face L, ∃ σ : Face K,
      ∀ x : StandardSimplex ρ.1, (φ (L.faceInclusion ρ x)).1.support ⊆ σ.1) :
    TauCeti.IsStarImmersion n (f ∘ φ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨δ, hδ, hpert⟩ := hf_star.exists_pos_forall_isStarImmersion_and_injective hn hf_inj
  let p : L.Realization → (ι → ℝ) := fun x ↦ ((φ x).1 : ι → ℝ)
  have hp_inj : Function.Injective p := fun x y hxy ↦
    hφ_inj (Subtype.ext (DFunLike.coe_injective hxy))
  have hp_star : TauCeti.IsStarImmersion 1 p := by
    dsimp only [p]
    rw [← hφ_lin]
    exact isStarImmersion_secantMap (hφ_lin.symm ▸ hp_inj)
  have hp_sep := hp_star.exists_pos_mul_norm_sub_le_norm_sub le_rfl
  refine (hpert hφ_inj hp_sep hn (fun ρ ↦ ?_) (fun x y ↦ by
    simp [mul_nonneg hδ.le (norm_nonneg _)])).1
  obtain ⟨σ, hρσ⟩ := hφ_face ρ
  obtain ⟨F, hFg, hFcont, -⟩ :=
    TauCeti.isSimplexImmersion_iff.mp (hf_star.isSimplexImmersion σ)
  let A : (ρ.1 → ℝ) →ₗ[ℝ] (σ.1 → ℝ) :=
    Fintype.linearCombination ℝ fun (u : ρ.1) (v : σ.1) ↦ (φ (L.vertex u.1)).1 v.1
  refine ⟨F ∘ A, fun x ↦ ?_, ?_⟩
  · let y : StandardSimplex σ.1 := by
      refine ⟨(φ (L.faceInclusion ρ x)).1, ?_⟩
      rw [Finset.coe_image, mem_standardSimplex_iff]
      exact ⟨Realization.nonneg K _, Realization.sum_eq_one K _, hρσ x⟩
    have hy : K.faceInclusion σ y = φ (L.faceInclusion ρ x) := Subtype.ext (faceInclusion_val K σ y)
    have hAx : A (fun u ↦ x.1 u.1) = fun v : σ.1 ↦ y.1 v.1 := by
      ext v
      have hsec := congrFun (congrFun hφ_lin (L.faceInclusion ρ x)) v.1
      rw [secantMap_faceInclusion, Finset.sum_apply] at hsec
      simp only [A, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        y] at hsec ⊢
      exact hsec
    rw [Function.comp_apply, hAx, hFg y, Function.comp_apply, Function.comp_apply, hy]
  · refine (contMDiffOn_iff_contDiffOn.mp hFcont).comp A.toContinuousLinearMap.contDiff.contDiffOn
      fun c hc ↦ ?_
    rw [← Finset.range_standardSimplex_coordinates] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    let y : StandardSimplex σ.1 := by
      refine ⟨(φ (L.faceInclusion ρ x)).1, ?_⟩
      rw [Finset.coe_image, mem_standardSimplex_iff]
      exact ⟨Realization.nonneg K _, Realization.sum_eq_one K _, hρσ x⟩
    refine ⟨y, ?_⟩
    ext v
    have hsec := congrFun (congrFun hφ_lin (L.faceInclusion ρ x)) v.1
    rw [secantMap_faceInclusion, Finset.sum_apply] at hsec
    simp only [A, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      y] at hsec ⊢
    exact hsec.symm

/-- Barycentric subdivision preserves injective `C^n` star immersions (`1 ≤ n`). -/
theorem isStarImmersion_comp_barycentricSubdivision {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : AbstractSimplicialComplex ι} {n : WithTop ℕ∞} {f : K.Realization → E}
    (hf_star : TauCeti.IsStarImmersion n f) (hn : 1 ≤ n) (hf_inj : Function.Injective f) :
    TauCeti.IsStarImmersion n (f ∘ K.barycentricSubdivisionRealizationMap) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hφ_inj : Function.Injective K.barycentricSubdivisionRealizationMap := fun x y h ↦
    K.barycentricSubdivisionRealizationHomeomorph.injective
      (by simpa [barycentricSubdivisionRealizationHomeomorph_apply] using h)
  refine isStarImmersion_comp_linear_subdivision hf_star hn hf_inj hφ_inj ?_ ?_
  · refine secantMap_eq_self_iff.mpr fun ρ x ↦ ?_
    ext v
    rw [Finset.sum_apply, barycentricSubdivisionRealizationMap_val, faceInclusion_val,
      barycentricSubdivisionLinearMap_apply]
    simp only [Pi.smul_apply, smul_eq_mul, barycentricSubdivisionRealizationMap_vertex]
    rw [Finset.sum_coe_sort ρ.1 fun τ ↦ x.1 τ * K.faceBarycenter τ v]
    simp_rw [faceBarycenter_apply]
    refine Finset.sum_subset (StandardSimplex.support_subset x) (fun τ _ hτ ↦ ?_)
    simp [Finsupp.notMem_support_iff.mp hτ]
  · intro ρ
    have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ.2
    obtain ⟨σ, -, hσmax⟩ := hρ.2.exists_isGreatest ρ.1.finite_toSet hρ.1
    refine ⟨σ, fun x ↦ ?_⟩
    have heq := congrFun (K.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ σ hσmax) x
    change (K.barycentricSubdivisionRealizationMap
      ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).faceInclusion ρ x)).1.support ⊆ σ.1
    rw [show K.barycentricSubdivisionRealizationMap _ =
      K.faceInclusion σ (K.barycentricSubdivisionFaceMap σ hσmax x) from heq, faceInclusion_val]
    exact StandardSimplex.support_subset _

private lemma mapDomain_apply_sum {α β : Type*} [DecidableEq β] (f : α → β) (x : α →₀ ℝ) (b : β) :
    Finsupp.mapDomain f x b = ∑ a ∈ x.support with f a = b, x a := by
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]

private lemma mapDomain_nonneg {α β : Type*} (f : α → β) {x : α →₀ ℝ} (hx : ∀ a, 0 ≤ x a)
    (b : β) : 0 ≤ Finsupp.mapDomain f x b := by
  classical
  rw [mapDomain_apply_sum]
  exact Finset.sum_nonneg fun a _ ↦ hx a

variable {B : Type*} [TopologicalSpace B] {dim : ℕ}

/-- A vertex of the lifted `G`-simplicial complex over an orbifold chart `C`: a vertex `v` of `L`
together with a lift `y ∈ C.chartSet` of `f (L.vertex v)`. -/
structure LiftedVertex {ι : Type*} (L : AbstractSimplicialComplex ι) (C : OrbifoldChart B dim)
    (f : L.Realization → B) where
  /-- The underlying vertex of `L`. -/
  vertex : ι
  /-- The chart lift of `f (L.vertex vertex)`. -/
  point : C.chartSet
  /-- Projection compatibility `C.proj point = f (L.vertex vertex)`. -/
  proj_eq : C.proj point = f (L.vertex vertex)

private theorem liftedVertex_ext {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} {u₁ u₂ : LiftedVertex L C f}
    (hv : u₁.vertex = u₂.vertex) (hp : u₁.point = u₂.point) : u₁ = u₂ := by
  cases u₁; cases u₂; cases hv; cases hp; rfl

/-- The `C.IsotropyGroup`-action on `LiftedVertex L C f`, acting on the chart coordinate. -/
instance {ι : Type*} (L : AbstractSimplicialComplex ι) (C : OrbifoldChart B dim)
    (f : L.Realization → B) : MulAction C.IsotropyGroup (LiftedVertex L C f) where
  smul g u := ⟨u.vertex, g • u.point, by rw [C.proj_smul, u.proj_eq]⟩
  one_smul u := by
    rcases u with ⟨v, y, h⟩
    change LiftedVertex.mk v ((1 : C.IsotropyGroup) • y) _ = LiftedVertex.mk v y h
    congr 1; exact one_smul _ _
  mul_smul g₁ g₂ u := by
    rcases u with ⟨v, y, h⟩
    change LiftedVertex.mk v ((g₁ * g₂) • y) _ = LiftedVertex.mk v (g₁ • (g₂ • y)) _
    congr 1; exact mul_smul _ _ _

@[simp]
theorem liftedVertex_smul_fst {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (k : C.IsotropyGroup) (u : LiftedVertex L C f) : (k • u).vertex = u.vertex := rfl

@[simp]
theorem liftedVertex_smul_snd {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (k : C.IsotropyGroup) (u : LiftedVertex L C f) : (k • u).point = k • u.point := rfl

/-- If `ι` is finite and `L` has stratified lifts over `C`, then `LiftedVertex L C f` is finite. -/
theorem liftedVertex_finite {ι : Type*} [Finite ι] {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (hL : HasStratifiedLifts L C f) : Finite (LiftedVertex L C f) := by
  have hbase : ∀ v : ι, ∃ y : C.chartSet, C.proj y = f (L.vertex v) := fun v ↦ by
    obtain ⟨g, hg, -, -⟩ := hL ⟨{v}, L.singleton_mem v⟩
    refine ⟨g (stdSimplexVertex {v} ⟨v, Finset.mem_singleton_self v⟩), ?_⟩
    rw [hg, faceInclusion_stdSimplexVertex]
  choose y₀ hy₀ using hbase
  have hmap : ∀ u : LiftedVertex L C f, ∃ g : C.IsotropyGroup, g • y₀ u.vertex = u.point := fun u ↦
    exists_smul_eq_of_proj_eq ((hy₀ u.vertex).trans u.proj_eq.symm)
  choose g₀ hg₀ using hmap
  refine Finite.of_injective (fun u : LiftedVertex L C f ↦ (u.vertex, g₀ u)) ?_
  intro u₁ u₂ heq
  have hv : u₁.vertex = u₂.vertex := (Prod.mk.inj heq).1
  have hg : g₀ u₁ = g₀ u₂ := (Prod.mk.inj heq).2
  exact liftedVertex_ext hv (by rw [← hg₀ u₁, ← hg₀ u₂, hv, hg])

private lemma continuous_finset_sum_real {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (g : α → X → ℝ) (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, g b x) = fun x ↦ g a x + ∑ b ∈ s, g b x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- The vertex-lifting finset associated to a continuous simplex lift `g : Δ^σ → C.chartSet`. -/
private noncomputable def liftedFaceFinset {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} (σ : Face L)
    (g : StandardSimplex σ.1 → C.chartSet)
    (hg : ∀ x, C.proj (g x) = f (L.faceInclusion σ x)) :
    Finset (LiftedVertex L C f) :=
  σ.1.attach.map
    ⟨fun v ↦ ⟨v.1, g (stdSimplexVertex σ.1 v), by rw [hg, faceInclusion_stdSimplexVertex]⟩,
     fun _ _ h ↦ Subtype.ext (congrArg (fun u : LiftedVertex L C f ↦ u.vertex) h)⟩

private lemma mem_liftedFaceFinset {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} {σ : Face L}
    {g : StandardSimplex σ.1 → C.chartSet}
    {hg : ∀ x, C.proj (g x) = f (L.faceInclusion σ x)} {u : LiftedVertex L C f} :
    u ∈ liftedFaceFinset σ g hg ↔
      ∃ v : σ.1, u = ⟨v.1, g (stdSimplexVertex σ.1 v),
        by rw [hg, faceInclusion_stdSimplexVertex]⟩ := by
  simp only [liftedFaceFinset, Finset.mem_map, Finset.mem_attach, true_and, eq_comm]
  rfl

private lemma liftedFaceFinset_image_fst {ι : Type*} [DecidableEq ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
    (σ : Face L) (g : StandardSimplex σ.1 → C.chartSet)
    (hg : ∀ x, C.proj (g x) = f (L.faceInclusion σ x)) :
    (liftedFaceFinset σ g hg).image (fun u ↦ u.vertex) = σ.1 := by
  ext v
  simp only [Finset.mem_image, mem_liftedFaceFinset]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact w.2
  · intro hv; exact ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩

private lemma liftedFaceFinset_card {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} (σ : Face L)
    (g : StandardSimplex σ.1 → C.chartSet)
    (hg : ∀ x, C.proj (g x) = f (L.faceInclusion σ x)) :
    (liftedFaceFinset σ g hg).card = σ.1.card := by
  rw [liftedFaceFinset, Finset.card_map, Finset.card_attach]

/-- Canonical inclusion of standard simplices for a subface `τ ⊆ σ`. -/
private noncomputable def stdSimplexInclusion {ι : Type*} {τ σ : Finset ι} (h : τ ⊆ σ) :
    StandardSimplex τ → StandardSimplex σ :=
  fun x ↦ ⟨x.1, by
    classical exact convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image h)) x.2⟩

private lemma continuous_stdSimplexInclusion {ι : Type*} {τ σ : Finset ι} (h : τ ⊆ σ) :
    Continuous (stdSimplexInclusion h) :=
  continuous_induced_rng.mpr continuous_induced_dom

/-- The lifted `G`-simplicial complex over an orbifold chart `C`: its simplices are the vertex
sets of continuous lifts `g : Δ^σ → C.chartSet` of faces `σ` of `L`. -/
noncomputable def liftedComplex {ι : Type*} (L : AbstractSimplicialComplex ι)
    (C : OrbifoldChart B dim) (f : L.Realization → B) :
    AbstractSimplicialComplex (LiftedVertex L C f) where
  faces := {s_l | ∃ (σ : Face L) (g : StandardSimplex σ.1 → C.chartSet)
    (hg : ∀ x, C.proj (g x) = f (L.faceInclusion σ x)),
    Continuous g ∧ s_l = liftedFaceFinset σ g hg}
  isRelLowerSet_faces := by
    classical
    rintro s_l ⟨σ, g, hg, hgc, rfl⟩
    refine ⟨?_, fun t_l ht_ls_l ht_lne ↦ ?_⟩
    · obtain ⟨v, hv⟩ := L.isRelLowerSet_faces.prop_of_mem σ.2
      exact ⟨_, mem_liftedFaceFinset.mpr ⟨⟨v, hv⟩, rfl⟩⟩
    · let τ : Finset ι := t_l.image (fun u ↦ u.vertex)
      have hτσ : τ ⊆ σ.1 := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨w, rfl⟩ := mem_liftedFaceFinset.mp (ht_ls_l hu)
        exact w.2
      have hτne : τ.Nonempty := ht_lne.image _
      let τFace : Face L := ⟨τ, (L.isRelLowerSet_faces σ.2).2 hτσ hτne⟩
      let gτ : StandardSimplex τFace.1 → C.chartSet := g ∘ stdSimplexInclusion hτσ
      have hgτ : ∀ x, C.proj (gτ x) = f (L.faceInclusion τFace x) := fun x ↦ by
        simp only [gτ, Function.comp_apply]
        rw [hg]
        congr 1
        exact Subtype.ext (by rw [faceInclusion_val, faceInclusion_val]; rfl)
      refine ⟨τFace, gτ, hgτ, hgc.comp (continuous_stdSimplexInclusion hτσ), ?_⟩
      ext u
      rw [mem_liftedFaceFinset]
      constructor
      · intro hu
        obtain ⟨w, rfl⟩ := mem_liftedFaceFinset.mp (ht_ls_l hu)
        have hwτ : w.1 ∈ τ := Finset.mem_image.mpr ⟨_, hu, rfl⟩
        refine ⟨⟨w.1, hwτ⟩, liftedVertex_ext rfl ?_⟩
        have hval : stdSimplexInclusion hτσ (stdSimplexVertex τFace.1 ⟨w.1, hwτ⟩) =
            stdSimplexVertex σ.1 w := Subtype.ext rfl
        simp [gτ, hval]
      · rintro ⟨w, rfl⟩
        obtain ⟨u₀, hu₀, hu₀w⟩ := Finset.mem_image.mp w.2
        obtain ⟨w', hw'⟩ := mem_liftedFaceFinset.mp (ht_ls_l hu₀)
        have hww' : w.1 = w'.1 := hu₀w.symm.trans (congrArg (fun z ↦ z.vertex) hw')
        have hval : stdSimplexInclusion hτσ (stdSimplexVertex τFace.1 w) =
            stdSimplexVertex σ.1 w' := Subtype.ext (by simp [stdSimplexInclusion, hww'])
        have hu_eq : (⟨w.1, gτ (stdSimplexVertex τFace.1 w),
            by rw [hgτ, faceInclusion_stdSimplexVertex]⟩ : LiftedVertex L C f) = u₀ :=
          hw'.symm ▸ liftedVertex_ext hww' (by simp [gτ, hval])
        exact hu_eq ▸ hu₀
  singleton_mem u := by
    classical
    let σ : Face L := ⟨{u.vertex}, L.singleton_mem u.vertex⟩
    let g : StandardSimplex σ.1 → C.chartSet := fun _ ↦ u.point
    have hg : ∀ x, C.proj (g x) = f (L.faceInclusion σ x) := fun x ↦ by
      have hx : x = stdSimplexVertex σ.1 ⟨u.vertex, Finset.mem_singleton_self _⟩ := by
        apply Subtype.ext
        ext w
        by_cases hw : w = u.vertex
        · subst hw
          have hsum := x.sum_eq_one
          rw [Finsupp.sum_of_support_subset _ (StandardSimplex.support_subset x) _
            (fun _ _ ↦ rfl)] at hsum
          simpa [σ] using hsum
        · have hnot : w ∉ x.1.support := fun h ↦
            hw (Finset.mem_singleton.mp (StandardSimplex.support_subset x h))
          rw [Finsupp.notMem_support_iff.mp hnot]
          simp [hw]
      rw [hx, faceInclusion_stdSimplexVertex]
      exact u.proj_eq
    refine ⟨σ, g, hg, continuous_const, ?_⟩
    ext z
    rw [Finset.mem_singleton, mem_liftedFaceFinset]
    constructor
    · rintro rfl; exact ⟨⟨z.vertex, Finset.mem_singleton_self _⟩, liftedVertex_ext rfl rfl⟩
    · rintro ⟨w, rfl⟩; exact liftedVertex_ext (Finset.mem_singleton.mp w.2) rfl

/-- Faces of `liftedComplex L C f` have the same cardinality as their base faces in `L`. -/
theorem liftedComplex_card_le {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} {d : ℕ}
    (hL : ∀ σ ∈ L, σ.card ≤ d) :
    ∀ s_l ∈ liftedComplex L C f, s_l.card ≤ d := by
  rintro s_l ⟨σ, g, hg, -, rfl⟩
  rw [liftedFaceFinset_card]
  exact hL σ.1 σ.2

/-- `liftedComplex L C f` is `C.IsotropyGroup`-invariant. -/
theorem liftedComplex_smul_mem {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (k : C.IsotropyGroup) {s_l : Finset (LiftedVertex L C f)}
    (hs_l : s_l ∈ liftedComplex L C f) :
    s_l.map ⟨(k • ·), MulAction.injective k⟩ ∈ liftedComplex L C f := by
  rcases hs_l with ⟨σ, g, hg, hgc, rfl⟩
  refine ⟨σ, fun x ↦ k • g x, fun x ↦ by rw [C.proj_smul, hg x],
    (continuous_const_smul k).comp hgc, ?_⟩
  ext u
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_liftedFaceFinset]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, rfl⟩

/-- The first-coordinate projection is injective on every face of `liftedComplex L C f`. -/
theorem liftedComplex_fst_injOn {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} {s_l : Finset (LiftedVertex L C f)}
    (hs_l : s_l ∈ liftedComplex L C f) :
    Set.InjOn (fun u : LiftedVertex L C f ↦ u.vertex) (s_l : Set _) := by
  rcases hs_l with ⟨σ, g, hg, -, rfl⟩
  intro u₁ hu₁ u₂ hu₂ heq
  obtain ⟨w₁, rfl⟩ := mem_liftedFaceFinset.mp hu₁; obtain ⟨w₂, rfl⟩ := mem_liftedFaceFinset.mp hu₂
  have hw : w₁ = w₂ := Subtype.ext heq; rw [hw]

/-- Projecting a face of `liftedComplex L C f` onto its first coordinate yields a face of `L`. -/
theorem liftedComplex_image_fst_mem {ι : Type*} [DecidableEq ι] {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} {s_l : Finset (LiftedVertex L C f)}
    (hs_l : s_l ∈ liftedComplex L C f) : s_l.image (fun u ↦ u.vertex) ∈ L := by
  rcases hs_l with ⟨σ, g, hg, -, rfl⟩; rw [liftedFaceFinset_image_fst]; exact σ.2

/-- Every continuous simplex lift of `σ : Face L` produces a face of `liftedComplex L C f`. -/
theorem exists_liftedFace_of_continuous_lift {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} (σ : Face L)
    (g : StandardSimplex σ.1 → C.chartSet) (hgc : Continuous g)
    (hg : ∀ x, C.proj (g x) = f (L.faceInclusion σ x)) :
    ∃ s_l ∈ liftedComplex L C f, ∀ u, u ∈ s_l ↔
      ∃ v : σ.1, u = ⟨v.1, g (stdSimplexVertex σ.1 v),
        by rw [hg, faceInclusion_stdSimplexVertex]⟩ :=
  ⟨liftedFaceFinset σ g hg, ⟨σ, g, hg, hgc, rfl⟩, fun _ ↦ mem_liftedFaceFinset⟩

/-- The simplicial projection `|liftedComplex L C f| → |L|` collapsing the chart coordinate. -/
noncomputable def liftedProj {ι : Type*} (L : AbstractSimplicialComplex ι)
    (C : OrbifoldChart B dim) (f : L.Realization → B) :
    (liftedComplex L C f).Realization → L.Realization := fun x ↦ by
  classical
  let s_l := carrier (liftedComplex L C f) x
  let σ : Face L := Classical.choose s_l.2
  have hσ := Classical.choose_spec (Classical.choose_spec s_l.2)
  refine L.faceInclusion σ ⟨Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1, ?_⟩
  rw [Finset.coe_image, mem_standardSimplex_iff]
  refine ⟨mapDomain_nonneg _ (Realization.nonneg _ x), ?_, ?_⟩
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Realization.sum_eq_one _ x
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    obtain ⟨hg, -, hs_leq⟩ := hσ
    have hus : u ∈ s_l.1 := (carrier_val _ x).symm ▸ hu
    obtain ⟨w, hw⟩ := mem_liftedFaceFinset.mp (hs_leq ▸ hus)
    rw [hw]
    exact w.2

/-- The underlying `Finsupp` of `liftedProj` is `Finsupp.mapDomain (·.vertex)`. -/
theorem liftedProj_val {ι : Type*} (L : AbstractSimplicialComplex ι)
    (C : OrbifoldChart B dim) (f : L.Realization → B)
    (x : (liftedComplex L C f).Realization) :
    (liftedProj L C f x).1 = Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1 := by
  simp only [liftedProj, faceInclusion_val]

/-- `liftedProj` is continuous. -/
theorem liftedProj_continuous {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B} :
    Continuous (liftedProj L C f) := by
  classical
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro s_l
  rcases s_l.2 with ⟨σ, g, hg, -, hs_leq⟩
  have hcomp : liftedProj L C f ∘ (liftedComplex L C f).faceInclusion s_l =
      L.faceInclusion σ ∘ (fun x : StandardSimplex s_l.1 ↦
        ⟨Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1, by
          rw [Finset.coe_image, mem_standardSimplex_iff]
          refine ⟨mapDomain_nonneg _ (fun u ↦ x.nonneg u), ?_, ?_⟩
          · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
            exact x.sum_eq_one
          · intro v hv
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
            obtain ⟨w, hw⟩ := mem_liftedFaceFinset.mp (hs_leq ▸ StandardSimplex.support_subset x hu)
            rw [hw]; exact w.2⟩) := funext fun x ↦ by
    apply Subtype.ext
    rw [Function.comp_apply, Function.comp_apply, liftedProj_val, faceInclusion_val,
      faceInclusion_val]
  rw [hcomp]
  refine (L.continuous_faceInclusion σ).comp (continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_))
  have hval : (fun x : StandardSimplex s_l.1 ↦
      (Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1) v) =
      fun x : StandardSimplex s_l.1 ↦ ∑ u ∈ s_l.1.filter (fun u ↦ u.vertex = v), x.1 u := by
    funext x
    rw [mapDomain_apply_sum]
    refine Finset.sum_subset (Finset.filter_subset_filter _ (StandardSimplex.support_subset x)) ?_
    intro u hu1 hu2
    rw [Finset.mem_filter] at hu1 hu2
    exact Finsupp.notMem_support_iff.mp fun hs ↦ hu2 ⟨hs, hu1.2⟩
  change Continuous (fun x : StandardSimplex s_l.1 ↦
    (Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1) v)
  rw [hval]
  exact continuous_finset_sum_real _ _ fun u _ ↦
    (continuous_apply u).comp continuous_induced_dom

/-- Induced action of `C.IsotropyGroup` on `(liftedComplex L C f).Realization`. -/
noncomputable def liftedRealizationSmul {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (k : C.IsotropyGroup) (x : (liftedComplex L C f).Realization) :
    (liftedComplex L C f).Realization := by
  classical
  let s_l := carrier (liftedComplex L C f) x
  let ks_l : Face (liftedComplex L C f) :=
    ⟨s_l.1.map ⟨(k • ·), MulAction.injective k⟩, liftedComplex_smul_mem k s_l.2⟩
  refine (liftedComplex L C f).faceInclusion ks_l ⟨Finsupp.mapDomain (k • ·) x.1, ?_⟩
  rw [Finset.coe_image, mem_standardSimplex_iff]
  refine ⟨mapDomain_nonneg _ (Realization.nonneg _ x), ?_, ?_⟩
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Realization.sum_eq_one _ x
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    exact Finset.mem_map.mpr ⟨w, (carrier_val _ x).symm ▸ hw, rfl⟩

/-- The underlying `Finsupp` of `liftedRealizationSmul k x` is `Finsupp.mapDomain (k • ·) x.1`. -/
theorem liftedRealizationSmul_val {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (k : C.IsotropyGroup) (x : (liftedComplex L C f).Realization) :
    (liftedRealizationSmul k x).1 = Finsupp.mapDomain (k • ·) x.1 := by
  simp only [liftedRealizationSmul, faceInclusion_val]

/-- `liftedProj` is invariant under `liftedRealizationSmul`. -/
theorem liftedProj_smul {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (k : C.IsotropyGroup) (x : (liftedComplex L C f).Realization) :
    liftedProj L C f (liftedRealizationSmul k x) = liftedProj L C f x := by
  apply Subtype.ext
  rw [liftedProj_val, liftedProj_val, liftedRealizationSmul_val, ← Finsupp.mapDomain_comp]
  rfl

/-- Given `HasStratifiedLifts` and `HasTopVertexIsotropy`, every face `s_l` of `liftedComplex L C f`
determines a unique base face `σ` and a unique continuous lift `g : Δ^σ → C.chartSet`. -/
private theorem liftedComplex_unique_lift {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B}
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    {σ : Face L} {g₁ g₂ : StandardSimplex σ.1 → C.chartSet}
    (hg₁ : ∀ x, C.proj (g₁ x) = f (L.faceInclusion σ x))
    (hg₂ : ∀ x, C.proj (g₂ x) = f (L.faceInclusion σ x))
    (hg₁c : Continuous g₁) (hg₂c : Continuous g₂)
    (heq : liftedFaceFinset σ g₁ hg₁ = liftedFaceFinset σ g₂ hg₂) :
    g₁ = g₂ := by
  obtain ⟨g₀, hg₀_proj, hg₀_imm, hg₀_stab⟩ := hStrat σ
  have hg₀c : Continuous g₀ := continuous_induced_rng.mpr hg₀_imm.continuous
  obtain ⟨k₁, rfl⟩ := exists_smul_eq_lift ρ_act hρ_act hg₀c hg₁c hg₀_proj hg₁ hg₀_stab
  obtain ⟨v_top, hv_top⟩ := hTop σ
  have hv_eq : k₁ • g₀ (stdSimplexVertex σ.1 v_top) = g₂ (stdSimplexVertex σ.1 v_top) := by
    have hmem : (⟨v_top.1, k₁ • g₀ (stdSimplexVertex σ.1 v_top),
        by rw [hg₁, faceInclusion_stdSimplexVertex]⟩ : LiftedVertex L C f) ∈
        liftedFaceFinset σ g₂ hg₂ := by
      rw [← heq]
      exact mem_liftedFaceFinset.mpr ⟨v_top, rfl⟩
    obtain ⟨w, hw⟩ := mem_liftedFaceFinset.mp hmem
    have hvw : w = v_top := Subtype.ext (congrArg (fun u : LiftedVertex L C f ↦ u.vertex) hw).symm
    subst hvw
    exact congrArg (fun u : LiftedVertex L C f ↦ u.point) hw
  refine lift_eq_of_eq_at_top ρ_act hρ_act hg₁c hg₂c hg₁ hg₂ ?_ (hv_top _ hg₁c hg₁) hv_eq
  intro x y hx hy h
  rw [smul_conj_fix_iff, smul_conj_fix_iff]
  exact hg₀_stab x y hx hy (k₁⁻¹ * h * k₁)

/-- For a face `s_l` of `liftedComplex L C f`, its canonical base face `σ` in `L`. -/
private noncomputable def liftedBaseFace {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (s_l : Face (liftedComplex L C f)) : Face L :=
  Classical.choose s_l.2

/-- The unique continuous simplex lift `StandardSimplex (liftedBaseFace s_l).1 → C.chartSet`
associated to a face `s_l` of `liftedComplex L C f`. -/
private noncomputable def liftedFaceMap {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (s_l : Face (liftedComplex L C f)) :
    StandardSimplex (liftedBaseFace s_l).1 → C.chartSet :=
  Classical.choose (Classical.choose_spec s_l.2)

private lemma liftedFaceMap_spec {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (s_l : Face (liftedComplex L C f)) :
    ∃ (hg : ∀ x, C.proj (liftedFaceMap s_l x) = f (L.faceInclusion (liftedBaseFace s_l) x)),
      Continuous (liftedFaceMap s_l) ∧
      s_l.1 = liftedFaceFinset (liftedBaseFace s_l) (liftedFaceMap s_l) hg :=
  Classical.choose_spec (Classical.choose_spec s_l.2)

private lemma liftedBaseFace_eq_image {ι : Type*} [DecidableEq ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
    (s_l : Face (liftedComplex L C f)) :
    (liftedBaseFace s_l).1 = s_l.1.image (fun u ↦ u.vertex) := by
  obtain ⟨hg, -, hs_leq⟩ := liftedFaceMap_spec s_l
  rw [hs_leq, liftedFaceFinset_image_fst]

/-- Coordinate projection `StandardSimplex s_l.1 → StandardSimplex (liftedBaseFace s_l).1`. -/
private noncomputable def liftedFaceCoord {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (s_l : Face (liftedComplex L C f)) (x : StandardSimplex s_l.1) :
    StandardSimplex (liftedBaseFace s_l).1 := by
  classical
  refine ⟨Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1, ?_⟩
  rw [Finset.coe_image, mem_standardSimplex_iff]
  refine ⟨mapDomain_nonneg _ (fun u ↦ x.nonneg u), ?_, ?_⟩
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact x.sum_eq_one
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    rw [liftedBaseFace_eq_image]
    exact Finset.mem_image_of_mem _ (StandardSimplex.support_subset x hu)

private lemma continuous_liftedFaceCoord {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (s_l : Face (liftedComplex L C f)) : Continuous (liftedFaceCoord s_l) := by
  classical
  refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
  have hval : (fun x : StandardSimplex s_l.1 ↦ (liftedFaceCoord s_l x).1 v) =
      fun x : StandardSimplex s_l.1 ↦ ∑ u ∈ s_l.1.filter (fun u ↦ u.vertex = v), x.1 u := by
    funext x
    change (Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1) v = _
    rw [mapDomain_apply_sum]
    refine Finset.sum_subset (Finset.filter_subset_filter _ (StandardSimplex.support_subset x)) ?_
    intro u hu1 hu2
    rw [Finset.mem_filter] at hu1 hu2
    exact Finsupp.notMem_support_iff.mp fun hs ↦ hu2 ⟨hs, hu1.2⟩
  change Continuous (fun x : StandardSimplex s_l.1 ↦ (liftedFaceCoord s_l x).1 v)
  rw [hval]
  exact continuous_finset_sum_real _ _ fun u _ ↦ (continuous_apply u).comp continuous_induced_dom

/-- Global equivariant lift `|liftedComplex L C f| → C.chartSet`. -/
noncomputable def liftedMapChart {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (x : (liftedComplex L C f).Realization) : C.chartSet :=
  let s_l := carrier (liftedComplex L C f) x
  liftedFaceMap s_l (liftedFaceCoord s_l ⟨x.1, mem_convexHull_carrier _ x⟩)

/-- Global equivariant lift `|liftedComplex L C f| → EuclideanSpace ℝ (Fin dim)`. -/
noncomputable def liftedMap {ι : Type*} (L : AbstractSimplicialComplex ι)
    (C : OrbifoldChart B dim) (f : L.Realization → B)
    (x : (liftedComplex L C f).Realization) : EuclideanSpace ℝ (Fin dim) :=
  (liftedMapChart x).1

/-- `liftedMap` is the Euclidean value of `liftedMapChart`. -/
theorem liftedMap_eq_val {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (x : (liftedComplex L C f).Realization) : liftedMap L C f x = (liftedMapChart x).1 := by rfl

/-- `liftedMap` lands inside `C.chartSet`. -/
theorem liftedMap_mem {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (x : (liftedComplex L C f).Realization) : liftedMap L C f x ∈ C.chartSet :=
  (liftedMapChart x).2

/-- `liftedMapChart` lifts `f ∘ liftedProj`. -/
theorem liftedMapChart_proj {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim} {f : L.Realization → B}
    (x : (liftedComplex L C f).Realization) :
    C.proj (liftedMapChart x) = f (liftedProj L C f x) := by
  let s_l := carrier (liftedComplex L C f) x
  obtain ⟨hg, -, -⟩ := liftedFaceMap_spec s_l
  rw [liftedMapChart, hg]
  congr 1

/-- On any closed simplex `s_l`, `liftedMapChart ∘ faceInclusion` equals `liftedFaceMap s_l ∘
liftedFaceCoord s_l`. -/
private lemma liftedMapChart_faceInclusion {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B}
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    (s_l : Face (liftedComplex L C f)) (x : StandardSimplex s_l.1) :
    liftedMapChart ((liftedComplex L C f).faceInclusion s_l x) =
      liftedFaceMap s_l (liftedFaceCoord s_l x) := by
  classical
  let z := (liftedComplex L C f).faceInclusion s_l x
  let t_l := carrier (liftedComplex L C f) z
  have ht_ls_l : t_l.1 ⊆ s_l.1 := by
    rw [carrier_val, faceInclusion_val]
    exact StandardSimplex.support_subset x
  have hbase_sub : (liftedBaseFace t_l).1 ⊆ (liftedBaseFace s_l).1 := by
    rw [liftedBaseFace_eq_image, liftedBaseFace_eq_image]
    exact Finset.image_subset_image ht_ls_l
  obtain ⟨hgτ, hgτc, ht_leq⟩ := liftedFaceMap_spec t_l
  obtain ⟨hgσ, hgσc, hs_leq⟩ := liftedFaceMap_spec s_l
  let g_res : StandardSimplex (liftedBaseFace t_l).1 → C.chartSet :=
    liftedFaceMap s_l ∘ stdSimplexInclusion hbase_sub
  have hg_res : ∀ y, C.proj (g_res y) = f (L.faceInclusion (liftedBaseFace t_l) y) := fun y ↦ by
    simp only [g_res, Function.comp_apply]
    rw [hgσ]
    congr 1
    exact Subtype.ext (by rw [faceInclusion_val, faceInclusion_val]; rfl)
  have hfinset_eq : liftedFaceFinset (liftedBaseFace t_l) (liftedFaceMap t_l) hgτ =
      liftedFaceFinset (liftedBaseFace t_l) g_res hg_res := by
    rw [← ht_leq]
    ext u
    rw [mem_liftedFaceFinset]
    constructor
    · intro hu
      obtain ⟨w, rfl⟩ := mem_liftedFaceFinset.mp (hs_leq ▸ ht_ls_l hu)
      have hwτ : w.1 ∈ (liftedBaseFace t_l).1 := by
        rw [liftedBaseFace_eq_image]
        exact Finset.mem_image.mpr ⟨_, hu, rfl⟩
      refine ⟨⟨w.1, hwτ⟩, liftedVertex_ext rfl ?_⟩
      have hval : stdSimplexInclusion hbase_sub (stdSimplexVertex _ ⟨w.1, hwτ⟩) =
          stdSimplexVertex _ w := Subtype.ext rfl
      simp [g_res, hval]
    · rintro ⟨w, rfl⟩
      have hw_img : w.1 ∈ t_l.1.image (fun z ↦ z.vertex) := liftedBaseFace_eq_image t_l ▸ w.2
      obtain ⟨u₀, hu₀, hu₀w⟩ := Finset.mem_image.mp hw_img
      obtain ⟨w', hw'⟩ := mem_liftedFaceFinset.mp (hs_leq ▸ ht_ls_l hu₀)
      have hww' : w.1 = w'.1 := hu₀w.symm.trans (congrArg (fun z ↦ z.vertex) hw')
      have hval : stdSimplexInclusion hbase_sub (stdSimplexVertex _ w) =
          stdSimplexVertex _ w' := Subtype.ext (by simp [stdSimplexInclusion, hww'])
      have hu_eq : (⟨w.1, g_res (stdSimplexVertex _ w),
          by rw [hg_res, faceInclusion_stdSimplexVertex]⟩ : LiftedVertex L C f) = u₀ :=
        hw'.symm ▸ liftedVertex_ext hww' (by simp [g_res, hval])
      exact hu_eq ▸ hu₀
  have hg_eq : liftedFaceMap t_l = g_res :=
    liftedComplex_unique_lift ρ_act hρ_act hStrat hTop hgτ hg_res hgτc
      (hgσc.comp (continuous_stdSimplexInclusion hbase_sub)) hfinset_eq
  change liftedFaceMap t_l (liftedFaceCoord t_l ⟨z.1, mem_convexHull_carrier _ z⟩) = _
  rw [hg_eq]
  simp only [g_res, Function.comp_apply]
  congr 1
  exact Subtype.ext (by simp [stdSimplexInclusion, liftedFaceCoord, z, faceInclusion_val])

/-- `liftedMap` is continuous. -/
theorem liftedMap_continuous {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B}
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f) :
    Continuous (liftedMap L C f) := by
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro s_l
  have hcomp : liftedMap L C f ∘ (liftedComplex L C f).faceInclusion s_l =
      Subtype.val ∘ liftedFaceMap s_l ∘ liftedFaceCoord s_l :=
    funext fun x ↦
      congrArg Subtype.val (liftedMapChart_faceInclusion ρ_act hρ_act hStrat hTop s_l x)
  rw [hcomp]
  obtain ⟨-, hgc, -⟩ := liftedFaceMap_spec s_l
  exact continuous_subtype_val.comp (hgc.comp (continuous_liftedFaceCoord s_l))

private noncomputable def stdSimplexCast {ι : Type*} {σ τ : Finset ι} (h : σ = τ) :
    StandardSimplex σ → StandardSimplex τ :=
  fun x ↦ ⟨x.1, h ▸ x.2⟩

private lemma stdSimplexCast_vertex {ι : Type*} {σ τ : Finset ι} (h : σ = τ) (v : σ) :
    stdSimplexCast h (stdSimplexVertex σ v) = stdSimplexVertex τ ⟨v.1, h ▸ v.2⟩ :=
  Subtype.ext rfl

/-- `liftedMapChart` is `C.IsotropyGroup`-equivariant. -/
theorem liftedMapChart_smul {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B}
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    (k : C.IsotropyGroup) (x : (liftedComplex L C f).Realization) :
    liftedMapChart (liftedRealizationSmul k x) = k • liftedMapChart x := by
  classical
  let s_l := carrier (liftedComplex L C f) x
  let ks_l : Face (liftedComplex L C f) :=
    ⟨s_l.1.map ⟨(k • ·), MulAction.injective k⟩, liftedComplex_smul_mem k s_l.2⟩
  let kx' : StandardSimplex ks_l.1 := by
    refine ⟨(liftedRealizationSmul k x).1, ?_⟩
    suffices h : (liftedRealizationSmul k x).1 ∈
        convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (ks_l.1 : Set _)) by
      convert h using 2
      ext z; simp
    rw [mem_standardSimplex_iff]
    refine ⟨Realization.nonneg _ _, Realization.sum_eq_one _ _, fun u hu ↦ ?_⟩
    rw [liftedRealizationSmul_val] at hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w, (carrier_val _ x).symm ▸ hw, rfl⟩)
  have hkx_eq : (liftedComplex L C f).faceInclusion ks_l kx' = liftedRealizationSmul k x :=
    Subtype.ext (faceInclusion_val _ _ _)
  rw [← hkx_eq, liftedMapChart_faceInclusion ρ_act hρ_act hStrat hTop ks_l kx']
  have hbase_eq : liftedBaseFace ks_l = liftedBaseFace s_l := by
    apply Subtype.ext
    rw [liftedBaseFace_eq_image, liftedBaseFace_eq_image]
    ext v
    simp only [ks_l, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨k • u, ⟨u, hu, rfl⟩, h⟩
  have hbase_val : (liftedBaseFace ks_l).1 = (liftedBaseFace s_l).1 := congrArg Subtype.val hbase_eq
  obtain ⟨hgσ, hgσc, hs_leq⟩ := liftedFaceMap_spec s_l
  obtain ⟨hgk, hgkc, hks_leq⟩ := liftedFaceMap_spec ks_l
  let g_smul : StandardSimplex (liftedBaseFace ks_l).1 → C.chartSet :=
    fun y ↦ k • liftedFaceMap s_l (stdSimplexCast hbase_val y)
  have hg_smul : ∀ y, C.proj (g_smul y) = f (L.faceInclusion (liftedBaseFace ks_l) y) := fun y ↦ by
    simp only [g_smul]
    rw [C.proj_smul, hgσ]
    congr 1
    exact Subtype.ext (by rw [faceInclusion_val, faceInclusion_val]; rfl)
  have hfinset : liftedFaceFinset (liftedBaseFace ks_l) (liftedFaceMap ks_l) hgk =
      liftedFaceFinset (liftedBaseFace ks_l) g_smul hg_smul := by
    rw [← hks_leq]
    ext u
    simp only [ks_l, hs_leq, Finset.mem_map, Function.Embedding.coeFn_mk, mem_liftedFaceFinset]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨v.1, hbase_val.symm ▸ v.2⟩, liftedVertex_ext rfl rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨⟨v.1, hbase_val ▸ v.2⟩, rfl⟩, liftedVertex_ext rfl rfl⟩
  have hgeq : liftedFaceMap ks_l = g_smul :=
    liftedComplex_unique_lift ρ_act hρ_act hStrat hTop hgk hg_smul hgkc
      ((continuous_const_smul k).comp (hgσc.comp (continuous_induced_rng.mpr
        continuous_induced_dom))) hfinset
  rw [hgeq]
  simp only [g_smul]
  congr 1
  change liftedFaceMap s_l _ = liftedFaceMap s_l _
  congr 1
  apply Subtype.ext
  change Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex)
    (liftedRealizationSmul k x).1 = _
  rw [liftedRealizationSmul_val, ← Finsupp.mapDomain_comp]
  rfl

/-- `liftedMap` is `C.IsotropyGroup`-equivariant with respect to `ρ_act`. -/
theorem liftedMap_smul {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B}
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    (k : C.IsotropyGroup) (x : (liftedComplex L C f).Realization) :
    liftedMap L C f (liftedRealizationSmul k x) = ρ_act k (liftedMap L C f x) := by
  rw [liftedMap, liftedMapChart_smul ρ_act hρ_act hStrat hTop, hρ_act, liftedMap]

/-- `liftedMap` is injective whenever `f` is injective. -/
theorem liftedMap_injective {ι : Type*} {L : AbstractSimplicialComplex ι}
    {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B}
    (hStrat : HasStratifiedLifts L C f)
    (hf_inj : Function.Injective f) :
    Function.Injective (liftedMap L C f) := by
  classical
  intro x y hxy
  have hchart : liftedMapChart x = liftedMapChart y := Subtype.ext hxy
  have hproj : liftedProj L C f x = liftedProj L C f y :=
    hf_inj (by rw [← liftedMapChart_proj x, ← liftedMapChart_proj y, hchart])
  let s_l := carrier (liftedComplex L C f) x
  let t_l := carrier (liftedComplex L C f) y
  have hproj_eq : ∀ (z : (liftedComplex L C f).Realization)
      (u : LiftedVertex L C f), u ∈ (carrier (liftedComplex L C f) z).1 →
      (liftedProj L C f z).1 u.vertex = z.1 u := fun z u hu ↦ by
    rw [liftedProj_val, mapDomain_apply_sum]
    refine Finset.sum_eq_single_of_mem u
      (Finset.mem_filter.mpr ⟨(carrier_val _ z) ▸ hu, rfl⟩) fun w hw hne ↦ ?_
    have hw' := Finset.mem_filter.mp hw
    exact absurd (liftedComplex_fst_injOn (carrier _ z).2 ((carrier_val _ z).symm ▸ hw'.1) hu hw'.2)
      hne
  have hbase_supp : ∀ z : (liftedComplex L C f).Realization,
      (liftedProj L C f z).1.support = (liftedBaseFace (carrier (liftedComplex L C f) z)).1 :=
    fun z ↦ by
      rw [liftedBaseFace_eq_image]
      ext v; simp only [Finsupp.mem_support_iff, Finset.mem_image]
      refine ⟨fun hv ↦ ?_, fun ⟨u, hu, h⟩ ↦ h ▸ by
        rw [hproj_eq z u hu]; exact Finsupp.mem_support_iff.mp ((carrier_val _ z) ▸ hu)⟩
      rw [liftedProj_val] at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
        (Finsupp.mem_support_iff.mpr hv))
      exact ⟨u, (carrier_val _ z).symm ▸ hu, rfl⟩
  have hproj_x_eq := hproj_eq x
  have hproj_y_eq := hproj_eq y
  have hbase_supp_x := hbase_supp x
  have hbase_supp_y := hbase_supp y
  have hbase_eq : liftedBaseFace s_l = liftedBaseFace t_l :=
    Subtype.ext (hbase_supp_x.symm.trans
      ((congrArg (fun z : L.Realization ↦ z.1.support) hproj).trans hbase_supp_y))
  have hbase_val : (liftedBaseFace s_l).1 = (liftedBaseFace t_l).1 := congrArg Subtype.val hbase_eq
  let z₀ : StandardSimplex (liftedBaseFace s_l).1 :=
    liftedFaceCoord s_l ⟨x.1, mem_convexHull_carrier _ x⟩
  have hz₀_int : ∀ v ∈ (liftedBaseFace s_l).1, 0 < z₀.1 v := fun v hv ↦ by
    have hvsupp : v ∈ z₀.1.support := by
      have : z₀.1 = (liftedProj L C f x).1 := (liftedProj_val L C f x).symm
      rw [this, hbase_supp_x]; exact hv
    exact lt_of_le_of_ne (z₀.nonneg v) (Ne.symm (Finsupp.mem_support_iff.mp hvsupp))
  obtain ⟨hgσ, hgσc, hs_leq⟩ := liftedFaceMap_spec s_l
  obtain ⟨hgτ, hgτc, ht_leq⟩ := liftedFaceMap_spec t_l
  let g₂ : StandardSimplex (liftedBaseFace s_l).1 → C.chartSet :=
    fun w ↦ liftedFaceMap t_l (stdSimplexCast hbase_val w)
  have hg₂ : ∀ w, C.proj (g₂ w) = f (L.faceInclusion (liftedBaseFace s_l) w) := fun w ↦ by
    simp only [g₂]; rw [hgτ]; congr 1
    exact Subtype.ext (by rw [faceInclusion_val, faceInclusion_val]; rfl)
  have hg₂c : Continuous g₂ :=
    hgτc.comp (continuous_induced_rng.mpr continuous_induced_dom)
  have heq_z₀ : liftedFaceMap s_l z₀ = g₂ z₀ := by
    have hz_eq : stdSimplexCast hbase_val z₀ =
        liftedFaceCoord t_l ⟨y.1, mem_convexHull_carrier _ y⟩ := by
      apply Subtype.ext
      change (liftedFaceCoord s_l ⟨x.1, _⟩).1 = (liftedFaceCoord t_l ⟨y.1, _⟩).1
      simpa [liftedFaceCoord, ← liftedProj_val] using congrArg Subtype.val hproj
    simp only [g₂, hz_eq]
    exact hchart
  obtain ⟨g₀, hg₀_proj, hg₀_imm, hg₀_stab⟩ := hStrat (liftedBaseFace s_l)
  have hg₀c : Continuous g₀ := continuous_induced_rng.mpr hg₀_imm.continuous
  obtain ⟨k, hk⟩ := exists_smul_eq_lift ρ_act hρ_act hg₀c hgσc hg₀_proj hgσ hg₀_stab
  have hstab_σ : ∀ a b : StandardSimplex (liftedBaseFace s_l).1,
      (∀ v ∈ (liftedBaseFace s_l).1, 0 < a.1 v) → (∀ v ∈ (liftedBaseFace s_l).1, 0 < b.1 v) →
      ∀ h : C.IsotropyGroup, h • liftedFaceMap s_l a = liftedFaceMap s_l a ↔
        h • liftedFaceMap s_l b = liftedFaceMap s_l b := fun a b ha hb h ↦ by
    rw [hk, smul_conj_fix_iff, smul_conj_fix_iff]
    exact hg₀_stab a b ha hb (k⁻¹ * h * k)
  have hgeq : liftedFaceMap s_l = g₂ :=
    lift_eq_of_eq_at_interior ρ_act hρ_act hgσc hg₂c hgσ hg₂ hstab_σ hz₀_int heq_z₀
  have hface_eq : s_l.1 = t_l.1 := by
    rw [hs_leq, ht_leq]
    ext u
    rw [mem_liftedFaceFinset, mem_liftedFaceFinset]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨v.1, hbase_val ▸ v.2⟩, liftedVertex_ext rfl ?_⟩
      simpa only [g₂, stdSimplexCast_vertex] using congrFun hgeq (stdSimplexVertex _ v)
    · rintro ⟨v, rfl⟩
      refine ⟨⟨v.1, hbase_val.symm ▸ v.2⟩, liftedVertex_ext rfl ?_⟩
      simpa only [g₂, stdSimplexCast_vertex] using
        (congrFun hgeq (stdSimplexVertex _ ⟨v.1, hbase_val.symm ▸ v.2⟩)).symm
  apply Subtype.ext
  ext u
  by_cases hu : u ∈ s_l.1
  · have huτ : u ∈ t_l.1 := hface_eq ▸ hu
    rw [← hproj_x_eq u hu, ← hproj_y_eq u huτ, hproj]
  · have huτ : u ∉ t_l.1 := fun h ↦ hu (hface_eq.symm ▸ h)
    rw [Finsupp.notMem_support_iff.mp ((carrier_val _ x).symm ▸ hu),
      Finsupp.notMem_support_iff.mp ((carrier_val _ y).symm ▸ huτ)]

/-- For any face `s_l` of `liftedComplex L C f`, `liftedMapChart ∘ faceInclusion _ s_l` factors
through a stratified lift `g` on `σ = s_l.1.image (·.vertex)` via `mapDomain (·.vertex)`. -/
theorem exists_stratifiedLift_of_liftedFace {ι : Type*} [DecidableEq ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B} (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    (s_l : Face (liftedComplex L C f)) :
    ∃ (σ : Face L) (g : StandardSimplex σ.1 → C.chartSet),
      σ.1 = s_l.1.image (fun u ↦ u.vertex) ∧ (∀ y, C.proj (g y) = f (L.faceInclusion σ y)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g) ∧
      (∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
        ∀ h : C.IsotropyGroup, h • g x = g x ↔ h • g y = g y) ∧
      ∀ (x : StandardSimplex s_l.1) (y : StandardSimplex σ.1),
        y.1 = Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1 →
        liftedMapChart ((liftedComplex L C f).faceInclusion s_l x) = g y := by
  let σ := liftedBaseFace s_l
  obtain ⟨hgσ, hgσc, -⟩ := liftedFaceMap_spec s_l
  obtain ⟨g₀, hg₀_proj, hg₀_imm, hg₀_stab⟩ := hStrat σ
  obtain ⟨k, hk⟩ := exists_smul_eq_lift ρ_act hρ_act
    (continuous_induced_rng.mpr hg₀_imm.continuous) hgσc hg₀_proj hgσ hg₀_stab
  refine ⟨σ, liftedFaceMap s_l, liftedBaseFace_eq_image s_l, hgσ, ?_, fun x y hx hy h ↦ by
    rw [hk, smul_conj_fix_iff, smul_conj_fix_iff]; exact hg₀_stab x y hx hy (k⁻¹ * h * k),
    fun x y hy ↦ (liftedMapChart_faceInclusion ρ_act hρ_act hStrat hTop s_l x).trans
      (congrArg (liftedFaceMap s_l) (Subtype.ext hy.symm))⟩
  have hcomp : Subtype.val ∘ liftedFaceMap s_l = (ρ_act k) ∘ (Subtype.val ∘ g₀) :=
    funext fun z ↦ by simp only [Function.comp_apply, hk, hρ_act]
  rw [hcomp]; obtain ⟨F, hFg, hFc, hFd⟩ := TauCeti.isSimplexImmersion_iff.mp hg₀_imm
  let T := (ρ_act k).toContinuousLinearEquiv
  exact TauCeti.isSimplexImmersion_iff.mpr ⟨T ∘ F, fun z ↦ by simp [hFg, T],
    T.contDiff.contMDiff.comp_contMDiffOn hFc, fun z ↦ let ⟨D, hD, hDinj⟩ := hFd z
      ⟨T.toContinuousLinearMap.comp D, T.hasFDerivAt.hasMFDerivAt.comp_hasMFDerivWithinAt _ hD,
        fun v hv h0 ↦ hDinj v hv (T.injective (by simpa using h0))⟩⟩

end LiftedComplex

end Orbifold

end Geometry

end PaperLib
