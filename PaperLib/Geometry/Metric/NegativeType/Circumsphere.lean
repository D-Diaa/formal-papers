module

public import PaperLib.Geometry.Metric.NegativeType.MConstant
public import PaperLib.Geometry.Metric.NegativeType.SEmbedding

/-!
# Circumspheres of Maximal Measures and the Hamming Cube $M$-Constant

This module establishes the Nickolas--Wolf circumsphere characterization of maximal signed
measures for Euclidean $S$-embeddings, the ambient sphere-projection formula for subsets of
Euclidean spheres, and the explicit Hamming cube $M$-constant formula with witnesses (under standard
Lean axioms):

1. **Nickolas--Wolf circumsphere characterization**: for any Euclidean $S$-embedding
   $\iota : X \to V$ of a nonempty finite metric space into an arbitrary real inner-product space
   $V$, any maximal signed measure $\mu$ places $\iota(X)$ on the circumsphere in
   $\mathrm{aff}(\iota(X))$ centered at $c_\mu = \sum_{x \in X} \mu(\{x\})\,\iota(x)$ of radius
   $\sqrt{M(X)/2}$ (`Metric.IsMaximalMeasure.mem_sphere_of_isSEmbedding`); conversely, any sphere
   containing $\iota(X)$ with center in $\mathrm{aff}(\iota(X))$ yields a maximal measure and
   $M(X) = 2 r^2$ (`Metric.isMaximalMeasure_of_mem_sphere_of_isSEmbedding` and
   `Metric.finiteMConstant_eq_two_mul_radius_sq_of_mem_sphere`).
2. **Ambient sphere projection**: if $\iota(X)$ lies on a sphere of radius $R$ centered at
   $h \in V$, then $M(X) = 2 R^2 - 2\,\mathrm{dist}(h, \mathrm{aff}(\iota(X)))^2$
   (`Metric.finiteMConstant_eq_two_mul_sq_sub_of_isSEmbedding_subset_sphere`), proved via
   finite-dimensional `Submodule.starProjection` without assuming completeness or finite
   dimensionality of $V$.
3. **Hamming cube $M$-constant and witnesses (under standard Lean axioms)**:
   `Metric.hammingCubeSet`,
   `Metric.hammingCubeToEuclidean`, `Metric.hammingCubeSEmbed`, `Metric.hammingHalfVec`, the
   general subset formula $M(X) = n/2 - 2\,\mathrm{dist}(\tfrac{1}{2}\mathbf{1},
   \mathrm{aff}(X))^2$, $M(H_n) = n/2$, the strict $1$-negative bounds
   $2/n \le \langle D^{-1}\mathbf{1}, \mathbf{1}\rangle \le 2$ on affinely independent subsets, and
   concrete witnesses on `Metric.hammingSquareSet`.

## Main declarations

* `Metric.IsMaximalMeasure.mem_sphere_of_isSEmbedding`,
  `Metric.isMaximalMeasure_of_mem_sphere_of_isSEmbedding`,
  `Metric.finiteMConstant_eq_two_mul_radius_sq_of_mem_sphere`.
* `Metric.finiteMConstant_eq_two_mul_sq_sub_of_isSEmbedding_subset_sphere`,
  `Metric.isFiniteMConstant_of_isSEmbedding_subset_sphere`.
* `Metric.hammingCubeSet`, `Metric.hammingSquareSet_eq_hammingCubeSet`,
  `Metric.hammingCubeToEuclidean`, `Metric.hammingCubeSEmbed`,
  `Metric.isSEmbedding_hammingCubeSEmbed`, `Metric.hammingHalfVec`,
  `Metric.dist_hammingCubeSEmbed_hammingHalfVec`.
* `Metric.isFiniteMConstant_of_subset_hammingCubeSet`,
  `Metric.finiteMConstant_eq_of_subset_hammingCubeSet`,
  `Metric.finiteMConstant_hammingCubeSet`, `Metric.mConstant_hammingCubeSet`,
  `Metric.finiteMConstant_eq_half_dim_iff_mem_affineSpan`,
  `Metric.hammingCube_subset_strict_one_neg_inv_sum_bounds`.
* `Metric.hammingHalfVec_two_mem_affineSpan_hammingSquareSet`,
  `Metric.finiteMConstant_hammingSquareSet`, `Metric.mConstant_hammingSquareSet`.
-/

public section

open Matrix MeasureTheory PaperLib
open scoped RealInnerProductSpace

namespace Metric

/-! ### Nickolas--Wolf Circumsphere Characterization -/

section CircumsphereCharacterization

private lemma sum_smul_mem_affineSpan {X V : Type*} [Fintype X] [AddCommGroup V] [Module ℝ V]
    (ι : X → V) {w : X → ℝ} (hw : ∑ x : X, w x = 1) :
    (∑ x : X, w x • ι x) ∈ affineSpan ℝ (Set.range ι) := by
  have hmem := affineCombination_mem_affineSpan hw ι
  rwa [Finset.univ.affineCombination_eq_linear_combination ι w hw] at hmem

/-- **Nickolas--Wolf circumsphere theorem (forward direction)**: for any $S$-embedding
$\iota : X \to V$ of a nonempty finite metric space into a real inner-product space $V$, every
maximal signed measure $\mu$ satisfies $c_\mu = \sum_x \mu(\{x\})\,\iota(x) \in
\mathrm{aff}(\iota(X))$, $\iota(X) \subseteq S(c_\mu, \sqrt{M(X)/2})$, and
`Metric.IsFiniteMConstant X`. -/
theorem IsMaximalMeasure.mem_sphere_of_isSEmbedding {X V : Type*} [MetricSpace X] [Fintype X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : X → V} (hι : IsSEmbedding ι) {μ : SignedMeasure X}
    (hμ : IsMaximalMeasure X μ) :
    (∑ x : X, μ {x} • ι x) ∈ affineSpan ℝ (Set.range ι) ∧
      Set.range ι ⊆
        (⟨∑ x : X, μ {x} • ι x, √(finiteMConstant X / 2)⟩ : EuclideanGeometry.Sphere V) ∧
      IsFiniteMConstant X := by
  have hfin : IsFiniteMConstant X := hμ.isFiniteMConstant
  let α : X → ℝ := discreteSignedMeasure.symm μ
  have hμ_eq : discreteSignedMeasure α = μ := discreteSignedMeasure.apply_symm_apply μ
  have hα_sum : ∑ x : X, α x = 1 := by
    rw [← discreteSignedMeasure_mem_totalMassOneSet_iff α, hμ_eq]
    exact (isMaximalMeasure_iff.mp hμ).1
  have hcenter : (∑ x : X, μ {x} • ι x) ∈ affineSpan ℝ (Set.range ι) := by
    simpa [α] using sum_smul_mem_affineSpan ι hα_sum
  have hsub : Set.range ι ⊆
      (⟨∑ x : X, μ {x} • ι x, √(finiteMConstant X / 2)⟩ : EuclideanGeometry.Sphere V) := by
    rintro _ ⟨x, rfl⟩
    rw [EuclideanGeometry.Sphere.coe_mk, Metric.mem_sphere, dist_eq_norm]
    have hpot : potential μ x = finiteMConstant X := hμ.potential_eq_finiteMConstant x
    have hpot_sum : potential μ x = ∑ y : X, α y * dist y x := by
      rw [← hμ_eq, potential_discreteSignedMeasure]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [dist_comm]
    have henergy_sum : ∑ y : X, ∑ z : X, α y * α z * dist y z = finiteMConstant X := by
      rw [← energyIntegral_discreteSignedMeasure α, hμ_eq]
      exact hμ.energyIntegral_eq_finiteMConstant
    have hident := hι.sum_dist_eq_norm_sub_centroid_sq_add_half_energy hα_sum x
    rw [← hpot_sum, hpot, henergy_sum] at hident
    have hsq : ‖ι x - ∑ y : X, μ {y} • ι y‖ ^ 2 = finiteMConstant X / 2 := by
      have hα_def : ∀ y : X, α y = μ {y} := discreteSignedMeasure_symm_apply μ
      simp only [hα_def] at hident
      rw [norm_sub_rev]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  exact ⟨hcenter, hsub, hfin⟩

/-- **Nickolas--Wolf circumsphere theorem (explicit affine-combination converse)**: if $\iota(X)$
lies on a sphere `cs : EuclideanGeometry.Sphere V` and $\beta : X \to \mathbb{R}$ represents
`cs.center` as an affine combination of $\iota$, then `discreteSignedMeasure β` is maximal,
`Metric.IsFiniteMConstant X` holds, `cs.radius = √(finiteMConstant X / 2)`, and
`finiteMConstant X = 2 * cs.radius ^ 2`. -/
theorem isMaximalMeasure_of_mem_sphere_of_isSEmbedding {X V : Type*} [MetricSpace X] [Fintype X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : X → V} (hι : IsSEmbedding ι)
    {cs : EuclideanGeometry.Sphere V} (hsub : Set.range ι ⊆ (cs : Set V)) {β : X → ℝ}
    (hβ_sum : ∑ x : X, β x = 1) (hβ_center : ∑ x : X, β x • ι x = cs.center) :
    IsMaximalMeasure X (discreteSignedMeasure β) ∧ IsFiniteMConstant X ∧
      cs.radius = √(finiteMConstant X / 2) ∧ finiteMConstant X = 2 * cs.radius ^ 2 := by
  have h1neg : IsPNegativeType X 1 := hι.isPNegativeType_one
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hr_nonneg : 0 ≤ cs.radius := by
    rw [← EuclideanGeometry.mem_sphere.mp (hsub (Set.mem_range_self x₀))]
    exact dist_nonneg
  let μ := discreteSignedMeasure β
  have hmem : μ ∈ totalMassOneSet X := (discreteSignedMeasure_mem_totalMassOneSet_iff β).mpr hβ_sum
  let C : ℝ := cs.radius ^ 2 + (1 / 2 : ℝ) * energyIntegral μ
  have hpot : ∀ x : X, potential μ x = C := by
    intro x
    have hx : ‖cs.center - ι x‖ = cs.radius := by
      rw [← dist_eq_norm, dist_comm, ← EuclideanGeometry.mem_sphere]
      exact hsub (Set.mem_range_self x)
    have hpot_sum : potential μ x = ∑ y : X, β y * dist y x := by
      rw [potential_discreteSignedMeasure]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [dist_comm]
    rw [hpot_sum, hι.sum_dist_eq_norm_sub_centroid_sq_add_half_energy hβ_sum x, hβ_center, hx,
      ← energyIntegral_discreteSignedMeasure β]
  obtain ⟨hmax, hfin, hM_eq⟩ := isMaximalMeasure_of_potential_eq_const h1neg hmem hpot
  have henergy : energyIntegral μ = finiteMConstant X := hmax.energyIntegral_eq_finiteMConstant
  have hM : finiteMConstant X = 2 * cs.radius ^ 2 := by
    dsimp only [C] at hM_eq
    rw [henergy] at hM_eq
    linarith
  have hr : cs.radius = √(finiteMConstant X / 2) := by
    rw [hM, show 2 * cs.radius ^ 2 / 2 = cs.radius ^ 2 by ring, Real.sqrt_sq hr_nonneg]
  exact ⟨hmax, hfin, hr, hM⟩

/-- **Nickolas--Wolf circumsphere theorem (affine-hull converse)**: if $\iota : X \to V$ is an
$S$-embedding of a nonempty finite metric space whose image lies on a sphere `cs` with
`cs.center ∈ affineSpan ℝ (Set.range ι)`, then `Metric.IsFiniteMConstant X` holds,
`finiteMConstant X = 2 * cs.radius ^ 2`, `cs.radius = √(finiteMConstant X / 2)`, and a maximal
signed measure exists. -/
theorem finiteMConstant_eq_two_mul_radius_sq_of_mem_sphere {X V : Type*} [MetricSpace X] [Finite X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : X → V} (hι : IsSEmbedding ι)
    {cs : EuclideanGeometry.Sphere V} (hcenter : cs.center ∈ affineSpan ℝ (Set.range ι))
    (hsub : Set.range ι ⊆ (cs : Set V)) :
    IsFiniteMConstant X ∧ finiteMConstant X = 2 * cs.radius ^ 2 ∧
      cs.radius = √(finiteMConstant X / 2) ∧ ∃ μ : SignedMeasure X, IsMaximalMeasure X μ := by
  classical
  have hft : Fintype X := Fintype.ofFinite X
  rw [mem_affineSpan_iff_eq_affineCombination] at hcenter
  obtain ⟨s, w, hw, hcomb⟩ := hcenter
  let β : X → ℝ := fun x ↦ if x ∈ s then w x else 0
  have hβ_sum : ∑ x : X, β x = 1 := by
    simpa [β, Finset.sum_ite_mem, Finset.univ_inter] using hw
  have hβ_center : ∑ x : X, β x • ι x = cs.center := by
    rw [hcomb, s.affineCombination_eq_linear_combination ι w hw]
    simp only [β, ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp) fun x _ ↦ rfl
  obtain ⟨hmax, hfin, hr, hM⟩ :=
    isMaximalMeasure_of_mem_sphere_of_isSEmbedding hι hsub hβ_sum hβ_center
  exact ⟨hfin, hM, hr, discreteSignedMeasure β, hmax⟩

end CircumsphereCharacterization

/-! ### Ambient Sphere Projection -/

section AmbientSphereProjection

private lemma exists_proj_mem_affineSpan_of_finite {X V : Type*} [Finite X] [Nonempty X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : X → V) (h : V) :
    ∃ c ∈ affineSpan ℝ (Set.range ι),
      (∀ u ∈ affineSpan ℝ (Set.range ι), ⟪h - c, u - c⟫ = 0) ∧
        Metric.infDist h (affineSpan ℝ (Set.range ι) : Set V) = dist h c := by
  let Z : AffineSubspace ℝ V := affineSpan ℝ (Set.range ι)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let y₀ : V := ι x₀
  have hy₀ : y₀ ∈ Z := subset_affineSpan ℝ (Set.range ι) (Set.mem_range_self x₀)
  have hZdir : Z.direction = Submodule.span ℝ ((fun y ↦ y -ᵥ y₀) '' Set.range ι) := by
    rw [show Z = affineSpan ℝ (Set.range ι) from rfl, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self x₀)]
  have hfd : FiniteDimensional ℝ Z.direction := by
    rw [hZdir]
    exact FiniteDimensional.span_of_finite ℝ ((Set.finite_range ι).image _)
  have hcomp : CompleteSpace Z.direction := FiniteDimensional.completeSpace ℝ Z.direction
  let c : V := y₀ + Z.direction.starProjection (h - y₀)
  have hc_mem : c ∈ Z := by
    dsimp only [c]
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (Z.direction.starProjection_apply_mem _) hy₀
  have horth : ∀ u ∈ Z, ⟪h - c, u - c⟫ = 0 := by
    intro u hu
    have hdiff : u - c ∈ Z.direction := by
      have hu0 : u - y₀ ∈ Z.direction := Z.vsub_mem_direction hu hy₀
      rw [show u - c = (u - y₀) - Z.direction.starProjection (h - y₀) by dsimp only [c]; abel]
      exact Z.direction.sub_mem hu0 (Z.direction.starProjection_apply_mem _)
    have hmem_orth : h - c ∈ Z.directionᗮ := by
      rw [show h - c = (h - y₀) - Z.direction.starProjection (h - y₀) by dsimp only [c]; abel]
      exact Submodule.sub_starProjection_mem_orthogonal (h - y₀)
    exact (Submodule.mem_orthogonal' Z.direction (h - c)).mp hmem_orth (u - c) hdiff
  have hinf : Metric.infDist h (Z : Set V) = dist h c := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hc_mem)
      ((Metric.le_infDist ⟨c, hc_mem⟩).mpr fun u hu ↦ ?_)
    have hpyth : dist h u ^ 2 = dist h c ^ 2 + dist c u ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show h - u = (h - c) + (c - u) by abel, norm_add_sq_real,
        show ⟪h - c, c - u⟫ = 0 by
          rw [show c - u = -(u - c) by abel, inner_neg_right, horth u hu, neg_zero],
        mul_zero, add_zero]
    exact le_of_sq_le_sq (by linarith [sq_nonneg (dist c u)]) dist_nonneg
  exact ⟨c, hc_mem, horth, hinf⟩

/-- **Ambient sphere projection (formula)**: if $\iota : X \to V$ is an $S$-embedding of a
nonempty finite metric space into a sphere of radius $R$ centered at $h \in V$, then
`Metric.IsFiniteMConstant X` holds and
$\mathrm{finiteMConstant}\, X = 2 R^2 - 2\,\mathrm{dist}(h, \mathrm{aff}(\iota(X)))^2$. -/
theorem finiteMConstant_eq_two_mul_sq_sub_of_isSEmbedding_subset_sphere {X V : Type*}
    [MetricSpace X] [Finite X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : X → V} (hι : IsSEmbedding ι)
    (h : V) (R : ℝ) (hsub : Set.range ι ⊆ (⟨h, R⟩ : EuclideanGeometry.Sphere V)) :
    IsFiniteMConstant X ∧
      finiteMConstant X =
        2 * R ^ 2 - 2 * Metric.infDist h (affineSpan ℝ (Set.range ι) : Set V) ^ 2 := by
  obtain ⟨c, hc_mem, horth, hinf⟩ := exists_proj_mem_affineSpan_of_finite ι h
  let d : ℝ := Metric.infDist h (affineSpan ℝ (Set.range ι) : Set V)
  let r : ℝ := √(R ^ 2 - d ^ 2)
  have hpyth : ∀ x : X, ‖ι x - c‖ ^ 2 = R ^ 2 - d ^ 2 := by
    intro x
    have hx_sph : dist (ι x) h = R :=
      EuclideanGeometry.mem_sphere.mp (hsub (Set.mem_range_self x))
    have hx_mem : ι x ∈ affineSpan ℝ (Set.range ι) :=
      subset_affineSpan ℝ (Set.range ι) (Set.mem_range_self x)
    have hnorm_x : ‖ι x - h‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hx_sph]
    have hnorm_hc : ‖h - c‖ ^ 2 = d ^ 2 := by dsimp only [d]; rw [← dist_eq_norm, hinf]
    have hadd : ‖ι x - h‖ ^ 2 = ‖ι x - c‖ ^ 2 + ‖h - c‖ ^ 2 := by
      rw [show ι x - h = (ι x - c) + (-(h - c)) by abel, norm_add_sq_real,
        show ⟪ι x - c, -(h - c)⟫ = 0 by
          rw [inner_neg_right, real_inner_comm, horth (ι x) hx_mem, neg_zero],
        mul_zero, add_zero, norm_neg]
    linarith
  have hsub_c : Set.range ι ⊆ (⟨c, r⟩ : EuclideanGeometry.Sphere V) := by
    rintro _ ⟨x, rfl⟩
    rw [EuclideanGeometry.Sphere.coe_mk, Metric.mem_sphere, dist_eq_norm,
      ← Real.sqrt_sq (norm_nonneg _), hpyth x]
  obtain ⟨hfin, hM, _, _⟩ :=
    finiteMConstant_eq_two_mul_radius_sq_of_mem_sphere hι (cs := ⟨c, r⟩) hc_mem hsub_c
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hdiff_nonneg : 0 ≤ R ^ 2 - d ^ 2 := by rw [← hpyth x₀]; exact sq_nonneg _
  refine ⟨hfin, ?_⟩
  rw [hM, Real.sq_sqrt hdiff_nonneg]
  dsimp only [d]
  ring

/-- **Ambient sphere projection (finiteness)**: if an $S$-embedding $\iota : X \to V$ maps into a
sphere of radius $R$ centered at $h \in V$, then `Metric.IsFiniteMConstant X` holds. -/
theorem isFiniteMConstant_of_isSEmbedding_subset_sphere {X V : Type*} [MetricSpace X] [Finite X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : X → V} (hι : IsSEmbedding ι) (h : V) (R : ℝ)
    (hsub : Set.range ι ⊆ (⟨h, R⟩ : EuclideanGeometry.Sphere V)) :
    IsFiniteMConstant X :=
  (finiteMConstant_eq_two_mul_sq_sub_of_isSEmbedding_subset_sphere hι h R hsub).1

end AmbientSphereProjection

/-! ### Hamming Cube $M$-Constant and Witnesses (under standard Lean axioms) -/

section HammingCube

/-- The $n$-dimensional Hamming cube $\{0, 1\}^n \subseteq \ell^1(\mathrm{Fin}\, n)$. -/
def hammingCubeSet (n : ℕ) : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  {p | ∀ i, p i = 0 ∨ p i = 1}

/-- Definitional unfolding of `Metric.hammingCubeSet`. -/
theorem hammingCubeSet_def (n : ℕ) :
    hammingCubeSet n = {p : PiLp 1 (fun _ : Fin n ↦ ℝ) | ∀ i, p i = 0 ∨ p i = 1} := by rfl

/-- Membership characterization for `Metric.hammingCubeSet`. -/
@[simp, grind =]
theorem mem_hammingCubeSet (n : ℕ) (p : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    p ∈ hammingCubeSet n ↔ ∀ i, p i = 0 ∨ p i = 1 := by rfl

/-- Finiteness of the $n$-dimensional Hamming cube `Metric.hammingCubeSet n`. -/
instance (n : ℕ) : Finite (hammingCubeSet n) := by
  classical
  let f : hammingCubeSet n → (Fin n → Bool) := fun p i ↦ decide (p.1 i = 1)
  refine Finite.of_injective f fun p q hpq ↦ ?_
  ext i
  have hpi := congrFun hpq i
  simp only [f, decide_eq_decide] at hpi
  rcases (mem_hammingCubeSet n p.1).mp p.2 i with hp0 | hp1
  · have hq1 : q.1 i ≠ 1 := fun hq ↦ by have := hpi.mpr hq; linarith
    rcases (mem_hammingCubeSet n q.1).mp q.2 i with hq0 | hq1'
    · rw [hp0, hq0]
    · exact False.elim (hq1 hq1')
  · rw [hp1, hpi.mp hp1]

/-- Nonemptiness of the $n$-dimensional Hamming cube `Metric.hammingCubeSet n`, witnessed by `0`. -/
instance (n : ℕ) : Nonempty (hammingCubeSet n) :=
  ⟨⟨0, (mem_hammingCubeSet n 0).mpr fun _ ↦ Or.inl rfl⟩⟩

/-- The four-point Hamming square `Metric.hammingSquareSet` equals `Metric.hammingCubeSet 2`. -/
theorem hammingSquareSet_eq_hammingCubeSet : hammingSquareSet = hammingCubeSet 2 := by
  ext p
  rw [mem_hammingSquareSet, mem_hammingCubeSet]

/-- Coordinatewise linear equivalence identifying $\ell^1(\mathrm{Fin}\, n)$ with Euclidean space
$\mathbb{R}^n = \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, n)$. -/
def hammingCubeToEuclidean (n : ℕ) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

/-- Definitional unfolding of `Metric.hammingCubeToEuclidean`. -/
theorem hammingCubeToEuclidean_def (n : ℕ) :
    hammingCubeToEuclidean n =
      (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm := by
  rfl

/-- Evaluation of `Metric.hammingCubeToEuclidean` at a coordinate `i : Fin n`. -/
@[simp, grind =]
theorem hammingCubeToEuclidean_apply (n : ℕ) (p : PiLp 1 (fun _ : Fin n ↦ ℝ)) (i : Fin n) :
    hammingCubeToEuclidean n p i = p i := by rfl

/-- Evaluation of `(Metric.hammingCubeToEuclidean n).symm` at a coordinate `i : Fin n`. -/
@[simp, grind =]
theorem hammingCubeToEuclidean_symm_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hammingCubeToEuclidean n).symm v i = v i := by rfl

/-- Natural inclusion of the Hamming cube $\{0, 1\}^n \subseteq \ell^1(\mathrm{Fin}\, n)$ into
Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
def hammingCubeSEmbed (n : ℕ) : hammingCubeSet n → EuclideanSpace ℝ (Fin n) :=
  fun p ↦ hammingCubeToEuclidean n p.1

/-- Definitional unfolding of `Metric.hammingCubeSEmbed`. -/
theorem hammingCubeSEmbed_def (n : ℕ) (p : hammingCubeSet n) :
    hammingCubeSEmbed n p = hammingCubeToEuclidean n p.1 := by rfl

/-- Coordinate evaluation of `Metric.hammingCubeSEmbed`. -/
@[simp, grind =]
theorem hammingCubeSEmbed_apply (n : ℕ) (p : hammingCubeSet n) (i : Fin n) :
    hammingCubeSEmbed n p i = p.1 i := by rfl

/-- The natural inclusion of `Metric.hammingCubeSet n` into `EuclideanSpace ℝ (Fin n)` is a
Euclidean $S$-embedding. -/
theorem isSEmbedding_hammingCubeSEmbed (n : ℕ) : IsSEmbedding (hammingCubeSEmbed n) := by
  refine isSEmbedding_iff_norm_sq.mpr fun p q ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Subtype.dist_eq, PiLp.dist_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  simp only [PiLp.sub_apply, hammingCubeSEmbed_apply]
  rcases (mem_hammingCubeSet n p.1).mp p.2 i with hp | hp <;>
    rcases (mem_hammingCubeSet n q.1).mp q.2 i with hq | hq <;>
    simp [hp, hq]

/-- The center $\tfrac{1}{2}\mathbf{1} = (\tfrac{1}{2}, \dots, \tfrac{1}{2}) \in \mathbb{R}^n$
of the circumsphere of the Hamming cube $\{0, 1\}^n$. -/
noncomputable def hammingHalfVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- Definitional unfolding of `Metric.hammingHalfVec`. -/
theorem hammingHalfVec_def (n : ℕ) :
    hammingHalfVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ)) := by rfl

/-- Coordinate evaluation of `Metric.hammingHalfVec`. -/
@[simp, grind =]
theorem hammingHalfVec_apply (n : ℕ) (i : Fin n) : hammingHalfVec n i = 1 / 2 := by rfl

/-- Every vertex of `Metric.hammingCubeSet n` lies at Euclidean distance $\sqrt{n}/2$ from
`Metric.hammingHalfVec n`. -/
theorem dist_hammingCubeSEmbed_hammingHalfVec (n : ℕ) (x : hammingCubeSet n) :
    dist (hammingCubeSEmbed n x) (hammingHalfVec n) = √(n : ℝ) / 2 := by
  have hsq : dist (hammingCubeSEmbed n x) (hammingHalfVec n) ^ 2 = (n : ℝ) / 4 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin n) :
        ‖(hammingCubeSEmbed n x - hammingHalfVec n) i‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hammingCubeSEmbed_apply, hammingHalfVec_apply]
      rcases (mem_hammingCubeSet n x.1).mp x.2 i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [← Real.sqrt_sq dist_nonneg, hsq, show (n : ℝ) / 4 = (n : ℝ) / 2 ^ 2 by norm_num,
    Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_sq (by norm_num)]

private lemma hammingSubset_isSEmbedding {n : ℕ} {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ hammingCubeSet n) :
    IsSEmbedding (fun x : X ↦ hammingCubeToEuclidean n x.1) := by
  have hincl : Isometry (Set.inclusion hX) := fun _ _ ↦ rfl
  exact (isSEmbedding_hammingCubeSEmbed n).comp_isometry hincl

private lemma hammingSubset_range {n : ℕ} (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    Set.range (fun x : X ↦ hammingCubeToEuclidean n x.1) = hammingCubeToEuclidean n '' X := by
  ext v; simp

private lemma hammingSubset_range_subset_sphere {n : ℕ} {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ hammingCubeSet n) :
    Set.range (fun x : X ↦ hammingCubeToEuclidean n x.1) ⊆
      (⟨hammingHalfVec n, √(n : ℝ) / 2⟩ :
        EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin n))) := by
  rintro _ ⟨x, rfl⟩
  rw [EuclideanGeometry.Sphere.coe_mk, Metric.mem_sphere]
  exact dist_hammingCubeSEmbed_hammingHalfVec n ⟨x.1, hX x.2⟩

/-- Every subset $X \subseteq \{0, 1\}^n$ has finite $M$-constant. -/
theorem isFiniteMConstant_of_subset_hammingCubeSet {n : ℕ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ hammingCubeSet n) :
    IsFiniteMConstant X := by
  rcases Set.eq_empty_or_nonempty X with rfl | hXne
  · refine isFiniteMConstant_iff.mpr ⟨0, fun _ ⟨μ, hμ, _⟩ ↦ ?_⟩
    have h0 : μ Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set (∅ : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)))),
        VectorMeasure.empty]
    have h1 := mem_totalMassOneSet.mp hμ
    linarith
  · have hfin_sub : Finite X := Finite.Set.subset (hammingCubeSet n) hX
    have hne : Nonempty X := hXne.to_subtype
    exact isFiniteMConstant_of_isSEmbedding_subset_sphere (hammingSubset_isSEmbedding hX)
      (hammingHalfVec n) (√(n : ℝ) / 2) (hammingSubset_range_subset_sphere hX)

/-- **Hamming cube subset $M$-constant formula**: for any nonempty subset
$X \subseteq \{0, 1\}^n$,
$M(X) = \frac{n}{2} - 2\,\mathrm{dist}\bigl(\tfrac{1}{2}\mathbf{1}, \mathrm{aff}(X)\bigr)^2$. -/
theorem finiteMConstant_eq_of_subset_hammingCubeSet {n : ℕ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ hammingCubeSet n) (hXne : X.Nonempty) :
    finiteMConstant X =
      (n : ℝ) / 2 -
        2 * Metric.infDist (hammingHalfVec n)
          (affineSpan ℝ (hammingCubeToEuclidean n '' X) : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have hfin_sub : Finite X := Finite.Set.subset (hammingCubeSet n) hX
  have hne : Nonempty X := hXne.to_subtype
  have hfor := (finiteMConstant_eq_two_mul_sq_sub_of_isSEmbedding_subset_sphere
    (hammingSubset_isSEmbedding hX) (hammingHalfVec n) (√(n : ℝ) / 2)
    (hammingSubset_range_subset_sphere hX)).2
  rw [hammingSubset_range X, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hfor
  linarith

private lemma hammingHalfVec_mem_affineSpan_hammingCubeSet (n : ℕ) :
    hammingHalfVec n ∈
      affineSpan ℝ (hammingCubeToEuclidean n '' hammingCubeSet n) := by
  let p₀ : PiLp 1 (fun _ : Fin n ↦ ℝ) := 0
  let p₁ : PiLp 1 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 1 fun _ ↦ (1 : ℝ)
  have hp₀ : p₀ ∈ hammingCubeSet n := (mem_hammingCubeSet n p₀).mpr fun _ ↦ Or.inl rfl
  have hp₁ : p₁ ∈ hammingCubeSet n := (mem_hammingCubeSet n p₁).mpr fun _ ↦ Or.inr rfl
  have hline : hammingHalfVec n =
      AffineMap.lineMap (hammingCubeToEuclidean n p₀) (hammingCubeToEuclidean n p₁)
        (1 / 2 : ℝ) := by
    ext i
    simp [AffineMap.lineMap_apply_module, p₀, p₁]
  rw [hline]
  exact AffineMap.lineMap_mem (1 / 2 : ℝ)
    (subset_affineSpan ℝ _ (Set.mem_image_of_mem _ hp₀))
    (subset_affineSpan ℝ _ (Set.mem_image_of_mem _ hp₁))

/-- For every $n \in \mathbb{N}$, `Metric.finiteMConstant (hammingCubeSet n) = (n : ℝ) / 2`. -/
theorem finiteMConstant_hammingCubeSet (n : ℕ) :
    finiteMConstant (hammingCubeSet n) = (n : ℝ) / 2 := by
  have hne : (hammingCubeSet n).Nonempty := ⟨0, (mem_hammingCubeSet n 0).mpr fun _ ↦ Or.inl rfl⟩
  rw [finiteMConstant_eq_of_subset_hammingCubeSet Set.Subset.rfl hne,
    Metric.infDist_zero_of_mem
      (SetLike.mem_coe.mpr (hammingHalfVec_mem_affineSpan_hammingCubeSet n))]
  ring

/-- For every $n \in \mathbb{N}$,
`Metric.mConstant (hammingCubeSet n) = (((n : ℝ) / 2 : ℝ) : EReal)`. -/
theorem mConstant_hammingCubeSet (n : ℕ) :
    mConstant (hammingCubeSet n) = (((n : ℝ) / 2 : ℝ) : EReal) := by
  rw [(isFiniteMConstant_of_subset_hammingCubeSet Set.Subset.rfl).mConstant_eq_coe_finiteMConstant,
    finiteMConstant_hammingCubeSet]

/-- A nonempty subset $X \subseteq \{0, 1\}^n$ attains the full-cube $M$-constant $n / 2$ if and
only if $\tfrac{1}{2}\mathbf{1} \in \mathrm{aff}(X)$. -/
theorem finiteMConstant_eq_half_dim_iff_mem_affineSpan {n : ℕ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ hammingCubeSet n) (hXne : X.Nonempty) :
    finiteMConstant X = (n : ℝ) / 2 ↔
      hammingHalfVec n ∈ affineSpan ℝ (hammingCubeToEuclidean n '' X) := by
  rw [finiteMConstant_eq_of_subset_hammingCubeSet hX hXne]
  refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
  · have hinf0 : Metric.infDist (hammingHalfVec n)
        (affineSpan ℝ (hammingCubeToEuclidean n '' X) : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      have hsq : Metric.infDist (hammingHalfVec n)
          (affineSpan ℝ (hammingCubeToEuclidean n '' X) : Set (EuclideanSpace ℝ (Fin n))) ^ 2 =
          0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have hfin_sub : Finite X := Finite.Set.subset (hammingCubeSet n) hX
    have hne : Nonempty X := hXne.to_subtype
    obtain ⟨c, hc_mem, _, hinf_c⟩ := exists_proj_mem_affineSpan_of_finite
      (fun x : X ↦ hammingCubeToEuclidean n x.1) (hammingHalfVec n)
    rw [hammingSubset_range X] at hc_mem hinf_c
    rw [hinf_c, dist_eq_zero] at hinf0
    rwa [hinf0]
  · rw [Metric.infDist_zero_of_mem (SetLike.mem_coe.mpr hmem)]
    ring

/-- On any affinely independent subset $X \subseteq \{0, 1\}^n$ with $|X| \ge 2$, we have
$n \ge 1$, $\mathrm{IsUnit}(D)$, $\langle D^{-1}\mathbf{1}, \mathbf{1}\rangle = M(X)^{-1}$, and
$\frac{2}{n} \le \langle D^{-1}\mathbf{1}, \mathbf{1}\rangle \le 2$. -/
theorem hammingCube_subset_strict_one_neg_inv_sum_bounds {n : ℕ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ hammingCubeSet n) [Fintype X]
    [DecidableEq X] (hcard : 2 ≤ Fintype.card X)
    (hind : AffineIndependent ℝ (fun x : X ↦ hammingCubeToEuclidean n x.1)) :
    1 ≤ n ∧ IsUnit (MagnitudeHomology.distanceMatrix X) ∧
      (1 : X → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) =
        ((n : ℝ) / 2 -
          2 * Metric.infDist (hammingHalfVec n)
            (affineSpan ℝ (hammingCubeToEuclidean n '' X) : Set (EuclideanSpace ℝ (Fin n))) ^ 2)⁻¹ ∧
      2 / (n : ℝ) ≤ (1 : X → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) ∧
      (1 : X → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) ≤ 2 := by
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    exact hxy (Subtype.ext (by ext i; exact Fin.elim0 i))
  have hNE : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hXne : X.Nonempty := Set.nonempty_coe_sort.mp hNE
  have hstrict : IsStrictPNegativeType X 1 :=
    (hammingSubset_isSEmbedding hX).isStrictPNegativeType_iff_affineIndependent.mpr hind
  have hunit : IsUnit (MagnitudeHomology.distanceMatrix X) :=
    hstrict.isUnit_distanceMatrix hcard
  have hM_eq : finiteMConstant X =
      (((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) ⬝ᵥ 1)⁻¹ :=
    hstrict.finiteMConstant_eq_inv hcard
  have hM_pos : 0 < finiteMConstant X :=
    hstrict.isFiniteMConstant.finiteMConstant_pos_of_two_le_card hcard
  have hM_for := finiteMConstant_eq_of_subset_hammingCubeSet hX hXne
  have hsum_eq : (1 : X → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) =
      (finiteMConstant X)⁻¹ := by
    rw [dotProduct_comm, hM_eq, inv_inv]
  have hinv_formula : (1 : X → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) =
      ((n : ℝ) / 2 - 2 * Metric.infDist (hammingHalfVec n)
        (affineSpan ℝ (hammingCubeToEuclidean n '' X) :
          Set (EuclideanSpace ℝ (Fin n))) ^ 2)⁻¹ := by
    rw [hsum_eq, hM_for]
  have hlb : 2 / (n : ℝ) ≤ (1 : X → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) := by
    have hle_half : finiteMConstant X ≤ (n : ℝ) / 2 := by
      rw [hM_for]
      linarith [sq_nonneg (Metric.infDist (hammingHalfVec n)
        (affineSpan ℝ (hammingCubeToEuclidean n '' X) : Set (EuclideanSpace ℝ (Fin n))))]
    have hinv_le : ((n : ℝ) / 2)⁻¹ ≤ (finiteMConstant X)⁻¹ :=
      inv_anti₀ hM_pos hle_half
    rwa [inv_div, ← hsum_eq] at hinv_le
  have hub : (1 : X → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) ≤ 2 := by
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    let w : EuclideanSpace ℝ (Fin n) :=
      AffineMap.lineMap (hammingCubeToEuclidean n x.1) (hammingCubeToEuclidean n y.1) (1 / 2 : ℝ)
    have hw_mem : w ∈ affineSpan ℝ (hammingCubeToEuclidean n '' X) :=
      AffineMap.lineMap_mem (1 / 2 : ℝ)
        (subset_affineSpan ℝ _ (Set.mem_image_of_mem _ x.2))
        (subset_affineSpan ℝ _ (Set.mem_image_of_mem _ y.2))
    have hne_coord : ∃ i₀ : Fin n, x.1 i₀ ≠ y.1 i₀ := by
      by_contra hall
      push Not at hall
      exact hxy (Subtype.ext (by ext i; exact hall i))
    obtain ⟨i₀, hi₀⟩ := hne_coord
    have hdist_sq : dist (hammingHalfVec n) w ^ 2 ≤ ((n : ℝ) - 1) / 4 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      have hterm (i : Fin n) :
          ‖(hammingHalfVec n - w) i‖ ^ 2 =
            ((1 / 2 : ℝ) - ((1 / 2 : ℝ) * x.1 i + (1 / 2 : ℝ) * y.1 i)) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hammingHalfVec_apply]
        simp [w, AffineMap.lineMap_apply_module]
        ring_nf
      simp_rw [hterm]
      have hi₀_zero : ((1 / 2 : ℝ) - ((1 / 2 : ℝ) * x.1 i₀ + (1 / 2 : ℝ) * y.1 i₀)) ^ 2 = 0 := by
        rcases (mem_hammingCubeSet n x.1).mp (hX x.2) i₀ with hx0 | hx1 <;>
          rcases (mem_hammingCubeSet n y.1).mp (hX y.2) i₀ with hy0 | hy1
        · exact False.elim (hi₀ (hx0.trans hy0.symm))
        · rw [hx0, hy1]; norm_num
        · rw [hx1, hy0]; norm_num
        · exact False.elim (hi₀ (hx1.trans hy1.symm))
      have hle_quarter (i : Fin n) :
          ((1 / 2 : ℝ) - ((1 / 2 : ℝ) * x.1 i + (1 / 2 : ℝ) * y.1 i)) ^ 2 ≤ 1 / 4 := by
        rcases (mem_hammingCubeSet n x.1).mp (hX x.2) i with hx0 | hx1 <;>
          rcases (mem_hammingCubeSet n y.1).mp (hX y.2) i with hy0 | hy1 <;>
          [rw [hx0, hy0]; rw [hx0, hy1]; rw [hx1, hy0]; rw [hx1, hy1]] <;> norm_num
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀_zero, zero_add]
      calc
        ∑ i ∈ Finset.univ.erase i₀,
            ((1 / 2 : ℝ) - ((1 / 2 : ℝ) * x.1 i + (1 / 2 : ℝ) * y.1 i)) ^ 2
          ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle_quarter i
        _ = ((n : ℝ) - 1) / 4 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
            nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
          ring
    have hinf_le : Metric.infDist (hammingHalfVec n)
        (affineSpan ℝ (hammingCubeToEuclidean n '' X) : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
        ((n : ℝ) - 1) / 4 := by
      have hle1 := Metric.infDist_le_dist_of_mem (x := hammingHalfVec n)
        (SetLike.mem_coe.mpr hw_mem)
      exact (pow_le_pow_left₀ Metric.infDist_nonneg hle1 2).trans hdist_sq
    have hM_ge : (1 / 2 : ℝ) ≤ finiteMConstant X := by
      rw [hM_for]
      linarith
    have hinv_le : (finiteMConstant X)⁻¹ ≤ ((1 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) hM_ge
    rw [← hsum_eq] at hinv_le
    linarith
  exact ⟨hn1, hunit, hinv_formula, hlb, hub⟩

/-- Witness (under standard Lean axioms): $\tfrac{1}{2}\mathbf{1}$ lies in the affine hull of the
  Hamming square. -/
theorem hammingHalfVec_two_mem_affineSpan_hammingSquareSet :
    hammingHalfVec 2 ∈ affineSpan ℝ (hammingCubeToEuclidean 2 '' hammingSquareSet) := by
  rw [hammingSquareSet_eq_hammingCubeSet]
  exact hammingHalfVec_mem_affineSpan_hammingCubeSet 2

/-- Witness (under standard Lean axioms): `Metric.hammingSquareSet` has finite $M$-constant equal to
  $1$. -/
theorem finiteMConstant_hammingSquareSet : finiteMConstant hammingSquareSet = 1 := by
  rw [hammingSquareSet_eq_hammingCubeSet, finiteMConstant_hammingCubeSet]
  norm_num

/-- Witness (under standard Lean axioms): `Metric.mConstant Metric.hammingSquareSet = 1`. -/
theorem mConstant_hammingSquareSet : mConstant hammingSquareSet = 1 := by
  rw [hammingSquareSet_eq_hammingCubeSet, mConstant_hammingCubeSet,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, EReal.coe_one]

end HammingCube

end Metric
