module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median
public import PaperLib.Geometry.Metric.MedianCubeCompletion.CubeCompletion
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.GroupTheory.AsymptoticRigidity.WallspaceHaagerup
public import PaperLib.GroupTheory.Geometric.GraphProduct.Torsion
public import PaperLib.GroupTheory.Geometric.GroupDirectSeparability
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Linearity
public import PaperLib.Meta.Megatheorem

/-!
# $\mathrm{CAT}(0)$ Spaces, Sageev Cube Complexes, Special Square Complexes, and Virtual Specialness

Geometric group theory of $\mathrm{CAT}(0)$ fixed points, Sageev's dual median cube sets on
wallspaces, Haglund--Wise special square complexes and right-angled Artin hyperplane colorings,
virtual specialness and conjugacy separability, and Agol's virtual specialness theorem.

## Main declarations

- `PaperLib.Metric.dist_catZeroGeodesic_le`, `PaperLib.Metric.catZeroGeodesic_reverse`,
  `PaperLib.Metric.convexOn_dist_catZeroGeodesic`,
  `PaperLib.Metric.existsUnique_circumcenter_catZero`,
  `PaperLib.Metric.circumcenter_eq_of_isometry_image`,
  `PaperLib.Metric.exists_fixedPoint_of_isBounded_invariant`,
  `PaperLib.Metric.exists_fixedPoint_of_finite`,
  `PaperLib.Metric.not_exists_fixedPoint_intTranslation_real`.
- `PaperLib.Wallspace.IndexedWallspace.IsReducedBipartitionWallspace`, `IsConsistentOrientation`,
  `principalOrientation`, `sageevCubeSet`, `isMedianCubeSet_sageevCubeSet`, `sageevCubeMulAction`,
  `PaperLib.Wallspace.isReducedBipartitionWallspace_intCutWallspace`.
- `PaperLib.SquareComplex.OrientedParallelRel`, `PaperLib.SquareComplex.IsTwoSided`,
  `PaperLib.SquareComplex.crossingGraph`, `PaperLib.SquareComplex.HasNoSelfIntersection`,
  `PaperLib.SquareComplex.HasNoDirectSelfOsculation`,
  `PaperLib.SquareComplex.HasNoInterOsculation`, `PaperLib.SquareComplex.IsSpecial`,
  `PaperLib.SquareComplex.raagPathLabel`, `PaperLib.SquareComplex.raagPathLabel_homotopic`,
  `PaperLib.SquareComplex.isSpecial_cubeSquareComplex`,
  `PaperLib.SquareComplex.not_isSpecial_k23SquareComplex`.
- `PaperLib.SimpleGraph.isMulTorsionFree_rightAngledArtinGroup`,
  `PaperLib.Group.IsVirtuallySpecial`,
  `PaperLib.Group.IsVirtuallySpecial.residuallyFinite`,
  `PaperLib.Group.isVirtuallySpecial_freeGroup_fin_two_prod`,
  `PaperLib.Group.IsConjugacySeparable`, `PaperLib.Group.IsConjugacySeparable.residuallyFinite`,
  `PaperLib.Group.IsConjugacySeparable.prod`, `PaperLib.Group.IsConjugacySeparable.of_retract`.
- `PaperLib.CubicalComplex.agol_isVirtuallySpecial_of_isWordHyperbolicGroup`,
  `residuallyFinite_of_isWordHyperbolicGroup_medianCubeAction`,
  `exists_finiteIndex_isMulTorsionFree_of_isWordHyperbolicGroup_medianCubeAction`,
  `PaperLib.Group.not_isVirtuallySpecial_multiplicative_rat`,
  `PaperLib.Group.not_isVirtuallySpecial_of_infinite_of_isSimpleGroup`.

## References

- I. Agol (with an appendix by I. Agol, D. Groves, and J. Manning), *The virtual Haken conjecture*,
  *Doc. Math.* 18 (2013), 1045–1087, Theorem 1.1, doi:10.4171/dm/421.
- F. Haglund and D. T. Wise, *Special cube complexes*, *Geom. Funct. Anal.* 17(5) (2008),
  1551–1620, Theorem 4.2, doi:10.1007/s00039-007-0629-4.
- M. Sageev, *Ends of group pairs and non-positively curved cube complexes*, *Proc. London Math.
  Soc. (3)* 71(3) (1995), 585–617, doi:10.1112/plms/s3-71.3.585.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  doi:10.1007/978-3-662-12494-9.
-/

public section
open Filter Function Metric Set Topology
open scoped Pointwise
universe u v

/-! ### 1. $\mathrm{CAT}(0)$ Geodesic Convexity and Cartan's Fixed-Point Theorem -/
namespace PaperLib.Metric
open _root_.Metric
section CATZeroCartan
open TauCeti
variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
/-- Joint Lipschitz convexity estimate for `TauCeti.catZeroGeodesic` on $[0, 1]$. -/
theorem dist_catZeroGeodesic_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (catZeroGeodesic x y t) (catZeroGeodesic x' y' t) ≤
      (1 - t) * dist x x' + t * dist y y' :=
  (isGeodesicSegment_catZeroGeodesic x y).dist_le_add (isGeodesicSegment_catZeroGeodesic x' y') ht

/-- Reversal symmetry $\gamma_{y, x}(t) = \gamma_{x, y}(1 - t)$ on $[0, 1]$. -/
theorem catZeroGeodesic_reverse (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    catZeroGeodesic y x t = catZeroGeodesic x y (1 - t) :=
  ((isGeodesicSegment_catZeroGeodesic x y).reverse.eq_catZeroGeodesic ht).symm

/-- Geodesic convexity of $t \mapsto d(\gamma_{x, y}(t), \gamma_{x', y'}(t))$ on $[0, 1]$. -/
theorem convexOn_dist_catZeroGeodesic (x y x' y' : X) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ dist (catZeroGeodesic x y t) (catZeroGeodesic x' y' t)) :=
  (isGeodesicSegment_catZeroGeodesic x y).convexOn_dist
    (isGeodesicSegment_catZeroGeodesic x' y')

/-- **Cartan's circumcenter theorem**: every nonempty bounded subset $B$ of a complete
$\mathrm{CAT}(0)$ metric space $X$ has a unique circumcenter minimizing `sSup (dist · '' B)`. -/
theorem existsUnique_circumcenter_catZero [CompleteSpace X] {B : Set X} (hB : B.Nonempty)
    (hbdd : Bornology.IsBounded B) :
    ∃! c : X, ∀ x : X, sSup (dist c '' B) ≤ sSup (dist x '' B) := by
  simp_rw [← circumradius_def, ← isCircumcenter_iff]
  exact existsUnique_isCircumcenter hB hbdd
end CATZeroCartan
section CartanFixedPoint
open TauCeti
/-- Any isometry $f : X \to X$ mapping a nonempty bounded subset $B \subseteq X$ onto itself fixes
`Metric.circumcenter hB hbdd`. -/
theorem circumcenter_eq_of_isometry_image {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsCATZeroSpace X] {B : Set X} (hB : B.Nonempty) (hbdd : Bornology.IsBounded B)
    {f : X → X} (hf : Isometry f) (hstab : f '' B = B) :
    f (circumcenter hB hbdd) = circumcenter hB hbdd := by
  set c := circumcenter hB hbdd
  have himg : dist (f c) '' B = dist c '' B :=
    calc dist (f c) '' B = dist (f c) '' (f '' B) := congrArg (dist (f c) '' ·) hstab.symm
      _ = (fun a ↦ dist (f c) (f a)) '' B := image_image _ _ _
      _ = dist c '' B := image_congr fun a _ ↦ hf.dist_eq c a
  have hrad : circumradius B (f c) = circumradius B c := by
    rw [circumradius_def, circumradius_def, himg]
  refine eq_circumcenter_of_isCircumcenter hB hbdd (isCircumcenter_iff.mpr fun x ↦ ?_)
  rw [hrad]; exact isCircumcenter_iff.mp (isCircumcenter_circumcenter hB hbdd) x

/-- **Cartan's fixed-point theorem for invariant bounded sets**: an isometric action of $H$ on a
complete $\mathrm{CAT}(0)$ space preserving a nonempty bounded set $B$ fixes its circumcenter. -/
theorem exists_fixedPoint_of_isBounded_invariant {H X : Type*} [Group H] [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] [MulAction H X] [IsIsometricSMul H X]
    {B : Set X} (hB : B.Nonempty) (hbdd : Bornology.IsBounded B)
    (hinv : ∀ (h : H), ∀ b ∈ B, h • b ∈ B) : ∃ c : X, ∀ h : H, h • c = c :=
  ⟨circumcenter hB hbdd, fun h ↦
    circumcenter_eq_of_isometry_image hB hbdd (isometry_smul X h) <| Set.ext fun x ↦
      ⟨by rintro ⟨b, hb, rfl⟩; exact hinv h b hb,
       fun hx ↦ ⟨h⁻¹ • x, hinv h⁻¹ x hx, smul_inv_smul h x⟩⟩⟩

/-- **Cartan's fixed-point theorem for finite groups**: every finite group $H$ acting by isometries
on a nonempty complete $\mathrm{CAT}(0)$ metric space $X$ fixes at least one point of $X$. -/
theorem exists_fixedPoint_of_finite {H X : Type*} [Group H] [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] [Nonempty X] [Finite H] [MulAction H X]
    [IsIsometricSMul H X] : ∃ c : X, ∀ h : H, h • c = c := let ⟨x₀⟩ := ‹Nonempty X›
  IsCATZeroSpace.exists_fixedPoint_of_isBounded_orbit
    (Set.finite_range fun h : H ↦ h • x₀).isBounded

/-- Sharpness witness: `Multiplicative ℤ` acts by integer translations on $\mathbb{R}$ without fixed
points. -/
theorem not_exists_fixedPoint_intTranslation_real :
    ¬ ∃ c : ℝ, ∀ g : Multiplicative ℤ, c + ((Multiplicative.toAdd g : ℤ) : ℝ) = c := by
  rintro ⟨c, hc⟩; have h1 := hc (.ofAdd 1); simp only [toAdd_ofAdd, Int.cast_one] at h1; linarith
end CartanFixedPoint
end PaperLib.Metric

/-! ### 2. Reduced Bipartition Wallspaces and Sageev's Dual Median Cube Set -/
namespace PaperLib.Wallspace
open _root_.Wallspace
namespace IndexedWallspace
open _root_.Wallspace.IndexedWallspace
section SageevCubeSet
variable {X ι : Type*}
/-- Oriented closed halfspace $H(i, b) \subseteq X$ (`left` for `false`, `right` for `true`). -/
def halfspace (W : IndexedWallspace X ι) (i : ι) (b : Bool) : Set X := if b then (W.wall i).right
    else (W.wall i).left

theorem halfspace_def (W : IndexedWallspace X ι) (i : ι) (b : Bool) : halfspace W i b = if b then
    (W.wall i).right else (W.wall i).left := by rfl

@[simp, grind =] theorem halfspace_false (W : IndexedWallspace X ι) (i : ι) : halfspace W i false =
    (W.wall i).left := by rfl

@[simp, grind =] theorem halfspace_true (W : IndexedWallspace X ι) (i : ι) : halfspace W i true =
    (W.wall i).right := by rfl

/-- `W` is a **reduced bipartition wallspace** if it is a wallspace of proper disjoint nonempty
bipartitions in which distinct indices determine distinct unordered halfspace pairs. -/
def IsReducedBipartitionWallspace (W : IndexedWallspace X ι) : Prop := W.IsWallspace ∧ (∀ i : ι,
    Disjoint (W.wall i).left (W.wall i).right ∧ (W.wall i).left.Nonempty ∧ (W.wall
    i).right.Nonempty) ∧ ∀ ⦃i j : ι⦄, (((W.wall i).left = (W.wall j).left ∧ (W.wall i).right =
    (W.wall j).right) ∨ ((W.wall i).left = (W.wall j).right ∧ (W.wall i).right = (W.wall j).left)) →
    i = j

theorem isReducedBipartitionWallspace_def (W : IndexedWallspace X ι) :
    IsReducedBipartitionWallspace W = (W.IsWallspace ∧ (∀ i : ι, Disjoint (W.wall i).left (W.wall
    i).right ∧ (W.wall i).left.Nonempty ∧ (W.wall i).right.Nonempty) ∧ ∀ ⦃i j : ι⦄, (((W.wall
    i).left = (W.wall j).left ∧ (W.wall i).right = (W.wall j).right) ∨ ((W.wall i).left = (W.wall
    j).right ∧ (W.wall i).right = (W.wall j).left)) → i = j) := by rfl

@[grind =] theorem isReducedBipartitionWallspace_iff {W : IndexedWallspace X ι} :
    IsReducedBipartitionWallspace W ↔ W.IsWallspace ∧ (∀ i : ι, Disjoint (W.wall i).left (W.wall
    i).right ∧ (W.wall i).left.Nonempty ∧ (W.wall i).right.Nonempty) ∧ ∀ ⦃i j : ι⦄, (((W.wall
    i).left = (W.wall j).left ∧ (W.wall i).right = (W.wall j).right) ∨ ((W.wall i).left = (W.wall
    j).right ∧ (W.wall i).right = (W.wall j).left)) → i = j := by rfl

theorem IsReducedBipartitionWallspace.isWallspace {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) : W.IsWallspace := hW.1

theorem IsReducedBipartitionWallspace.isGenuinePartition {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) (i : ι) : (W.wall i).IsGenuinePartition := ⟨hW.1.isWall i,
    (hW.2.1 i).1⟩

theorem IsReducedBipartitionWallspace.halfspace_nonempty {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) (i : ι) (b : Bool) : (halfspace W i b).Nonempty := by
  cases b; exacts [(hW.2.1 i).2.1, (hW.2.1 i).2.2]

/-- In a genuine bipartition wall, flipping the Boolean orientation takes set complement. -/
theorem halfspace_not_eq_compl {W : IndexedWallspace X ι} {i : ι} (hp : (W.wall
    i).IsGenuinePartition) (b : Bool) : halfspace W i (!b) = (halfspace W i b)ᶜ := by
  ext x; have hcov := hp.isWall.mem_left_or_right x; have hdisj := Set.disjoint_left.mp hp.2
  cases b <;> simp only [Bool.not_false, Bool.not_true, halfspace_true, halfspace_false,
    mem_compl_iff]
  exacts [⟨fun hR hL ↦ hdisj hL hR, fun hnL ↦ hcov.resolve_left hnL⟩,
    ⟨fun hL hR ↦ hdisj hL hR, fun hnR ↦ hcov.resolve_right hnR⟩]

/-- In a genuine bipartition wall, `wallOpenHalfspace W (i, b) = halfspace W i (!b)`. -/
theorem wallOpenHalfspace_eq_halfspace_not {W : IndexedWallspace X ι} {i : ι} (hp : (W.wall
    i).IsGenuinePartition) (b : Bool) : wallOpenHalfspace W (i, b) = halfspace W i (!b) := by
  cases b; exacts [(halfspace_not_eq_compl hp false).symm, (halfspace_not_eq_compl hp true).symm]

private lemma eq_not_of_ne_bool {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> [exact (h rfl).elim; rfl; rfl; exact (h rfl).elim]

/-- Injectivity of `(i, b) ↦ halfspace W i b` on `ι × Bool` for a reduced bipartition wallspace. -/
theorem IsReducedBipartitionWallspace.halfspace_injective {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) {i j : ι} {b₁ b₂ : Bool} (heq : halfspace W i b₁ = halfspace W
    j b₂) : i = j ∧ b₁ = b₂ := by
  have hcompl : halfspace W i (!b₁) = halfspace W j (!b₂) := by
    rw [halfspace_not_eq_compl (hW.isGenuinePartition i),
      halfspace_not_eq_compl (hW.isGenuinePartition j), heq]
  have hij : i = j := by
    cases b₁ <;> cases b₂
    exacts [hW.2.2 (Or.inl ⟨heq, hcompl⟩), hW.2.2 (Or.inr ⟨heq, hcompl⟩),
      hW.2.2 (Or.inr ⟨hcompl, heq⟩), hW.2.2 (Or.inl ⟨hcompl, heq⟩)]
  subst hij; refine ⟨rfl, ?_⟩; by_contra hbne
  rw [eq_not_of_ne_bool hbne, halfspace_not_eq_compl (hW.isGenuinePartition i)] at heq
  obtain ⟨x, hx⟩ := hW.halfspace_nonempty i b₁
  exact (heq ▸ hx : x ∈ (halfspace W i b₁)ᶜ) hx

/-- An orientation `σ : ι → Bool` is **consistent** if `H(i, σ i) ∩ H(j, σ j)` is nonempty for all
`i, j`. -/
def IsConsistentOrientation (W : IndexedWallspace X ι) (σ : ι → Bool) : Prop := ∀ i j : ι,
    (halfspace W i (σ i) ∩ halfspace W j (σ j)).Nonempty

theorem isConsistentOrientation_def (W : IndexedWallspace X ι) (σ : ι → Bool) :
    IsConsistentOrientation W σ = ∀ i j : ι, (halfspace W i (σ i) ∩ halfspace W j (σ j)).Nonempty :=
    by rfl

@[grind =] theorem isConsistentOrientation_iff {W : IndexedWallspace X ι} {σ : ι → Bool} :
    IsConsistentOrientation W σ ↔ ∀ i j : ι, (halfspace W i (σ i) ∩ halfspace W j (σ j)).Nonempty :=
    by rfl

/-- The **principal orientation** $\sigma_x(i) = \mathrm{decide}(x \in R_i)$ at $x \in X$. -/
noncomputable def principalOrientation (W : IndexedWallspace X ι) (x : X) (i : ι) : Bool := @decide
    (x ∈ (W.wall i).right) (Classical.propDecidable _)

theorem principalOrientation_def (W : IndexedWallspace X ι) (x : X) (i : ι) : principalOrientation W
    x i = @decide (x ∈ (W.wall i).right) (Classical.propDecidable _) := by
  rfl

@[simp, grind =] theorem principalOrientation_eq_true_iff {W : IndexedWallspace X ι} {x : X}
    {i : ι} : principalOrientation W x i = true ↔ x ∈ (W.wall i).right := by
  simp [principalOrientation]

@[simp, grind =] theorem principalOrientation_eq_false_iff {W : IndexedWallspace X ι} {x : X}
    {i : ι} : principalOrientation W x i = false ↔ x ∉ (W.wall i).right := by
  simp [principalOrientation]

/-- Every $x \in X$ belongs to all halfspaces chosen by `principalOrientation W x`. -/
theorem mem_halfspace_principalOrientation {W : IndexedWallspace X ι} (hw : ∀ i : ι, (W.wall
    i).IsWall) (x : X) (i : ι) : x ∈ halfspace W i (principalOrientation W x i) := by
  by_cases hxR : x ∈ (W.wall i).right
  · rw [principalOrientation_eq_true_iff.mpr hxR, halfspace_true]; exact hxR
  · rw [principalOrientation_eq_false_iff.mpr hxR, halfspace_false]
    exact ((hw i).mem_left_or_right x).resolve_right hxR

/-- Every principal orientation `principalOrientation W x` is consistent when `W` consists of walls.
-/
theorem isConsistentOrientation_principalOrientation {W : IndexedWallspace X ι} (hw : ∀ i : ι,
    (W.wall i).IsWall) (x : X) : IsConsistentOrientation W (principalOrientation W x) := fun i j ↦
    ⟨x, mem_halfspace_principalOrientation hw x i, mem_halfspace_principalOrientation hw x j⟩

/-- On genuine partitions, `diffSet` between principal orientations is the wall separation set. -/
theorem diffSet_principalOrientation_eq_separatesPoints {W : IndexedWallspace X ι} (hp : ∀ i : ι,
    (W.wall i).IsGenuinePartition) (x y : X) :
    PaperLib.CubicalComplex.diffSet (principalOrientation W x) (principalOrientation W y) =
      {i : ι | (W.wall i).SeparatesPoints x y} := by
  ext i
  have hxL : x ∈ (W.wall i).left ↔ x ∉ (W.wall i).right := by
    simpa using Set.ext_iff.mp (halfspace_not_eq_compl (hp i) true) x
  have hyL : y ∈ (W.wall i).left ↔ y ∉ (W.wall i).right := by
    simpa using Set.ext_iff.mp (halfspace_not_eq_compl (hp i) true) y
  simp only [PaperLib.CubicalComplex.mem_diffSet_iff, Set.mem_ofPred_eq,
    HalfspacePair.separatesPoints_iff, HalfspacePair.mem_openLeft_iff,
    HalfspacePair.mem_openRight_iff, hxL, hyL, not_not]
  by_cases hx : x ∈ (W.wall i).right <;> by_cases hy : y ∈ (W.wall i).right <;>
    simp [principalOrientation, hx, hy]

/-- **Sageev's dual cube set** $\Sigma(W, x_0)$: consistent orientations differing from
`principalOrientation W x₀` at finitely many coordinates. -/
def sageevCubeSet (W : IndexedWallspace X ι) (x₀ : X) : Set (ι → Bool) :=
  {σ : ι → Bool | IsConsistentOrientation W σ ∧
    (PaperLib.CubicalComplex.diffSet σ (principalOrientation W x₀)).Finite}

theorem sageevCubeSet_def (W : IndexedWallspace X ι) (x₀ : X) :
    sageevCubeSet W x₀ = {σ : ι → Bool | IsConsistentOrientation W σ ∧
      (PaperLib.CubicalComplex.diffSet σ (principalOrientation W x₀)).Finite} :=
  by rfl

@[simp, grind =] theorem mem_sageevCubeSet_iff {W : IndexedWallspace X ι} {x₀ : X}
    {σ : ι → Bool} : σ ∈ sageevCubeSet W x₀ ↔ IsConsistentOrientation W σ ∧
      (PaperLib.CubicalComplex.diffSet σ (principalOrientation W x₀)).Finite := by rfl

/-- Every principal orientation `principalOrientation W x` lies in `sageevCubeSet W x₀`. -/
theorem principalOrientation_mem_sageevCubeSet {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) (x₀ x : X) : principalOrientation W x ∈ sageevCubeSet W x₀ :=
    ⟨isConsistentOrientation_principalOrientation hW.isWallspace.isWall x,
    (diffSet_principalOrientation_eq_separatesPoints hW.isGenuinePartition x x₀).symm ▸
    hW.isWallspace.finite_separatesPoints x x₀⟩

/-- Hamming distance between principal orientations equals `Wallspace.wallSeparationCount`. -/
theorem ncard_diffSet_principalOrientation {W : IndexedWallspace X ι}
    (hW : IsReducedBipartitionWallspace W) (x y : X) :
    (PaperLib.CubicalComplex.diffSet (principalOrientation W x)
      (principalOrientation W y)).ncard = wallSeparationCount W x y := by
  rw [diffSet_principalOrientation_eq_separatesPoints hW.isGenuinePartition,
    wallSeparationCount_def]

/-- Basepoint independence of Sageev's dual cube set: `sageevCubeSet W x₀ = sageevCubeSet W x₁`. -/
theorem sageevCubeSet_eq {W : IndexedWallspace X ι} (hW : IsReducedBipartitionWallspace W) (x₀ x₁ :
    X) : sageevCubeSet W x₀ = sageevCubeSet W x₁ := by
  have hsub (a b : X) : sageevCubeSet W a ⊆ sageevCubeSet W b := fun σ ⟨hcons, hfin⟩ ↦
    ⟨hcons, (hfin.union (principalOrientation_mem_sageevCubeSet hW b a).2).subset
      (PaperLib.CubicalComplex.diffSet_subset_union σ (principalOrientation W a)
        (principalOrientation W b))⟩
  exact Subset.antisymm (hsub x₀ x₁) (hsub x₁ x₀)

private lemma median3_pair_pigeonhole (b₁ b₂ b₃ c₁ c₂ c₃ : Bool) : (Bool.median3 b₁ b₂ b₃ = b₁ ∧
    Bool.median3 c₁ c₂ c₃ = c₁) ∨ (Bool.median3 b₁ b₂ b₃ = b₂ ∧ Bool.median3 c₁ c₂ c₃ = c₂) ∨
    (Bool.median3 b₁ b₂ b₃ = b₃ ∧ Bool.median3 c₁ c₂ c₃ = c₃) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;> decide

/-- **Sageev's median cube theorem**: for any reduced bipartition wallspace `W` and basepoint
`x₀ : X`, `sageevCubeSet W x₀` satisfies `PaperLib.CubicalComplex.IsMedianCubeSet`. -/
theorem isMedianCubeSet_sageevCubeSet {W : IndexedWallspace X ι}
    (hW : IsReducedBipartitionWallspace W) (x₀ : X) :
    PaperLib.CubicalComplex.IsMedianCubeSet (sageevCubeSet W x₀) where
  isMedianClosed σ₁ σ₂ σ₃ h₁ h₂ h₃ := by
    refine ⟨fun i j ↦ ?_, (h₁.2.union h₂.2).subset fun i hi ↦ ?_⟩
    · rcases median3_pair_pigeonhole (σ₁ i) (σ₂ i) (σ₃ i) (σ₁ j) (σ₂ j) (σ₃ j) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simpa only [Subcube.median_apply, ha, hb] using h₁.1 i j
      · simpa only [Subcube.median_apply, ha, hb] using h₂.1 i j
      · simpa only [Subcube.median_apply, ha, hb] using h₃.1 i j
    · by_contra hnot
      simp only [mem_union, PaperLib.CubicalComplex.mem_diffSet_iff, not_or, not_not] at hnot
      exact hi (by simp [Subcube.median_apply, hnot.1, hnot.2])
  finite_diffSet u v hu hv :=
    (hu.2.union (PaperLib.CubicalComplex.diffSet_comm (principalOrientation W x₀) v ▸
      hv.2)).subset
      (PaperLib.CubicalComplex.diffSet_subset_union u (principalOrientation W x₀) v)
  exists_flip_mem σ τ hσ hτ hne := by
    classical
    have hD_fin : (PaperLib.CubicalComplex.diffSet σ τ).Finite :=
      (hσ.2.union (PaperLib.CubicalComplex.diffSet_comm (principalOrientation W x₀) τ ▸
        hτ.2)).subset
        (PaperLib.CubicalComplex.diffSet_subset_union σ (principalOrientation W x₀) τ)
    have hD_ne : (PaperLib.CubicalComplex.diffSet σ τ).Nonempty :=
      nonempty_iff_ne_empty.mpr (mt PaperLib.CubicalComplex.diffSet_eq_empty_iff.mp hne)
    let D : Finset ι := hD_fin.toFinset
    have hD_fin_ne : D.Nonempty := let ⟨i, hi⟩ := hD_ne; ⟨i, hD_fin.mem_toFinset.mpr hi⟩
    let downSet (i : ι) : Finset ι :=
      D.filter fun j ↦ decide (halfspace W j (σ j) ⊆ halfspace W i (σ i))
    obtain ⟨i₀, hi₀D, hmin⟩ := D.exists_min_image (fun i ↦ (downSet i).card) hD_fin_ne
    have hi₀_diff : σ i₀ ≠ τ i₀ := hD_fin.mem_toFinset.mp hi₀D
    have hmin_incl {j : ι} (hjD : j ∈ D) (hsub : halfspace W j (σ j) ⊆ halfspace W i₀ (σ i₀)) :
        j = i₀ := by
      have hds_sub : downSet j ⊆ downSet i₀ := fun k hk ↦ by
        simp only [downSet, Finset.mem_filter, decide_eq_true_eq] at hk ⊢
        exact ⟨hk.1, hk.2.trans hsub⟩
      have hds_eq : downSet j = downSet i₀ := Finset.eq_of_subset_of_card_le hds_sub (hmin j hjD)
      have hi₀_in : i₀ ∈ downSet j := by rw [hds_eq]; simp [downSet, hi₀D]
      simp only [downSet, Finset.mem_filter, decide_eq_true_eq] at hi₀_in
      exact (hW.halfspace_injective (Subset.antisymm hsub hi₀_in.2)).1
    refine ⟨i₀, hi₀_diff, ?_, ?_⟩
    · have hτ_eq_not : (!σ i₀) = τ i₀ := (eq_not_of_ne_bool hi₀_diff).symm
      have hstep (j : ι) (hj_ne : j ≠ i₀) :
          (halfspace W i₀ (τ i₀) ∩ halfspace W j (σ j)).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : halfspace W j (σ j) ⊆ halfspace W i₀ (σ i₀) := fun x hx ↦ by
          by_contra hxn
          have hxc : x ∈ halfspace W i₀ (τ i₀) := by
            rw [← hτ_eq_not, halfspace_not_eq_compl (hW.isGenuinePartition i₀)]; exact hxn
          exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxc, hx⟩
        by_cases hjD : j ∈ D
        · exact hj_ne (hmin_incl hjD hsub)
        · have hστj : σ j = τ j := by by_contra hnej; exact hjD (hD_fin.mem_toFinset.mpr hnej)
          exact (Set.not_nonempty_iff_eq_empty.mpr hemp) (hστj ▸ hτ.1 i₀ j)
      intro a b; by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · rw [ha, hb, PaperLib.CubicalComplex.flipCoord_self, hτ_eq_not, inter_self]
        exact hW.halfspace_nonempty i₀ (τ i₀)
      · rw [ha, PaperLib.CubicalComplex.flipCoord_self, hτ_eq_not,
          PaperLib.CubicalComplex.flipCoord_ne _ hb]
        exact hstep b hb
      · rw [hb, inter_comm, PaperLib.CubicalComplex.flipCoord_self, hτ_eq_not,
          PaperLib.CubicalComplex.flipCoord_ne _ ha]
        exact hstep a ha
      · rw [PaperLib.CubicalComplex.flipCoord_ne _ ha, PaperLib.CubicalComplex.flipCoord_ne _ hb]
        exact hσ.1 a b
    · refine ((Set.finite_singleton i₀).union hσ.2).subset ?_
      have h1 : PaperLib.CubicalComplex.diffSet (PaperLib.CubicalComplex.flipCoord σ i₀) σ =
          {i₀} := by
        rw [PaperLib.CubicalComplex.diffSet_comm, PaperLib.CubicalComplex.diffSet_flipCoord_self]
      simpa only [h1] using PaperLib.CubicalComplex.diffSet_subset_union
        (PaperLib.CubicalComplex.flipCoord σ i₀) σ (principalOrientation W x₀)
end SageevCubeSet
section EquivariantAction
variable {Γ X ι : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ (ι × Bool)]
private lemma xor_true_of_not_eq {a b : Bool} (h : (!a) = b) : a = xor b true := by
  cases a <;> cases b <;> cases h <;> rfl

private lemma equivariant_fiber_law {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) (heq : IsEquivariantWallspaceAction Γ W) (g : Γ) (i : ι) (b :
    Bool) : (g • (i, b)).1 = (g • (i, false)).1 ∧ (g • (i, b)).2 = xor (g • (i, false)).2 b := by
  cases b
  · simp
  · have himg (p : ι × Bool) :
        halfspace W (g • p).1 (!(g • p).2) = (g • ·) '' halfspace W p.1 (!p.2) := by
      rw [← wallOpenHalfspace_eq_halfspace_not (hW.isGenuinePartition _),
        ← wallOpenHalfspace_eq_halfspace_not (hW.isGenuinePartition _)]
      exact Set.ext fun y ↦
        ⟨fun hy ↦ ⟨g⁻¹ • y, (heq g p (g⁻¹ • y)).mp (by simpa using hy), smul_inv_smul g y⟩,
         by rintro ⟨x, hx, rfl⟩; exact (heq g p x).mpr hx⟩
    have hf := himg (i, false); have ht := himg (i, true)
    simp only [Bool.not_false, Bool.not_true] at hf ht
    have hcompl_img : (g • ·) '' halfspace W i false = ((g • ·) '' halfspace W i true)ᶜ := by
      rw [show halfspace W i false = (halfspace W i true)ᶜ from
        halfspace_not_eq_compl (hW.isGenuinePartition i) true]
      ext y; simp only [mem_image, mem_compl_iff]
      exact ⟨by rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩; exact hx (MulAction.injective g hxx' ▸ hx'),
        fun hny ↦ ⟨g⁻¹ • y, fun hx ↦ hny ⟨g⁻¹ • y, hx, smul_inv_smul g y⟩, smul_inv_smul g y⟩⟩
    have heq_hs : halfspace W (g • (i, true)).1 (!(g • (i, true)).2) =
        halfspace W (g • (i, false)).1 (g • (i, false)).2 := by
      rw [ht, hcompl_img, ← hf,
        ← halfspace_not_eq_compl (hW.isGenuinePartition (g • (i, false)).1) (!(g • (i, false)).2),
        Bool.not_not]
    obtain ⟨h1, h2⟩ := hW.halfspace_injective heq_hs
    exact ⟨h1, xor_true_of_not_eq h2⟩

/-- Induced action of `g : Γ` on orientations `ι → Bool` of an equivariant wallspace. -/
def sageevOrientSMul (g : Γ) (σ : ι → Bool) (k : ι) : Bool := xor (σ (g⁻¹ • (k, false)).1) (g⁻¹ •
    (k, false)).2

private lemma halfspace_sageevOrientSMul {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) (heq : IsEquivariantWallspaceAction Γ W) (g : Γ) (σ : ι → Bool)
    (k : ι) : halfspace W k (sageevOrientSMul g σ k) = (g • ·) '' halfspace W (g⁻¹ • (k, false)).1
    (σ (g⁻¹ • (k, false)).1) := by
  let p := g⁻¹ • (k, false)
  have hgp : g • p = (k, false) := smul_inv_smul g (k, false)
  have himg_true : halfspace W k true = (g • ·) '' halfspace W p.1 (!p.2) := by
    have h1 : wallOpenHalfspace W (g • p) = (g • ·) '' wallOpenHalfspace W p := Set.ext fun y ↦
      ⟨fun hy ↦ ⟨g⁻¹ • y, (heq g p (g⁻¹ • y)).mp (by simpa using hy), smul_inv_smul g y⟩,
       by rintro ⟨x, hx, rfl⟩; exact (heq g p x).mpr hx⟩
    rwa [hgp, wallOpenHalfspace_eq_halfspace_not (hW.isGenuinePartition k),
      wallOpenHalfspace_eq_halfspace_not (hW.isGenuinePartition p.1)] at h1
  have himg_false : halfspace W k false = (g • ·) '' halfspace W p.1 p.2 := by
    rw [show halfspace W k false = (halfspace W k true)ᶜ from
      halfspace_not_eq_compl (hW.isGenuinePartition k) true, himg_true]
    ext y; simp only [mem_compl_iff, mem_image]
    have hnot : (halfspace W p.1 (!p.2))ᶜ = halfspace W p.1 p.2 := by
      rw [← halfspace_not_eq_compl (hW.isGenuinePartition p.1), Bool.not_not]
    exact ⟨fun hny ↦ ⟨g⁻¹ • y, hnot ▸ fun hx ↦ hny ⟨g⁻¹ • y, hx, smul_inv_smul g y⟩,
        smul_inv_smul g y⟩,
      by rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
         exact (hnot.symm ▸ hx) (MulAction.injective g hxx' ▸ hx')⟩
  dsimp only [sageevOrientSMul]
  change halfspace W k (xor (σ p.1) p.2) = (g • ·) '' halfspace W p.1 (σ p.1)
  cases σ p.1 <;> cases hp : p.2 <;> simp [hp, himg_true, himg_false]

/-- Equivariance of `principalOrientation` under `sageevOrientSMul`. -/
theorem sageevOrientSMul_principalOrientation {W : IndexedWallspace X ι} (hW :
    IsReducedBipartitionWallspace W) (heq : IsEquivariantWallspaceAction Γ W) (g : Γ) (x : X) :
    sageevOrientSMul g (principalOrientation W x) = principalOrientation W (g • x) := by
  ext k
  have hmem1 : g • x ∈ halfspace W k (sageevOrientSMul g (principalOrientation W x) k) := by
    rw [halfspace_sageevOrientSMul hW heq]
    exact ⟨x, mem_halfspace_principalOrientation hW.isWallspace.isWall x _, rfl⟩
  have hmem2 : g • x ∈ halfspace W k (principalOrientation W (g • x) k) :=
    mem_halfspace_principalOrientation hW.isWallspace.isWall (g • x) k
  by_contra hne
  rw [eq_not_of_ne_bool hne, halfspace_not_eq_compl (hW.isGenuinePartition k)] at hmem2
  exact hmem2 hmem1

/-- Hamming-distance invariance of `sageevOrientSMul` on orientations `u, v : ι → Bool`. -/
theorem ncard_diffSet_sageevOrientSMul {W : IndexedWallspace X ι}
    (hW : IsReducedBipartitionWallspace W) (heq : IsEquivariantWallspaceAction Γ W) (g : Γ)
    (u v : ι → Bool) :
    (PaperLib.CubicalComplex.diffSet (sageevOrientSMul g u) (sageevOrientSMul g v)).ncard =
      (PaperLib.CubicalComplex.diffSet u v).ncard := by
  let e : ι ≃ ι :=
    { toFun := fun i ↦ (g • (i, false)).1
      invFun := fun k ↦ (g⁻¹ • (k, false)).1
      left_inv := fun i ↦ by
        have h1 := (equivariant_fiber_law hW heq g⁻¹ (g • (i, false)).1 (g • (i, false)).2).1
        simpa [Prod.mk.eta, inv_smul_smul g (i, false)] using h1.symm
      right_inv := fun k ↦ by
        have h1 := (equivariant_fiber_law hW heq g (g⁻¹ • (k, false)).1 (g⁻¹ • (k, false)).2).1
        simpa [Prod.mk.eta, smul_inv_smul g (k, false)] using h1.symm }
  have himg : e '' PaperLib.CubicalComplex.diffSet u v =
      PaperLib.CubicalComplex.diffSet (sageevOrientSMul g u) (sageevOrientSMul g v) := by
    ext k; simp only [mem_image, PaperLib.CubicalComplex.mem_diffSet_iff, sageevOrientSMul]
    refine ⟨?_, fun hne ↦ ⟨e.symm k, fun h ↦ hne (by rw [show (g⁻¹ • (k, false)).1 = e.symm k
        from rfl, h]), e.apply_symm_apply k⟩⟩
    rintro ⟨i, hne, rfl⟩
    rw [show (g⁻¹ • (e i, false)).1 = i from e.left_inv i]
    intro hxor; exact hne (Bool.xor_left_inj.mp hxor)
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Canonical `MulAction Γ (sageevCubeSet W x₀)` induced by an equivariant wallspace action. -/
@[instance_reducible]
def sageevCubeMulAction {W : IndexedWallspace X ι} (hW : IsReducedBipartitionWallspace W) (heq :
    IsEquivariantWallspaceAction Γ W) (x₀ : X) : MulAction Γ (sageevCubeSet W x₀) where
  smul g σ := ⟨sageevOrientSMul g σ.1,
    (le_of_eq (sageevCubeSet_eq hW (g • x₀) x₀)) ⟨fun k₁ k₂ ↦ by
      obtain ⟨z, hz1, hz2⟩ := σ.2.1 (g⁻¹ • (k₁, false)).1 (g⁻¹ • (k₂, false)).1
      exact ⟨g • z, by rw [halfspace_sageevOrientSMul hW heq]; exact ⟨z, hz1, rfl⟩,
        by rw [halfspace_sageevOrientSMul hW heq]; exact ⟨z, hz2, rfl⟩⟩, by
      rw [← sageevOrientSMul_principalOrientation hW heq]
      refine (σ.2.2.image fun i ↦ (g • (i, false)).1).subset fun k hk ↦
        ⟨(g⁻¹ • (k, false)).1, fun heq_uv ↦ hk (by simp [sageevOrientSMul, heq_uv]), ?_⟩
      have h1 := (equivariant_fiber_law hW heq g (g⁻¹ • (k, false)).1 (g⁻¹ • (k, false)).2).1
      simpa [Prod.mk.eta, smul_inv_smul g (k, false)] using h1.symm⟩⟩
  one_smul σ := Subtype.ext <| funext fun k ↦ by
    change sageevOrientSMul 1 σ.1 k = σ.1 k; simp [sageevOrientSMul]
  mul_smul g₁ g₂ σ := Subtype.ext <| funext fun k ↦ by
    change sageevOrientSMul (g₁ * g₂) σ.1 k = sageevOrientSMul g₁ (sageevOrientSMul g₂ σ.1) k
    dsimp only [sageevOrientSMul]; rw [mul_inv_rev, mul_smul]
    obtain ⟨h1, h2⟩ :=
      equivariant_fiber_law hW heq g₂⁻¹ (g₁⁻¹ • (k, false)).1 (g₁⁻¹ • (k, false)).2
    have hpair : g₂⁻¹ • (g₁⁻¹ • (k, false)) =
        g₂⁻¹ • ((g₁⁻¹ • (k, false)).1, (g₁⁻¹ • (k, false)).2) := rfl
    rw [hpair, h1, h2, Bool.xor_assoc]

/-- `sageevCubeMulAction` acts by Hamming isometries on `sageevCubeSet W x₀`. -/
theorem ncard_diffSet_sageevCubeMulAction {W : IndexedWallspace X ι}
    (hW : IsReducedBipartitionWallspace W) (heq : IsEquivariantWallspaceAction Γ W) (x₀ : X)
    (g : Γ) (u v : sageevCubeSet W x₀) :
    (PaperLib.CubicalComplex.diffSet ((sageevCubeMulAction hW heq x₀).toSMul.smul g u).1
      ((sageevCubeMulAction hW heq x₀).toSMul.smul g v).1).ncard =
      (PaperLib.CubicalComplex.diffSet u.1 v.1).ncard :=
  ncard_diffSet_sageevOrientSMul hW heq g u.1 v.1
end EquivariantAction
end IndexedWallspace
section IntCutSageevWitnesses
/-- `Wallspace.intCutWallspace` on `ℤ` is a reduced bipartition wallspace. -/
theorem isReducedBipartitionWallspace_intCutWallspace :
    IndexedWallspace.IsReducedBipartitionWallspace intCutWallspace := by
  refine ⟨isWallspace_intCutWallspace, fun n ↦ ⟨(isGenuinePartition_intCutWall n).2,
      ⟨n, by simp [intCutWall_left]⟩, ⟨n + 1, by simp [intCutWall_right]⟩⟩, ?_⟩
  rintro i j (⟨hL, -⟩ | ⟨hLR, -⟩)
  · have hi : i ≤ j := by
      have hm : i ∈ (intCutWallspace.wall j).left := hL ▸ (by simp [intCutWall_left])
      simpa [intCutWall_left] using hm
    have hj : j ≤ i := by
      have hm : j ∈ (intCutWallspace.wall i).left := hL.symm ▸ (by simp [intCutWall_left])
      simpa [intCutWall_left] using hm
    omega
  · exfalso
    have hmem : min i j ∈ (intCutWallspace.wall j).right := hLR ▸ (by simp [intCutWall_left])
    simp only [intCutWallspace_wall, intCutWall_right, mem_ofPred_eq] at hmem
    have := min_le_right i j; omega

/-- Sageev's dual cube set on `Wallspace.intCutWallspace` is a median cube set. -/
theorem isMedianCubeSet_intCutWallspace_sageevCubeSet :
    PaperLib.CubicalComplex.IsMedianCubeSet (IndexedWallspace.sageevCubeSet intCutWallspace 0) :=
  IndexedWallspace.isMedianCubeSet_sageevCubeSet isReducedBipartitionWallspace_intCutWallspace 0

/-- `[Nontrivial]` negative witness: the improper wall `(∅, Set.univ)` fails
`IsReducedBipartitionWallspace`. -/
theorem not_isReducedBipartitionWallspace_emptyLeft :
    ¬ IndexedWallspace.IsReducedBipartitionWallspace
      (⟨fun _ : Unit ↦ ⟨∅, Set.univ⟩⟩ : _root_.Wallspace.IndexedWallspace ℤ Unit) := fun h ↦
  Set.not_nonempty_empty (h.2.1 ()).2.1
end IntCutSageevWitnesses
end PaperLib.Wallspace

/-! ### 3. Haglund–Wise Special Square Complexes and Hyperplane-Coloring Homomorphisms -/
namespace PaperLib
namespace SquareComplex
section SpecialSquareComplex
variable {V E : Type*} (X : SquareComplex V E)
/-- Elementary oriented parallelism step $(e_1, \mathrm{opp}(e_3))$ across a square of `X`. -/
def OrientedParallelStep (e f : E) : Prop := ∃ e₂ e₃ e₄ : E, X.isSquare e e₂ e₃ e₄ ∧ f = X.opp e₃

/-- Oriented parallelism equivalence relation $\sim_{\mathrm{or}}$ generated by `(e₁, X.opp e₃)`
over all `(e₁, e₂, e₃, e₄) ∈ X.squares`. -/
def OrientedParallelRel : E → E → Prop := Relation.EqvGen X.OrientedParallelStep

theorem orientedParallelRel_def : X.OrientedParallelRel = Relation.EqvGen X.OrientedParallelStep :=
    by rfl

theorem equivalence_orientedParallelRel : Equivalence X.OrientedParallelRel :=
    Relation.EqvGen.is_equivalence X.OrientedParallelStep

/-- Oriented-parallel edges project to the same unoriented hyperplane in `X.Hyperplane`. -/
theorem OrientedParallelRel.hyperplaneOf_eq {X : SquareComplex V E} {e f : E} (h :
    X.OrientedParallelRel e f) : X.hyperplaneOf e = X.hyperplaneOf f := by
  induction h with
  | rel _ _ hab =>
    obtain ⟨_, _, _, hsq, rfl⟩ := hab
    rw [X.hyperplaneOf_opp, X.hyperplaneOf_opposite_of_isSquare hsq]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Edge reversal `X.opp` preserves `PaperLib.SquareComplex.OrientedParallelRel`. -/
theorem OrientedParallelRel.opp {X : SquareComplex V E} {e f : E} (h : X.OrientedParallelRel e f) :
    X.OrientedParallelRel (X.opp e) (X.opp f) := by
  induction h with
  | rel a _ hab =>
    obtain ⟨e₂, e₃, e₄, hsq, rfl⟩ := hab; rw [X.opp_opp]
    exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ ⟨e₄, a, e₂, X.isSquare_rot_two hsq, rfl⟩)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- `X` has **two-sided hyperplanes** (`IsTwoSided`) if `¬ X.OrientedParallelRel e (X.opp e)` for
all `e : E`. -/
def IsTwoSided : Prop := ∀ e : E, ¬ X.OrientedParallelRel e (X.opp e)

theorem isTwoSided_def : X.IsTwoSided = ∀ e : E, ¬ X.OrientedParallelRel e (X.opp e) := by rfl

@[grind =] theorem isTwoSided_iff : X.IsTwoSided ↔ ∀ e : E, ¬ X.OrientedParallelRel e (X.opp
    e) := by rfl

/-- `X.IsTwoSided` holds iff `X` admits a transverse orientation `ε : E → Bool` constant on
`OrientedParallelRel` classes with `ε (X.opp e) = !ε e`. -/
theorem isTwoSided_iff_exists_transverseOrientation : X.IsTwoSided ↔ ∃ ε : E → Bool, (∀ ⦃e f : E⦄,
    X.OrientedParallelRel e f → ε e = ε f) ∧ ∀ e : E, ε (X.opp e) = !ε e := by
  refine ⟨fun hTwo ↦ ?_, fun ⟨ε, hpar, hopp⟩ e hrel ↦
    Bool.not_ne_self (ε e) ((hpar hrel).trans (hopp e)).symm⟩
  let O := Quot X.OrientedParallelRel
  let mkO : E → O := Quot.mk X.OrientedParallelRel
  have hmk_eq {a b : E} : mkO a = mkO b ↔ X.OrientedParallelRel a b :=
    Quot.eq (r := X.OrientedParallelRel).trans
      ⟨fun h ↦ by induction h with
        | rel _ _ hr => exact hr
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂,
       fun h ↦ Relation.EqvGen.rel _ _ h⟩
  let τ : O → O := Quot.lift (fun e ↦ mkO (X.opp e)) fun _ _ hab ↦ Quot.sound hab.opp
  have hτ_inv : ∀ x : O, τ (τ x) = x :=
    Quot.ind fun e ↦ by change mkO (X.opp (X.opp e)) = mkO e; rw [X.opp_opp]
  have hτ_ne : ∀ x : O, τ x ≠ x := Quot.ind fun e heq ↦ hTwo e (hmk_eq.mp heq).symm
  let orbRel : O → O → Prop := fun x y ↦ y = x ∨ y = τ x
  let rep : Quot orbRel → O := fun q ↦ Classical.choose q.exists_rep
  have hrep : ∀ q : Quot orbRel, Quot.mk orbRel (rep q) = q :=
    fun q ↦ Classical.choose_spec q.exists_rep
  have horb_eq {x y : O} (h : Quot.mk orbRel x = Quot.mk orbRel y) : y = x ∨ y = τ x := by
    have hgen := Quot.eq.mp h; clear h
    induction hgen with
    | rel _ _ hab => exact hab
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      exact ih.elim (fun r ↦ Or.inl r.symm) (fun r ↦ Or.inr (by rw [r, hτ_inv]))
    | trans a _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hτ_inv a)]
  classical
  let c : O → Bool := fun x ↦ decide (x = rep (Quot.mk orbRel x))
  have hc_τ (x : O) : c (τ x) = !c x := by
    have hq : Quot.mk orbRel (τ x) = Quot.mk orbRel x := Quot.sound (Or.inr (hτ_inv x).symm)
    let r := rep (Quot.mk orbRel x)
    change decide (τ x = rep (Quot.mk orbRel (τ x))) = !decide (x = r)
    rw [hq]
    change decide (τ x = r) = !decide (x = r)
    rcases horb_eq (hrep (Quot.mk orbRel x)).symm with hr | hr
    · rw [decide_eq_false (hr ▸ hτ_ne x), decide_eq_true hr.symm]; rfl
    · rw [decide_eq_true hr.symm, decide_eq_false fun h ↦ hτ_ne x (hr.symm.trans h.symm)]; rfl
  exact ⟨fun e ↦ c (mkO e), fun _ _ hef ↦ congrArg c (Quot.sound hef), fun e ↦ hc_τ (mkO e)⟩

/-- Symmetric irreflexive **hyperplane crossing graph** $\Gamma_{\mathcal{H}}(X)$ on `X.Hyperplane`.
-/
def crossingGraph : _root_.SimpleGraph X.Hyperplane where
  Adj U W := U ≠ W ∧ ∃ e₁ e₂ e₃ e₄ : E,
    X.isSquare e₁ e₂ e₃ e₄ ∧ X.hyperplaneOf e₁ = U ∧ X.hyperplaneOf e₂ = W
  symm := ⟨fun _ _ ⟨hne, e₁, e₂, e₃, e₄, hsq, h1, h2⟩ ↦
    ⟨hne.symm, X.opp e₂, X.opp e₁, X.opp e₄, X.opp e₃,
      X.isSquare_rot_two (X.isSquare_rev hsq),
      (X.hyperplaneOf_opp e₂).trans h2, (X.hyperplaneOf_opp e₁).trans h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem crossingGraph_def (U W : X.Hyperplane) : X.crossingGraph.Adj U W = (U ≠ W ∧ ∃ e₁ e₂ e₃ e₄ :
    E, X.isSquare e₁ e₂ e₃ e₄ ∧ X.hyperplaneOf e₁ = U ∧ X.hyperplaneOf e₂ = W) := by rfl

@[simp, grind =] theorem crossingGraph_adj {U W : X.Hyperplane} : X.crossingGraph.Adj U W ↔ U ≠ W ∧
    ∃ e₁ e₂ e₃ e₄ : E, X.isSquare e₁ e₂ e₃ e₄ ∧ X.hyperplaneOf e₁ = U ∧ X.hyperplaneOf e₂ = W := by
    rfl

/-- `X` has **no self-intersection** if `[e₁] ≠ [e₂]` for every square `(e₁, e₂, e₃, e₄)`. -/
def HasNoSelfIntersection : Prop := ∀ ⦃e₁ e₂ e₃ e₄ : E⦄, X.isSquare e₁ e₂ e₃ e₄ → X.hyperplaneOf e₁
    ≠ X.hyperplaneOf e₂

theorem hasNoSelfIntersection_def : X.HasNoSelfIntersection = ∀ ⦃e₁ e₂ e₃ e₄ : E⦄, X.isSquare e₁ e₂
    e₃ e₄ → X.hyperplaneOf e₁ ≠ X.hyperplaneOf e₂ := by
  rfl

@[grind =] theorem hasNoSelfIntersection_iff : X.HasNoSelfIntersection ↔ ∀ ⦃e₁ e₂ e₃ e₄ : E⦄,
    X.isSquare e₁ e₂ e₃ e₄ → X.hyperplaneOf e₁ ≠ X.hyperplaneOf e₂ := by
  rfl

/-- `X` has **no direct self-osculation** if oriented-parallel edges sharing source or target are
equal. -/
def HasNoDirectSelfOsculation : Prop := ∀ ⦃e e' : E⦄, X.OrientedParallelRel e e' → (X.src e = X.src
    e' ∨ X.tgt e = X.tgt e') → e = e'

theorem hasNoDirectSelfOsculation_def : X.HasNoDirectSelfOsculation = (∀ ⦃e e' : E⦄,
    X.OrientedParallelRel e e' → (X.src e = X.src e' ∨ X.tgt e = X.tgt e') → e = e') := by rfl

@[grind =] theorem hasNoDirectSelfOsculation_iff : X.HasNoDirectSelfOsculation ↔ ∀ ⦃e e' : E⦄,
    X.OrientedParallelRel e e' → (X.src e = X.src e' ∨ X.tgt e = X.tgt e') → e = e' := by rfl

/-- `X` has **no inter-osculation** if crossing hyperplanes with `X.src e = X.src e'` span a square
corner `(X.opp e', e, ...)`. -/
def HasNoInterOsculation : Prop := ∀ ⦃e e' : E⦄, X.crossingGraph.Adj (X.hyperplaneOf e)
    (X.hyperplaneOf e') → X.src e = X.src e' → ∃ e₃ e₄ : E, X.isSquare (X.opp e') e e₃ e₄

theorem hasNoInterOsculation_def : X.HasNoInterOsculation = (∀ ⦃e e' : E⦄, X.crossingGraph.Adj
    (X.hyperplaneOf e) (X.hyperplaneOf e') → X.src e = X.src e' → ∃ e₃ e₄ : E, X.isSquare (X.opp e')
    e e₃ e₄) := by rfl

@[grind =] theorem hasNoInterOsculation_iff : X.HasNoInterOsculation ↔ ∀ ⦃e e' : E⦄,
    X.crossingGraph.Adj (X.hyperplaneOf e) (X.hyperplaneOf e') → X.src e = X.src e' → ∃ e₃ e₄ : E,
    X.isSquare (X.opp e') e e₃ e₄ := by rfl

/-- `X` is a **Haglund–Wise special square complex** if its hyperplanes are two-sided and free of
self-intersection, direct self-osculation, and inter-osculation. -/
def IsSpecial : Prop := X.IsTwoSided ∧ X.HasNoSelfIntersection ∧ X.HasNoDirectSelfOsculation ∧
    X.HasNoInterOsculation

theorem isSpecial_def : X.IsSpecial = (X.IsTwoSided ∧ X.HasNoSelfIntersection ∧
    X.HasNoDirectSelfOsculation ∧ X.HasNoInterOsculation) := by rfl

@[grind =] theorem isSpecial_iff : X.IsSpecial ↔ X.IsTwoSided ∧ X.HasNoSelfIntersection ∧
    X.HasNoDirectSelfOsculation ∧ X.HasNoInterOsculation := by rfl

/-- Signed generator $[e]^{\pm 1} \in A(\Gamma_{\mathcal{H}}(X))$ under `ε : E → Bool`. -/
noncomputable def raagEdgeLabel (ε : E → Bool) (e : E) : X.crossingGraph.RightAngledArtinGroup := if
    ε e then X.crossingGraph.raagGen (X.hyperplaneOf e)
  else (X.crossingGraph.raagGen (X.hyperplaneOf e))⁻¹

/-- Signed hyperplane-coloring word in `X.crossingGraph.RightAngledArtinGroup` along `w`. -/
noncomputable def raagPathLabel (ε : E → Bool) (w : List E) : X.crossingGraph.RightAngledArtinGroup
    := (w.map (X.raagEdgeLabel ε)).prod

theorem raagPathLabel_def (ε : E → Bool) (w : List E) : X.raagPathLabel ε w = (w.map
    (X.raagEdgeLabel ε)).prod := by rfl

@[simp, grind =] theorem raagPathLabel_nil (ε : E → Bool) : X.raagPathLabel ε [] = 1 := by rfl

@[simp, grind =] theorem raagPathLabel_cons (ε : E → Bool) (e : E) (w : List E) : X.raagPathLabel ε
    (e :: w) = X.raagEdgeLabel ε e * X.raagPathLabel ε w := by rfl

@[simp, grind =] theorem raagPathLabel_append (ε : E → Bool) (w₁ w₂ : List E) : X.raagPathLabel ε
    (w₁ ++ w₂) = X.raagPathLabel ε w₁ * X.raagPathLabel ε w₂ := by
  simp [raagPathLabel]

/-- **Haglund–Wise hyperplane-coloring homotopy invariance**: if `X` has no self-intersecting
hyperplanes and `ε` is constant on `OrientedParallelRel` with `ε (X.opp e) = !ε e`, then
`X.raagPathLabel ε` is invariant under `PaperLib.SquareComplex.Homotopic`. -/
theorem raagPathLabel_homotopic {X : SquareComplex V E} (hNoSI : X.HasNoSelfIntersection)
    {ε : E → Bool} (hε_par : ∀ ⦃e f : E⦄, X.OrientedParallelRel e f → ε e = ε f)
    (hε_opp : ∀ e : E, ε (X.opp e) = !ε e) {u v : V} {w₁ w₂ : List E}
    (h : X.Homotopic u v w₁ w₂) : X.raagPathLabel ε w₁ = X.raagPathLabel ε w₂ := by
  have hopp_mul (e : E) : X.raagEdgeLabel ε e * X.raagEdgeLabel ε (X.opp e) = 1 := by
    dsimp only [raagEdgeLabel]; rw [hε_opp e, X.hyperplaneOf_opp]; cases ε e <;> simp
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih]; cases hs with
    | backtrack hb =>
      cases hb <;> simp only [raagPathLabel_append, raagPathLabel_cons] <;>
        rw [← mul_assoc (X.raagEdgeLabel ε _), hopp_mul, one_mul]
    | squareFlip _ hf =>
      cases hf with
      | @flip p s e₁ e₂ e₃ e₄ hsq =>
        have hadj : X.crossingGraph.Adj (X.hyperplaneOf e₁) (X.hyperplaneOf e₂) :=
          ⟨hNoSI hsq, e₁, e₂, e₃, e₄, hsq, rfl, rfl⟩
        have hcomm_gen := X.crossingGraph.commute_raagGen_of_adj hadj
        have h13_rel : X.OrientedParallelRel e₁ (X.opp e₃) :=
          Relation.EqvGen.rel _ _ ⟨e₂, e₃, e₄, hsq, rfl⟩
        have h24_rel : X.OrientedParallelRel e₂ (X.opp e₄) :=
          Relation.EqvGen.rel _ _ ⟨e₃, e₄, e₁, X.isSquare_rot hsq, rfl⟩
        have hlbl3 : X.raagEdgeLabel ε (X.opp e₃) = X.raagEdgeLabel ε e₁ := by
          dsimp only [raagEdgeLabel]
          rw [← hε_par h13_rel, X.hyperplaneOf_opp, ← X.hyperplaneOf_opposite_of_isSquare hsq]
        have hlbl4 : X.raagEdgeLabel ε (X.opp e₄) = X.raagEdgeLabel ε e₂ := by
          dsimp only [raagEdgeLabel]
          rw [← hε_par h24_rel, X.hyperplaneOf_opp,
            ← X.hyperplaneOf_opposite_of_isSquare (X.isSquare_rot hsq)]
        have hcomm_lbl : Commute (X.raagEdgeLabel ε e₁) (X.raagEdgeLabel ε e₂) := by
          dsimp only [raagEdgeLabel]; cases ε e₁ <;> cases ε e₂
          exacts [hcomm_gen.inv_left.inv_right, hcomm_gen.inv_left, hcomm_gen.inv_right, hcomm_gen]
        simp only [raagPathLabel_append, raagPathLabel_cons, hlbl3, hlbl4]
        rw [← mul_assoc (X.raagEdgeLabel ε e₁), hcomm_lbl.eq, mul_assoc]

/-- Every square complex with two-sided, non-self-intersecting hyperplanes admits a transverse
orientation whose `raagPathLabel` is homotopy invariant. -/
theorem exists_raagPathLabel_homotopic (hTwo : X.IsTwoSided) (hNoSI : X.HasNoSelfIntersection) : ∃ ε
    : E → Bool, (∀ ⦃e f : E⦄, X.OrientedParallelRel e f → ε e = ε f) ∧ (∀ e : E, ε (X.opp e) = !ε e)
    ∧ ∀ ⦃u v : V⦄ ⦃w₁ w₂ : List E⦄, X.Homotopic u v w₁ w₂ → X.raagPathLabel ε w₁ = X.raagPathLabel ε
    w₂ := let ⟨ε, hpar, hopp⟩ := X.isTwoSided_iff_exists_transverseOrientation.mp hTwo
  ⟨ε, hpar, hopp, fun _ _ _ _ h ↦ raagPathLabel_homotopic hNoSI hpar hopp h⟩
end SpecialSquareComplex
section SpecialWitnesses
/-- Any square complex without direct self-osculations satisfies `NoSharedConsecutiveEdges`. -/
theorem HasNoDirectSelfOsculation.noSharedConsecutiveEdges {V E : Type*} {X : SquareComplex V E}
    (hNoOsc : X.HasNoDirectSelfOsculation) : X.NoSharedConsecutiveEdges := by
  rw [X.noSharedConsecutiveEdges_def]
  intro e₁ e₂ e₃ e₄ e₃' e₄' hsq₁ hsq₂
  have hrel₃ : X.OrientedParallelRel e₃ e₃' := by
    simpa only [X.opp_opp] using OrientedParallelRel.opp
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂, e₃, e₄, hsq₁, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨e₂, e₃', e₄', hsq₂, rfl⟩))
  have hrel₄ : X.OrientedParallelRel e₄ e₄' := by
    simpa only [X.opp_opp] using OrientedParallelRel.opp
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₃, e₄, e₁, X.isSquare_rot hsq₁, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨e₃', e₄', e₁, X.isSquare_rot hsq₂, rfl⟩))
  exact ⟨hNoOsc hrel₃ (Or.inl ((X.isSquare_tgt_two hsq₁).symm.trans (X.isSquare_tgt_two hsq₂))),
    hNoOsc hrel₄ (Or.inr ((X.isSquare_tgt_four hsq₁).trans (X.isSquare_tgt_four hsq₂).symm))⟩

private lemma cubeSquareComplex_dir_sign_of_orientedParallel {n : ℕ}
    {e f : CubeEdge n Set.univ} (h : (cubeSquareComplex n).OrientedParallelRel e f) :
    e.dir = f.dir ∧ e.src e.dir = f.src f.dir := by
  induction h with
  | rel a _ hab =>
    obtain ⟨e₂, e₃, e₄, hsq, rfl⟩ := hab
    obtain ⟨hij, _, he₃_src, he₃_dir, _, _⟩ := (cubeIdealComplex_isSquare_iff a e₂ e₃ e₄).mp hsq
    change a.dir = e₃.dir ∧ a.src a.dir = (flipBit e₃.src e₃.dir) e₃.dir
    rw [he₃_dir, he₃_src]
    refine ⟨rfl, ?_⟩
    rw [flipBit_comm _ hij, flipBit_flipBit, flipBit_apply_ne _ hij]
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

private lemma cubeSquareComplex_dir_of_hyperplaneOf_eq {n : ℕ} {e f : CubeEdge n Set.univ} (h :
    (cubeSquareComplex n).hyperplaneOf e = (cubeSquareComplex n).hyperplaneOf f) : e.dir = f.dir :=
    by
  have hgen := Quot.eq.mp h; clear h
  induction hgen with
  | rel _ _ hab =>
    rcases hab with rfl | ⟨e₂, e₄, hsq⟩
    · rfl
    · exact ((cubeIdealComplex_isSquare_iff _ e₂ _ e₄).mp hsq).2.2.2.1.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every unit $n$-cube square complex `PaperLib.SquareComplex.cubeSquareComplex n` satisfies
`IsSpecial`. -/
theorem isSpecial_cubeSquareComplex (n : ℕ) : (cubeSquareComplex n).IsSpecial := by
  refine ⟨fun e hrel ↦ ?_, fun e₁ e₂ e₃ e₄ hsq heq ↦ ?_, fun e e' hrel hst ↦ ?_,
    fun e e' hcross hsrc ↦ ?_⟩
  · have hsign := (cubeSquareComplex_dir_sign_of_orientedParallel hrel).2
    change e.src e.dir = (flipBit e.src e.dir) e.dir at hsign
    rw [flipBit_self] at hsign
    exact Bool.not_ne_self _ hsign.symm
  · exact ((cubeIdealComplex_isSquare_iff e₁ e₂ e₃ e₄).mp hsq).1
      (cubeSquareComplex_dir_of_hyperplaneOf_eq heq)
  · obtain ⟨hdir, _⟩ := cubeSquareComplex_dir_sign_of_orientedParallel hrel
    rcases hst with hs | ht
    · exact CubeEdge.ext (congrArg Subtype.val hs) hdir
    · have ht' : flipBit e.src e.dir = flipBit e'.src e'.dir := congrArg Subtype.val ht
      rw [← hdir] at ht'
      exact CubeEdge.ext (by simpa [flipBit_flipBit] using congrArg (flipBit · e.dir) ht') hdir
  · have hx : e.src = e'.src := congrArg Subtype.val hsrc
    have hij : e'.dir ≠ e.dir := fun hdir ↦ hcross.1
      (congrArg (cubeSquareComplex n).hyperplaneOf (CubeEdge.ext hx hdir.symm))
    refine ⟨⟨flipBit e.src e.dir, e'.dir, trivial, trivial⟩,
      ⟨flipBit (flipBit e.src e'.dir) e.dir, e.dir, trivial, trivial⟩, ?_⟩
    rw [cubeIdealComplex_isSquare_iff]
    refine ⟨hij, ?_, ?_, rfl, ?_, rfl⟩
    · change e.src = flipBit (flipBit e'.src e'.dir) e'.dir; rw [flipBit_flipBit, hx]
    · change flipBit e.src e.dir = flipBit (flipBit (flipBit e'.src e'.dir) e'.dir) e.dir
      rw [flipBit_flipBit, hx]
    · change flipBit (flipBit e.src e'.dir) e.dir = flipBit (flipBit e'.src e'.dir) e.dir
      rw [hx]

/-- `PaperLib.SquareComplex.k23SquareComplex` fails `HasNoDirectSelfOsculation`. -/
theorem not_hasNoDirectSelfOsculation_k23SquareComplex : ¬
    k23SquareComplex.HasNoDirectSelfOsculation := fun h ↦ not_noSharedConsecutiveEdges_k23.1
    h.noSharedConsecutiveEdges

/-- Concrete square complex failing Haglund–Wise specialness (`¬ k23SquareComplex.IsSpecial`). -/
theorem not_isSpecial_k23SquareComplex : ¬ k23SquareComplex.IsSpecial := fun h ↦
  not_hasNoDirectSelfOsculation_k23SquareComplex h.2.2.1
end SpecialWitnesses
end SquareComplex
end PaperLib

/-! ### 4. Virtual Specialness, Mihailova's Non-LERF Witness, and Conjugacy Separability -/
namespace PaperLib.SimpleGraph
open _root_.SimpleGraph
/-- Every Right-Angled Artin Group `Γ.RightAngledArtinGroup` is torsion-free (`IsMulTorsionFree`),
proved via `Γ.GraphProduct (fun _ ↦ Multiplicative ℤ)`. -/
theorem isMulTorsionFree_rightAngledArtinGroup {V : Type*} (Γ : _root_.SimpleGraph V) :
    IsMulTorsionFree Γ.RightAngledArtinGroup := by
  let φ : Γ.RightAngledArtinGroup →* Γ.GraphProduct (fun _ : V ↦ Multiplicative ℤ) :=
    Γ.raagLift (fun v ↦ .of Γ _ v (.ofAdd 1)) fun h ↦ GraphProduct.commute_of_adj h _ _
  let ψ : Γ.GraphProduct (fun _ : V ↦ Multiplicative ℤ) →* Γ.RightAngledArtinGroup :=
    GraphProduct.lift (fun v ↦ ⟨⟨fun m ↦ Γ.raagGen v ^ m.toAdd, by simp⟩,
      fun a b ↦ by dsimp only; rw [toAdd_mul, zpow_add]⟩) fun _ _ h a b ↦
        (Γ.commute_raagGen_of_adj h).zpow_zpow a.toAdd b.toAdd
  have hcomp : ψ.comp φ = MonoidHom.id _ := Γ.raag_hom_ext fun v ↦ by simp [φ, ψ]
  have hφ_inj : Function.Injective φ :=
    Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hcomp x
  exact .of_not_isOfFinOrder fun x hx hfin ↦
    not_isOfFinOrder_of_isMulTorsionFree (fun h1 ↦ hx (hφ_inj (h1.trans (map_one φ).symm)))
      (φ.isOfFinOrder hfin)
end PaperLib.SimpleGraph
namespace PaperLib.Group
open _root_.Group
/-- `G` is **virtually special** (`PaperLib.Group.IsVirtuallySpecial`) if a finite-index subgroup
`K ≤ G` embeds injectively into `Γ.RightAngledArtinGroup` for some `Γ : SimpleGraph (Fin m)`. -/
def IsVirtuallySpecial (G : Type u) [Group G] : Prop := ∃ (m : ℕ) (Γ : _root_.SimpleGraph (Fin m))
    (K : Subgroup G), K.FiniteIndex ∧ ∃ φ : K →* Γ.RightAngledArtinGroup, Function.Injective φ

theorem isVirtuallySpecial_def (G : Type u) [Group G] : IsVirtuallySpecial G = ∃ (m : ℕ) (Γ :
    _root_.SimpleGraph (Fin m)) (K : Subgroup G), K.FiniteIndex ∧ ∃ φ : K →*
    Γ.RightAngledArtinGroup, Function.Injective φ := by rfl

@[grind =] theorem isVirtuallySpecial_iff {G : Type u} [Group G] : IsVirtuallySpecial G ↔ ∃ (m
    : ℕ) (Γ : _root_.SimpleGraph (Fin m)) (K : Subgroup G), K.FiniteIndex ∧ ∃ φ : K →*
    Γ.RightAngledArtinGroup, Function.Injective φ := by rfl

/-- `PaperLib.Group.IsVirtuallySpecial` pulls back along injective group homomorphisms. -/
theorem IsVirtuallySpecial.of_injective {G : Type u} {H : Type v} [Group G] [Group H] (hG :
    IsVirtuallySpecial G) (f : H →* G) (hf : Function.Injective f) : IsVirtuallySpecial H := by
  obtain ⟨m, Γ, K, _, φ, hφ⟩ := hG
  let K' : Subgroup H := K.comap f
  have _ : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let qMap : H ⧸ K' → G ⧸ K := Quotient.lift (fun h ↦ QuotientGroup.mk (f h)) fun a b hab ↦
    QuotientGroup.eq.mpr (by simpa only [K', Subgroup.mem_comap, map_mul, map_inv] using
      QuotientGroup.leftRel_apply.mp hab)
  have hqInj : Function.Injective qMap :=
    Quotient.ind₂ fun a b hab ↦ Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
      simpa only [K', Subgroup.mem_comap, map_mul, map_inv] using QuotientGroup.eq.mp hab
  have _ : Finite (H ⧸ K') := Finite.of_injective qMap hqInj
  exact ⟨m, Γ, K', Subgroup.finiteIndex_of_finite_quotient, φ.comp (f.restrict fun _ hx ↦ hx),
    hφ.comp fun _ _ hab ↦ Subtype.ext (hf (congrArg Subtype.val hab))⟩

/-- Group isomorphism invariance of `PaperLib.Group.IsVirtuallySpecial`. -/
theorem isVirtuallySpecial_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsVirtuallySpecial G ↔ IsVirtuallySpecial H := ⟨fun h ↦ h.of_injective e.symm.toMonoidHom
    e.symm.injective,
   fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Every virtually special group is residually finite (`Group.ResiduallyFinite`). -/
theorem IsVirtuallySpecial.residuallyFinite {G : Type u} [Group G] (hG : IsVirtuallySpecial G) :
    ResiduallyFinite G := by
  obtain ⟨m, Γ, K, hK_fi, φ, hφ⟩ := hG
  have hRF_K : ResiduallyFinite K := by
    rw [residuallyFinite_iff_forall_finiteIndexNormalSubgroup]; intro x hx
    exact hφ <| (map_one φ).symm ▸ eq_one_of_forall_finiteIndexNormalSubgroup (φ x)
      fun N ↦ hx (N.comap φ)
  have hsep_bot_K : ((⊥ : Subgroup G).subgroupOf K).IsSeparable := by
    have heq : (⊥ : Subgroup G).subgroupOf K = (⊥ : Subgroup K) := by ext x; simp
    rwa [heq, Subgroup.isSeparable_bot_iff]
  exact Subgroup.isSeparable_bot_iff.mp
    (@Subgroup.IsSeparable.of_subgroupOf_finiteIndex G _ ⊥ K hK_fi bot_le hsep_bot_K)

/-- Every virtually special group admits a finite-index subgroup satisfying `IsMulTorsionFree`. -/
theorem IsVirtuallySpecial.exists_finiteIndex_isMulTorsionFree {G : Type u} [Group G] (hG :
    IsVirtuallySpecial G) : ∃ K : Subgroup G, K.FiniteIndex ∧ IsMulTorsionFree K := by
  obtain ⟨_, Γ, K, hK_fi, φ, hφ⟩ := hG
  have _ : IsMulTorsionFree Γ.RightAngledArtinGroup :=
    PaperLib.SimpleGraph.isMulTorsionFree_rightAngledArtinGroup Γ
  exact ⟨K, hK_fi, .of_not_isOfFinOrder fun x hx hfin ↦
    not_isOfFinOrder_of_isMulTorsionFree (fun h1 ↦ hx (hφ (h1.trans (map_one φ).symm)))
      (φ.isOfFinOrder hfin)⟩

/-- Every finite group is virtually special. -/
theorem isVirtuallySpecial_of_finite (G : Type u) [Group G] [Finite G] : IsVirtuallySpecial G := ⟨0,
    ⊥, ⊥, inferInstance, 1, fun a b _ ↦ Subsingleton.elim a b⟩
end PaperLib.Group
namespace PaperLib.SimpleGraph
open _root_.SimpleGraph
/-- Every Right-Angled Artin Group on a finite vertex type `[Finite V]` is virtually special. -/
theorem isVirtuallySpecial_rightAngledArtinGroup {V : Type*} [Finite V] (Γ : _root_.SimpleGraph V) :
    PaperLib.Group.IsVirtuallySpecial Γ.RightAngledArtinGroup := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Γ' : _root_.SimpleGraph (Fin (Fintype.card V)) := _root_.SimpleGraph.comap e.symm Γ
  let φ : Γ.RightAngledArtinGroup →* Γ'.RightAngledArtinGroup :=
    Γ.raagLift (fun v ↦ Γ'.raagGen (e v)) fun {u v} h ↦
      Γ'.commute_raagGen_of_adj (by change Γ.Adj (e.symm (e u)) (e.symm (e v)); simpa using h)
  let ψ : Γ'.RightAngledArtinGroup →* Γ.RightAngledArtinGroup :=
    Γ'.raagLift (fun i ↦ Γ.raagGen (e.symm i)) fun h ↦ Γ.commute_raagGen_of_adj h
  have hcomp : ψ.comp φ = MonoidHom.id _ := Γ.raag_hom_ext fun v ↦ by simp [φ, ψ]
  have hφ_inj : Function.Injective φ :=
    Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hcomp x
  exact ⟨Fintype.card V, Γ', ⊤, inferInstance, φ.comp Subgroup.topEquiv.toMonoidHom,
    fun a b hab ↦ Subgroup.topEquiv.injective (hφ_inj (by exact hab))⟩
end PaperLib.SimpleGraph
namespace PaperLib.Group
open _root_.Group
/-- `Multiplicative ℤ` is virtually special. -/
theorem isVirtuallySpecial_multiplicative_int : IsVirtuallySpecial (Multiplicative ℤ) := by
  let e : (⊤ : _root_.SimpleGraph (Fin 1)).RightAngledArtinGroup ≃* Multiplicative ℤ :=
    _root_.SimpleGraph.completeRightAngledArtinEquiv.trans
      { toFun := fun f ↦ .ofAdd (Multiplicative.toAdd f 0)
        invFun := fun z ↦ .ofAdd (Finsupp.single 0 (Multiplicative.toAdd z))
        left_inv := fun _ ↦
          Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ by fin_cases i; simp)
        right_inv := fun _ ↦ by simp
        map_mul' := fun _ _ ↦ by simp }
  exact (isVirtuallySpecial_congr e).mp
    (PaperLib.SimpleGraph.isVirtuallySpecial_rightAngledArtinGroup (⊤ : _root_.SimpleGraph (Fin 1)))

/-- Every finitely generated free group `FreeGroup (Fin n)` is virtually special. -/
theorem isVirtuallySpecial_freeGroup (n : ℕ) : IsVirtuallySpecial (FreeGroup (Fin n)) :=
    (isVirtuallySpecial_congr _root_.SimpleGraph.freeGroupEquivRightAngledArtinBot).mpr
    (PaperLib.SimpleGraph.isVirtuallySpecial_rightAngledArtinGroup (⊥ : _root_.SimpleGraph (Fin n)))

/-- `FreeGroup (Fin 2) × FreeGroup (Fin 2)` embeds into the RAAG of $K_{2, 2}$ on `Fin 4` and is
therefore special (`PaperLib.Group.IsVirtuallySpecial`). -/
theorem isVirtuallySpecial_freeGroup_fin_two_prod : IsVirtuallySpecial (FreeGroup (Fin 2) ×
    FreeGroup (Fin 2)) := by
  let Γ : _root_.SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let i₁ : FreeGroup (Fin 2) →* Γ.RightAngledArtinGroup :=
    FreeGroup.lift fun k ↦ Γ.raagGen ⟨k.val, by omega⟩
  let i₂ : FreeGroup (Fin 2) →* Γ.RightAngledArtinGroup :=
    FreeGroup.lift fun k ↦ Γ.raagGen ⟨k.val + 2, by omega⟩
  have hcomm (x y : FreeGroup (Fin 2)) : Commute (i₁ x) (i₂ y) := by
    induction x with
    | one => rw [map_one]; exact Commute.one_left _
    | of k =>
      induction y with
      | one => rw [map_one]; exact Commute.one_right _
      | of l =>
        have hadj : Γ.Adj ⟨k.val, by omega⟩ ⟨l.val + 2, by omega⟩ :=
          Or.inl ⟨k.isLt, Nat.le_add_left 2 l.val⟩
        simpa only [i₁, i₂, FreeGroup.lift_apply_of] using Γ.commute_raagGen_of_adj hadj
      | inv_of _ ihy => rw [map_inv]; exact ihy.inv_right
      | mul _ _ ih₁ ih₂ => rw [map_mul]; exact ih₁.mul_right ih₂
    | inv_of _ ihx => rw [map_inv]; exact ihx.inv_left
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact ih₁.mul_left ih₂
  let φ : FreeGroup (Fin 2) × FreeGroup (Fin 2) →* Γ.RightAngledArtinGroup :=
    { toFun := fun p ↦ i₁ p.1 * i₂ p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc i₁ p.1 * i₁ q.1 * (i₂ p.2 * i₂ q.2)
            = i₁ p.1 * (i₁ q.1 * i₂ p.2) * i₂ q.2 := by group
          _ = i₁ p.1 * (i₂ p.2 * i₁ q.1) * i₂ q.2 := by rw [(hcomm q.1 p.2).eq]
          _ = i₁ p.1 * i₂ p.2 * (i₁ q.1 * i₂ q.2) := by group }
  let f : Fin 4 → FreeGroup (Fin 2) × FreeGroup (Fin 2) := fun u ↦
    if hu : u.val < 2 then (.of ⟨u.val, hu⟩, 1) else (1, .of ⟨u.val - 2, by omega⟩)
  let r : Γ.RightAngledArtinGroup →* FreeGroup (Fin 2) × FreeGroup (Fin 2) :=
    Γ.raagLift f fun {u v} h ↦ by
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have hnv : ¬ v.val < 2 := by omega
        simp only [f, hu, hnv, ↓reduceDIte]
        exact Commute.prod (Commute.one_right _) (Commute.one_left _)
      · have hnu : ¬ u.val < 2 := by omega
        simp only [f, hv, hnu, ↓reduceDIte]
        exact Commute.prod (Commute.one_left _) (Commute.one_right _)
  have hr₁ (x : FreeGroup (Fin 2)) : r (i₁ x) = (x, 1) := by
    induction x with
    | one => rw [map_one, map_one]; rfl
    | of k =>
      dsimp only [i₁, r]
      rw [FreeGroup.lift_apply_of, _root_.SimpleGraph.raagLift_raagGen]
      fin_cases k <;> rfl
    | inv_of k ih => rw [map_inv, map_inv, ih]; rfl
    | mul a b iha ihb => rw [map_mul, map_mul, iha, ihb, Prod.mk_mul_mk, mul_one]
  have hr₂ (y : FreeGroup (Fin 2)) : r (i₂ y) = (1, y) := by
    induction y with
    | one => rw [map_one, map_one]; rfl
    | of k =>
      dsimp only [i₂, r]
      rw [FreeGroup.lift_apply_of, _root_.SimpleGraph.raagLift_raagGen]
      fin_cases k <;> rfl
    | inv_of k ih => rw [map_inv, map_inv, ih]; rfl
    | mul a b iha ihb => rw [map_mul, map_mul, iha, ihb, Prod.mk_mul_mk, mul_one]
  have hleft : Function.LeftInverse r φ := fun ⟨x, y⟩ ↦ by
    change r (i₁ x * i₂ y) = (x, y); rw [map_mul, hr₁ x, hr₂ y, Prod.mk_mul_mk, mul_one, one_mul]
  exact (PaperLib.SimpleGraph.isVirtuallySpecial_rightAngledArtinGroup Γ).of_injective φ
    hleft.injective

/-- **Mihailova's theorem for special groups**: `FreeGroup (Fin 2) × FreeGroup (Fin 2)` is virtually
special (in fact special) yet fails `Group.IsLERF`. -/
theorem isVirtuallySpecial_and_not_isLERF_freeGroup_fin_two_prod : IsVirtuallySpecial (FreeGroup
    (Fin 2) × FreeGroup (Fin 2)) ∧ ¬ IsLERF (FreeGroup (Fin 2) × FreeGroup (Fin 2)) :=
    ⟨isVirtuallySpecial_freeGroup_fin_two_prod, not_isLERF_freeGroup_fin_two_prod⟩
section ConjugacySeparable
/-- `G` is **conjugacy separable** (`PaperLib.Group.IsConjugacySeparable`) if non-conjugate elements
remain non-conjugate in `G ⧸ N.toSubgroup` for some `N : FiniteIndexNormalSubgroup G`. -/
def IsConjugacySeparable (G : Type u) [Group G] : Prop := ∀ ⦃x y : G⦄, ¬ IsConj x y → ∃ N :
    FiniteIndexNormalSubgroup G, ¬ IsConj (x : G ⧸ N.toSubgroup) (y : G ⧸ N.toSubgroup)

theorem isConjugacySeparable_def (G : Type u) [Group G] : IsConjugacySeparable G = (∀ ⦃x y : G⦄, ¬
    IsConj x y → ∃ N : FiniteIndexNormalSubgroup G, ¬ IsConj (x : G ⧸ N.toSubgroup) (y : G ⧸
    N.toSubgroup)) := by rfl

@[grind =] theorem isConjugacySeparable_iff {G : Type u} [Group G] : IsConjugacySeparable G ↔
    ∀ ⦃x y : G⦄, ¬ IsConj x y → ∃ N : FiniteIndexNormalSubgroup G, ¬ IsConj (x : G ⧸ N.toSubgroup)
    (y : G ⧸ N.toSubgroup) := by rfl

/-- Criterion for `PaperLib.Group.IsConjugacySeparable` via homomorphisms into finite groups. -/
theorem IsConjugacySeparable.of_forall_exists_finite_monoidHom {G : Type u} [Group G] (h : ∀ ⦃x y :
    G⦄, ¬ IsConj x y → ∃ (Q : Type v) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), ¬ IsConj (φ x) (φ
    y)) : IsConjugacySeparable G := fun _ _ hxy ↦ by
  obtain ⟨Q, _, _, φ, hφ⟩ := h hxy
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  exact ⟨.ofSubgroup φ.ker, fun hc ↦ hφ (by simpa using (QuotientGroup.kerLift φ).map_isConj hc)⟩

/-- Surjective finite-quotient characterization of `PaperLib.Group.IsConjugacySeparable`. -/
theorem isConjugacySeparable_iff_exists_finite_quotient (G : Type u) [Group G] :
    IsConjugacySeparable G ↔ ∀ ⦃x y : G⦄, ¬ IsConj x y → ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q)
    (φ : G →* Q), Function.Surjective φ ∧ ¬ IsConj (φ x) (φ y) := ⟨fun hG _ _ hxy ↦
    let ⟨N, hN⟩ := hG hxy
    ⟨G ⧸ N.toSubgroup, inferInstance, Subgroup.finite_quotient_of_finiteIndex,
      QuotientGroup.mk' N.toSubgroup, QuotientGroup.mk'_surjective N.toSubgroup, hN⟩,
   fun h ↦ IsConjugacySeparable.of_forall_exists_finite_monoidHom
    fun _ _ hxy ↦ let ⟨Q, gQ, fQ, φ, _, hφ⟩ := h hxy; ⟨Q, gQ, fQ, φ, hφ⟩⟩

/-- Every conjugacy separable group is residually finite (`Group.ResiduallyFinite`). -/
theorem IsConjugacySeparable.residuallyFinite {G : Type u} [Group G] (hG : IsConjugacySeparable G) :
    ResiduallyFinite G := by
  rw [residuallyFinite_iff_exists_finiteIndexNormalSubgroup]; intro g hg
  have hnc : ¬ IsConj g 1 := fun hc ↦ hg (by
    obtain ⟨c, hcg⟩ := isConj_iff.mp hc.symm; simpa using hcg.symm)
  obtain ⟨N, hN⟩ := hG hnc
  exact ⟨N, fun hgN ↦ hN ((QuotientGroup.eq_one_iff g).mpr hgN ▸ IsConj.refl 1)⟩

/-- Every finite group is conjugacy separable. -/
theorem isConjugacySeparable_of_finite (G : Type u) [Group G] [Finite G] : IsConjugacySeparable G :=
    IsConjugacySeparable.of_forall_exists_finite_monoidHom fun _ _ hxy ↦ ⟨G, inferInstance,
    inferInstance, MonoidHom.id G, hxy⟩

/-- Every residually finite commutative group is conjugacy separable. -/
theorem isConjugacySeparable_of_commGroup (G : Type u) [CommGroup G] [ResiduallyFinite G] :
    IsConjugacySeparable G := fun x y hxy ↦ by
  obtain ⟨N, hN⟩ := exists_finiteIndexNormalSubgroup_of_residuallyFinite x y
    fun heq ↦ hxy (heq ▸ IsConj.refl x)
  exact ⟨N, fun hc ↦ hN (isConj_iff_eq.mp hc)⟩

/-- Direct products of conjugacy separable groups are conjugacy separable. -/
theorem IsConjugacySeparable.prod {G : Type u} {H : Type v} [Group G] [Group H] (hG :
    IsConjugacySeparable G) (hH : IsConjugacySeparable H) : IsConjugacySeparable (G × H) := by
  refine IsConjugacySeparable.of_forall_exists_finite_monoidHom.{_, max u v} ?_
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ hnot
  have hnot_and : ¬ (IsConj g₁ g₂ ∧ IsConj h₁ h₂) := fun ⟨hc₁, hc₂⟩ ↦ hnot <| by
    obtain ⟨a, ha⟩ := isConj_iff.mp hc₁; obtain ⟨b, hb⟩ := isConj_iff.mp hc₂
    exact isConj_iff.mpr ⟨(a, b), Prod.ext ha hb⟩
  rcases not_and_or.mp hnot_and with hg | hh
  · obtain ⟨N, hN⟩ := hG hg
    have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    exact ⟨ULift.{v} (G ⧸ N.toSubgroup), inferInstance, inferInstance,
      MulEquiv.ulift.symm.toMonoidHom.comp
        ((QuotientGroup.mk' N.toSubgroup).comp (MonoidHom.fst G H)),
      fun hc ↦ hN (by simpa using MulEquiv.ulift.toMonoidHom.map_isConj hc)⟩
  · obtain ⟨M, hM⟩ := hH hh
    have : Finite (H ⧸ M.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    exact ⟨ULift.{u} (H ⧸ M.toSubgroup), inferInstance, inferInstance,
      MulEquiv.ulift.symm.toMonoidHom.comp
        ((QuotientGroup.mk' M.toSubgroup).comp (MonoidHom.snd G H)),
      fun hc ↦ hM (by simpa using MulEquiv.ulift.toMonoidHom.map_isConj hc)⟩

/-- Group retractions preserve conjugacy separability (`r ∘ i = id_H`). -/
theorem IsConjugacySeparable.of_retract {G : Type u} {H : Type v} [Group G] [Group H] (hG :
    IsConjugacySeparable G) {i : H →* G} {r : G →* H} (hri : Function.LeftInverse r i) :
    IsConjugacySeparable H := IsConjugacySeparable.of_forall_exists_finite_monoidHom fun x y hxy ↦
    let ⟨N, hN⟩ := hG (fun hc ↦ hxy (by simpa [hri x, hri y] using r.map_isConj hc))
    have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    ⟨G ⧸ N.toSubgroup, inferInstance, inferInstance, (QuotientGroup.mk' N.toSubgroup).comp i, hN⟩

/-- Group isomorphism invariance of `PaperLib.Group.IsConjugacySeparable`. -/
theorem isConjugacySeparable_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsConjugacySeparable G ↔ IsConjugacySeparable H := ⟨fun h ↦ h.of_retract (i :=
    e.symm.toMonoidHom) (r := e.toMonoidHom) e.apply_symm_apply,
   fun h ↦ h.of_retract (i := e.toMonoidHom) (r := e.symm.toMonoidHom) e.symm_apply_apply⟩

/-- `Multiplicative ℤ` is conjugacy separable, while `Multiplicative ℚ` is not. -/
theorem isConjugacySeparable_multiplicative_int_and_not_rat : IsConjugacySeparable (Multiplicative
    ℤ) ∧ ¬ IsConjugacySeparable (Multiplicative ℚ) := ⟨isConjugacySeparable_of_commGroup
    (Multiplicative ℤ),
   fun h ↦ not_residuallyFinite_multiplicative_rat h.residuallyFinite⟩
end ConjugacySeparable
end PaperLib.Group

/-! ### 5. Agol's Virtual Specialness Theorem, Corollaries, and Sharpness -/
namespace PaperLib.CubicalComplex
/-- **Agol's virtual specialness theorem** (Agol 2013, *Doc. Math.* 18, 1045–1087, Thm. 1.1;
Haglund–Wise 2008, *Geom. Funct. Anal.* 17(5), 1551–1620, Thm. 4.2): every word-hyperbolic group
`G` acting by Hamming isometries with finite vertex stabilizers and finitely many vertex orbits on
a nonempty locally finite median cube set `V ⊆ {false, true} ^ H` is virtually special. -/
megatheorem agol_isVirtuallySpecial_of_isWordHyperbolicGroup {G : Type u} [Group G] (hHyp :
    TauCeti.IsWordHyperbolicGroup G) {H : Type v} {V : Set (H → Bool)} [IsMedianCubeSet V]
    [IsLocallyFiniteCubeSet V] (hV : V.Nonempty) [MulAction G V] (hiso : ∀ (g : G) (u v : V),
    (diffSet (g • u).1 (g • v).1).ncard = (diffSet u.1 v.1).ncard) (hstab : ∀ v : V, {g : G | g • v
    = v}.Finite) (hcocmp : ∃ F : Set V, F.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ F) :
    PaperLib.Group.IsVirtuallySpecial G

/-- Every word-hyperbolic group acting properly and cocompactly by Hamming isometries on a nonempty
locally finite median cube set is residually finite. -/
@[megatheorem_corollary]
theorem residuallyFinite_of_isWordHyperbolicGroup_medianCubeAction {G : Type u} [Group G] (hHyp :
    TauCeti.IsWordHyperbolicGroup G) {H : Type v} {V : Set (H → Bool)} [IsMedianCubeSet V]
    [IsLocallyFiniteCubeSet V] (hV : V.Nonempty) [MulAction G V] (hiso : ∀ (g : G) (u v : V),
    (diffSet (g • u).1 (g • v).1).ncard = (diffSet u.1 v.1).ncard) (hstab : ∀ v : V, {g : G | g • v
    = v}.Finite) (hcocmp : ∃ F : Set V, F.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ F) :
    _root_.Group.ResiduallyFinite G :=
    (agol_isVirtuallySpecial_of_isWordHyperbolicGroup hHyp hV hiso hstab hcocmp).residuallyFinite

/-- Every word-hyperbolic group acting properly and cocompactly by Hamming isometries on a nonempty
locally finite median cube set is virtually torsion-free. -/
@[megatheorem_corollary]
theorem exists_finiteIndex_isMulTorsionFree_of_isWordHyperbolicGroup_medianCubeAction {G : Type u}
    [Group G] (hHyp : TauCeti.IsWordHyperbolicGroup G) {H : Type v} {V : Set (H → Bool)}
    [IsMedianCubeSet V] [IsLocallyFiniteCubeSet V] (hV : V.Nonempty) [MulAction G V] (hiso : ∀ (g :
    G) (u v : V), (diffSet (g • u).1 (g • v).1).ncard = (diffSet u.1 v.1).ncard) (hstab : ∀ v : V,
    {g : G | g • v = v}.Finite) (hcocmp : ∃ F : Set V, F.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ F) : ∃ K
    : Subgroup G, K.FiniteIndex ∧ IsMulTorsionFree K :=
    (agol_isVirtuallySpecial_of_isWordHyperbolicGroup hHyp hV hiso hstab
    hcocmp).exists_finiteIndex_isMulTorsionFree
end PaperLib.CubicalComplex
namespace PaperLib.Wallspace.IndexedWallspace
open _root_.Wallspace _root_.Wallspace.IndexedWallspace
/-- Sageev–Agol virtual specialness corollary for equivariant actions of word-hyperbolic groups on
reduced bipartition wallspaces with locally finite dual cube set. -/
@[megatheorem_corollary]
theorem isVirtuallySpecial_of_isWordHyperbolicGroup_sageev {G X ι : Type*} [Group G] [MulAction G X]
    [MulAction G (ι × Bool)] (hHyp : TauCeti.IsWordHyperbolicGroup G)
    {W : IndexedWallspace X ι} (hW : IsReducedBipartitionWallspace W)
    (heq : IsEquivariantWallspaceAction G W) (x₀ : X)
    [PaperLib.CubicalComplex.IsLocallyFiniteCubeSet (sageevCubeSet W x₀)]
    (hstab : ∀ v : sageevCubeSet W x₀,
      {g : G | (sageevCubeMulAction hW heq x₀).toSMul.smul g v = v}.Finite)
    (hcocmp : ∃ F : Set (sageevCubeSet W x₀), F.Finite ∧
      ∀ v : sageevCubeSet W x₀, ∃ g : G,
        (sageevCubeMulAction hW heq x₀).toSMul.smul g v ∈ F) :
    PaperLib.Group.IsVirtuallySpecial G := by
  let _ : PaperLib.CubicalComplex.IsMedianCubeSet (sageevCubeSet W x₀) :=
    isMedianCubeSet_sageevCubeSet hW x₀
  let _ : MulAction G (sageevCubeSet W x₀) := sageevCubeMulAction hW heq x₀
  exact PaperLib.CubicalComplex.agol_isVirtuallySpecial_of_isWordHyperbolicGroup hHyp
    ⟨principalOrientation W x₀, principalOrientation_mem_sageevCubeSet hW x₀ x₀⟩
    (ncard_diffSet_sageevCubeMulAction hW heq x₀) hstab hcocmp
end PaperLib.Wallspace.IndexedWallspace
namespace PaperLib.Group
open _root_.Group
/-- Sharpness counterexample (under standard Lean axioms): `Multiplicative ℚ` is not virtually
special, since `Multiplicative ℚ` is not residually finite. -/
theorem not_isVirtuallySpecial_multiplicative_rat : ¬ IsVirtuallySpecial (Multiplicative ℚ) := fun h
    ↦ not_residuallyFinite_multiplicative_rat h.residuallyFinite

/-- Sharpness counterexample (under standard Lean axioms) refuting dropping
`TauCeti.IsWordHyperbolicGroup`: no infinite simple group is virtually special (applicable to the
Burger–Mozes 2000 finitely presented torsion-free infinite simple groups acting freely and
cocompactly on products of two regular trees). -/
theorem not_isVirtuallySpecial_of_infinite_of_isSimpleGroup (G : Type u) [Group G] [Infinite G]
    [IsSimpleGroup G] : ¬ IsVirtuallySpecial G := by
  intro hVS
  have _ : ResiduallyFinite G := hVS.residuallyFinite
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hgN⟩ := exists_finiteIndexNormalSubgroup_notMem g hg
  rcases N.isNormal'.eq_bot_or_eq_top with hbot | htop
  · have hfinQ : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    have hfinB : Finite (G ⧸ (⊥ : Subgroup G)) := hbot ▸ hfinQ
    have : Finite G := Finite.of_equiv _ (QuotientGroup.quotientBot (G := G)).toEquiv
    exact not_finite G
  · have hmem : g ∈ N.toSubgroup := htop.symm ▸ Subgroup.mem_top g
    exact hgN (FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp hmem)
end PaperLib.Group
namespace PaperLib.CubicalComplex
/-- Sharpness witness (under standard Lean axioms) for dropping word-hyperbolicity and finite
vertex stabilizers: `Multiplicative ℚ` acts trivially by Hamming isometries and with one vertex
orbit on `{fun _ : Unit ↦ false}`, yet fails `PaperLib.Group.IsVirtuallySpecial`. -/
theorem exists_medianCubeAction_not_isVirtuallySpecial_without_finite_stabilizers : ∃ (V : Set (Unit
    → Bool)) (_ : IsMedianCubeSet V) (_ : IsLocallyFiniteCubeSet V) (act : MulAction (Multiplicative
    ℚ) V), V.Nonempty ∧ (∀ (g : Multiplicative ℚ) (u v : V), (diffSet (act.toSMul.smul g u).1
    (act.toSMul.smul g v).1).ncard = (diffSet u.1 v.1).ncard) ∧ (∃ F : Set V, F.Finite ∧ ∀ v : V, ∃
    g : Multiplicative ℚ, act.toSMul.smul g v ∈ F) ∧ ¬ PaperLib.Group.IsVirtuallySpecial
    (Multiplicative ℚ) := by
  let v₀ : Unit → Bool := fun _ ↦ false
  let V : Set (Unit → Bool) := {v₀}
  have hmed : IsMedianCubeSet V :=
    { isMedianClosed := by
        rintro _ _ _ rfl rfl rfl; change Subcube.median v₀ v₀ v₀ = v₀; ext; simp [v₀]
      finite_diffSet := by rintro _ _ rfl rfl; simp
      exists_flip_mem := by rintro _ _ rfl rfl hne; exact (hne rfl).elim }
  have hloc : IsLocallyFiniteCubeSet V := ⟨by rintro _ rfl; exact Set.toFinite _⟩
  let act : MulAction (Multiplicative ℚ) V :=
    { smul := fun _ v ↦ v, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  exact ⟨V, hmed, hloc, act, ⟨v₀, rfl⟩, fun _ _ _ ↦ rfl,
    ⟨Set.univ, Set.finite_univ, fun _ ↦ ⟨1, trivial⟩⟩,
    PaperLib.Group.not_isVirtuallySpecial_multiplicative_rat⟩

open _root_.Wallspace _root_.Wallspace.IndexedWallspace
  PaperLib.Wallspace PaperLib.Wallspace.IndexedWallspace in
example :
    ∃ (G : Type) (_ : Group G) (_ : Infinite G) (H : Type) (V : Set (H → Bool))
      (_ : Infinite V) (_ : IsMedianCubeSet V) (_ : IsLocallyFiniteCubeSet V)
      (act : MulAction G V),
      TauCeti.IsWordHyperbolicGroup G ∧ V.Nonempty ∧
        (∀ (g : G) (u v : V),
          (diffSet (act.toSMul.smul g u).1 (act.toSMul.smul g v).1).ncard =
            (diffSet u.1 v.1).ncard) ∧
        (∀ v : V, {g : G | act.toSMul.smul g v = v}.Finite) ∧
        (∃ F : Set V, F.Finite ∧ ∀ v : V, ∃ g : G, act.toSMul.smul g v ∈ F) ∧
        PaperLib.Group.IsVirtuallySpecial G := by
  let V := sageevCubeSet intCutWallspace 0
  have hmem (n : ℤ) : principalOrientation intCutWallspace n ∈ V :=
    principalOrientation_mem_sageevCubeSet isReducedBipartitionWallspace_intCutWallspace 0 n
  have hchar : ∀ σ ∈ V, ∃ n : ℤ, σ = principalOrientation intCutWallspace n := by
    intro σ ⟨hcons, hfin⟩
    have hmono : ∀ {i j : ℤ}, i ≤ j → σ j = true → σ i = true := by
      intro i j hij hj; by_contra hi
      have hif : σ i = false := Bool.eq_false_iff.mpr hi
      obtain ⟨z, hzi, hzj⟩ := hcons i j
      rw [hif, halfspace_false, intCutWallspace_wall, intCutWall_left] at hzi
      rw [hj, halfspace_true, intCutWallspace_wall, intCutWall_right] at hzj
      simp only [Set.mem_ofPred_eq] at hzi hzj; omega
    have hbd_above : BddAbove {i : ℤ | σ i = true} := by
      have hsub : {i : ℤ | σ i = true} ⊆
          (diffSet σ (principalOrientation intCutWallspace 0)) ∪ Set.Iio 0 := by
        intro i hi; by_cases hi0 : i < 0
        · exact Or.inr hi0
        · left; change σ i ≠ principalOrientation intCutWallspace 0 i; rw [hi]
          intro heq
          have h0 : (0 : ℤ) ∈ (intCutWallspace.wall i).right :=
            principalOrientation_eq_true_iff.mp heq.symm
          simp only [intCutWallspace_wall, intCutWall_right, Set.mem_ofPred_eq] at h0; omega
      have hfin_pos : ({i : ℤ | σ i = true} ∩ Set.Ici 0).Finite := hfin.subset fun i hi ↦ by
        rcases hsub hi.1 with h | h
        · exact h
        · exact absurd hi.2 (not_le_of_gt (Set.mem_Iio.mp h))
      obtain ⟨M, hM⟩ := hfin_pos.bddAbove
      refine ⟨max M 0, fun i hi ↦ ?_⟩
      by_cases hi0 : 0 ≤ i
      · exact (hM ⟨hi, hi0⟩).trans (le_max_left M 0)
      · exact (le_of_not_ge hi0).trans (le_max_right M 0)
    have hne : {i : ℤ | σ i = true}.Nonempty := by
      have hcof : ∃ i : ℤ, i < 0 ∧
          i ∉ diffSet σ (principalOrientation intCutWallspace 0) := by
        by_contra hall; push Not at hall
        exact (Set.Iio_infinite (0 : ℤ)) (hfin.subset fun i hi ↦ hall i hi)
      obtain ⟨i, hi0, hnd⟩ := hcof
      refine ⟨i, ?_⟩
      change σ i = true
      have heq : σ i = principalOrientation intCutWallspace 0 i := by by_contra hne; exact hnd hne
      rw [heq, principalOrientation_eq_true_iff]; simp [hi0]
    obtain ⟨m, hm, hm_max⟩ := Int.exists_greatest_of_bdd hbd_above hne
    refine ⟨m + 1, funext fun i ↦ ?_⟩
    by_cases him : i ≤ m
    · rw [hmono him hm]; symm; rw [principalOrientation_eq_true_iff]; simp; omega
    · have hf : σ i = false := Bool.eq_false_iff.mpr fun ht ↦ him (hm_max i ht)
      rw [hf]; symm; rw [principalOrientation_eq_false_iff]; simp; omega
  have hpinj : Function.Injective (fun n : ℤ ↦ principalOrientation intCutWallspace n) := by
    intro a b hab
    have h : principalOrientation intCutWallspace a a =
        principalOrientation intCutWallspace b a := congrFun hab a
    have ha : principalOrientation intCutWallspace a a = false := by
      rw [principalOrientation_eq_false_iff]; simp
    by_cases hlt : a < b
    · have hb : principalOrientation intCutWallspace b a = true := by
        rw [principalOrientation_eq_true_iff]; simp [hlt]
      rw [h, hb] at ha; cases ha
    · by_cases hgt : b < a
      · have h' : principalOrientation intCutWallspace a b =
            principalOrientation intCutWallspace b b := congrFun hab b
        have hb : principalOrientation intCutWallspace b b = false := by
          rw [principalOrientation_eq_false_iff]; simp
        have ha' : principalOrientation intCutWallspace a b = true := by
          rw [principalOrientation_eq_true_iff]; simp [hgt]
        rw [← h', ha'] at hb; cases hb
      · omega
  have hV_inf : Infinite V :=
    Infinite.of_injective (fun n : ℤ ↦ (⟨principalOrientation intCutWallspace n, hmem n⟩ : V))
      fun a b hab ↦ hpinj (congrArg Subtype.val hab)
  have hloc : IsLocallyFiniteCubeSet V := ⟨fun {σ} hσ ↦ by
    obtain ⟨n, rfl⟩ := hchar σ hσ
    refine (Set.finite_Icc (n - 1) n).subset fun i hi ↦ ?_
    obtain ⟨m, hm⟩ := hchar _ hi
    have hdiff := congrArg
      (fun τ ↦ (diffSet (principalOrientation intCutWallspace n) τ).ncard) hm
    rw [diffSet_flipCoord_self, Set.ncard_singleton,
      ncard_diffSet_principalOrientation isReducedBipartitionWallspace_intCutWallspace,
      wallSeparationCount_intCutWallspace] at hdiff
    have hmn : m = n + 1 ∨ m = n - 1 := by omega
    rcases hmn with rfl | rfl
    · have : i = n := by
        by_contra hne; have h1 := congrFun hm i; simp only [flipCoord_self] at h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hn1 : principalOrientation intCutWallspace n i = true := by
            rw [principalOrientation_eq_true_iff]; simp [hlt]
          have hm1 : principalOrientation intCutWallspace (n + 1) i = true := by
            rw [principalOrientation_eq_true_iff]; simp; omega
          simp_all
        · have hn1 : principalOrientation intCutWallspace n i = false := by
            rw [principalOrientation_eq_false_iff]; simp; omega
          have hm1 : principalOrientation intCutWallspace (n + 1) i = false := by
            rw [principalOrientation_eq_false_iff]; simp; omega
          simp_all
      subst this; exact ⟨by omega, le_rfl⟩
    · have : i = n - 1 := by
        by_contra hne; have h1 := congrFun hm i; simp only [flipCoord_self] at h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hn1 : principalOrientation intCutWallspace n i = true := by
            rw [principalOrientation_eq_true_iff]; simp; omega
          have hm1 : principalOrientation intCutWallspace (n - 1) i = true := by
            rw [principalOrientation_eq_true_iff]; simp; omega
          simp_all
        · have hn1 : principalOrientation intCutWallspace n i = false := by
            rw [principalOrientation_eq_false_iff]; simp; omega
          have hm1 : principalOrientation intCutWallspace (n - 1) i = false := by
            rw [principalOrientation_eq_false_iff]; simp; omega
          simp_all
      subst this; exact ⟨le_rfl, by omega⟩⟩
  let act : MulAction (Multiplicative ℤ) V :=
    @sageevCubeMulAction (Multiplicative ℤ) ℤ ℤ _ multiplicativeIntTransAction
      (@wallIndexMulAction (Multiplicative ℤ) ℤ _ multiplicativeIntTransAction)
      intCutWallspace isReducedBipartitionWallspace_intCutWallspace
      isEquivariantWallspaceAction_multiplicative_int_intCutWallspace 0
  refine ⟨Multiplicative ℤ, inferInstance, inferInstance, ℤ, V, hV_inf,
    isMedianCubeSet_intCutWallspace_sageevCubeSet, hloc, act,
    TauCeti.isWordHyperbolicGroup_multiplicative_int, ⟨_, hmem 0⟩,
    @ncard_diffSet_sageevCubeMulAction (Multiplicative ℤ) ℤ ℤ _ multiplicativeIntTransAction
      (@wallIndexMulAction (Multiplicative ℤ) ℤ _ multiplicativeIntTransAction)
      intCutWallspace isReducedBipartitionWallspace_intCutWallspace
      isEquivariantWallspaceAction_multiplicative_int_intCutWallspace 0,
    fun v ↦ ?_, ⟨{⟨principalOrientation intCutWallspace 0, hmem 0⟩}, Set.finite_singleton _,
      fun v ↦ ?_⟩, PaperLib.Group.isVirtuallySpecial_multiplicative_int⟩
  · obtain ⟨n, hn⟩ := hchar v.1 v.2
    refine (Set.finite_singleton (1 : Multiplicative ℤ)).subset fun g hg ↦ ?_
    have heq : (act.toSMul.smul g v).1 =
        principalOrientation intCutWallspace (Multiplicative.toAdd g + n) := by
      have hact := @sageevOrientSMul_principalOrientation (Multiplicative ℤ) ℤ ℤ _
        multiplicativeIntTransAction
        (@wallIndexMulAction (Multiplicative ℤ) ℤ _ multiplicativeIntTransAction)
        intCutWallspace isReducedBipartitionWallspace_intCutWallspace
        isEquivariantWallspaceAction_multiplicative_int_intCutWallspace g n
      change @sageevOrientSMul (Multiplicative ℤ) ℤ _
        (@wallIndexMulAction (Multiplicative ℤ) ℤ _ multiplicativeIntTransAction) g v.1 = _
      rw [hn, hact]; rfl
    have hg' := congrArg Subtype.val hg; rw [heq, hn] at hg'
    exact Multiplicative.toAdd.injective (by have := hpinj hg'; simp only [toAdd_one]; omega)
  · obtain ⟨n, hn⟩ := hchar v.1 v.2
    refine ⟨Multiplicative.ofAdd (-n), Set.mem_singleton_iff.mpr (Subtype.ext ?_)⟩
    change @sageevOrientSMul (Multiplicative ℤ) ℤ _
      (@wallIndexMulAction (Multiplicative ℤ) ℤ _ multiplicativeIntTransAction)
      (Multiplicative.ofAdd (-n)) v.1 = principalOrientation intCutWallspace 0
    have hact := @sageevOrientSMul_principalOrientation (Multiplicative ℤ) ℤ ℤ _
      multiplicativeIntTransAction
      (@wallIndexMulAction (Multiplicative ℤ) ℤ _ multiplicativeIntTransAction)
      intCutWallspace isReducedBipartitionWallspace_intCutWallspace
      isEquivariantWallspaceAction_multiplicative_int_intCutWallspace
      (Multiplicative.ofAdd (-n)) n
    rw [hn, hact]; congr 1; change -n + n = 0; omega

end PaperLib.CubicalComplex
