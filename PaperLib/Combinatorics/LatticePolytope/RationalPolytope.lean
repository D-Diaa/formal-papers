module

public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Algebra.GCDMonoid.Finset
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Rational Polytopes, Denominators, and Rational Cone Intersections

This module develops the convex-geometric and arithmetic theory of rational polytopes
$P = \mathrm{conv}(\mathrm{ratCast}(S)) \subseteq \mathbb{R}^\iota$ and rational polyhedral cones
$\sigma = \mathrm{cone}(\mathrm{ratCast}(S)) \subseteq \mathbb{R}^\iota$: extreme-point
characterizations of rational and integer polytopes, the positive integer denominator
$\mathrm{den}(P)$ clearing fractional vertex coordinates to an integer lattice polytope, and
constructive closure under rational affine halfspaces and rational pointed cones via Minkowski–Weyl
duality over $\mathbb{Q}$.

## Main declarations

- `LatticePolytope.ratCast`, `LatticePolytope.rationalPolytope`,
  `LatticePolytope.IsRationalPolytope`: coordinatewise inclusion $\mathbb{Q}^\iota \hookrightarrow
  \mathbb{R}^\iota$, rational polytopes, closure under faces, rational dilations, rational
  translations, and vertex characterizations `LatticePolytope.isRationalPolytope_iff_extremePoints`
  and `LatticePolytope.exists_latticePolytope_iff_extremePoints`.
- `LatticePolytope.polytopeDenominator`: positive integer denominator of $P \subseteq
  \mathbb{R}^\iota$ (`[Fintype ι]`), with
  `LatticePolytope.polytopeDenominator_eq_lcm_extremePoints`,
  `LatticePolytope.polytopeDenominator_dvd_iff`,
  `LatticePolytope.polytopeDenominator_latticePolytope`, and
  `LatticePolytope.exists_latticePolytope_polytopeDenominator_smul`.
- `LatticePolytope.IsRationalCone`: rational pointed cones, rational halfspace cut
  `LatticePolytope.IsRationalPolytope.inter_rationalHalfspace`, rational Minkowski–Weyl equivalence
  `LatticePolytope.isRationalCone_iff_exists_rationalHalfspaces`, cone intersection
  `LatticePolytope.IsRationalPolytope.inter_isRationalCone`, `LatticePolytope.IsRationalCone.inf`,
  and `LatticePolytope.IsRationalCone.of_isFaceOf`.
- `LatticePolytope.halfUnitIntervalPolytope`: $[0, 1/2] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$ with
  denominator $2$, witnessing strictness of rational over integer polytopes.
-/

public section

open scoped Pointwise

namespace LatticePolytope

/-! ### Rational coordinate embedding and rational polytopes -/

section RationalPolytopeBasic

/-- Canonical coordinatewise inclusion of rational vectors $\mathbb{Q}^\iota$ into
$\mathbb{R}^\iota$. -/
def ratCast {ι : Type*} (q : ι → ℚ) : ι → ℝ := fun i ↦ (q i : ℝ)

/-- Definitional unfolding of `LatticePolytope.ratCast`. -/
theorem ratCast_def {ι : Type*} (q : ι → ℚ) : ratCast q = fun i ↦ (q i : ℝ) := by rfl

/-- Coordinate evaluation of `LatticePolytope.ratCast`. -/
@[simp, grind =] theorem ratCast_apply {ι : Type*} (q : ι → ℚ) (i : ι) :
    ratCast q i = (q i : ℝ) := by rfl

/-- The coordinatewise inclusion `LatticePolytope.ratCast` is injective. -/
theorem ratCast_injective {ι : Type*} : Function.Injective (ratCast (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ Rat.cast_injective (congrFun h i)

/-- `LatticePolytope.ratCast` maps zero to zero. -/
@[simp] theorem ratCast_zero {ι : Type*} : ratCast (0 : ι → ℚ) = 0 := by funext i; simp [ratCast]

/-- `LatticePolytope.ratCast` preserves vector addition. -/
@[simp] theorem ratCast_add {ι : Type*} (p q : ι → ℚ) :
    ratCast (p + q) = ratCast p + ratCast q := by funext i; simp [ratCast]

/-- `LatticePolytope.ratCast` preserves vector subtraction. -/
@[simp] theorem ratCast_sub {ι : Type*} (p q : ι → ℚ) :
    ratCast (p - q) = ratCast p - ratCast q := by funext i; simp [ratCast]

/-- `LatticePolytope.ratCast` preserves vector negation. -/
@[simp] theorem ratCast_neg {ι : Type*} (q : ι → ℚ) : ratCast (-q) = -ratCast q := by
  funext i; simp [ratCast]

/-- `LatticePolytope.ratCast` intertwines rational and real scalar multiplication. -/
theorem ratCast_smul_rat {ι : Type*} (r : ℚ) (q : ι → ℚ) :
    ratCast (r • q) = (r : ℝ) • ratCast q := by funext i; simp [ratCast]

/-- Composing `LatticePolytope.ratCast` with coordinatewise `ℤ → ℚ` recovers `intCast`. -/
@[simp] theorem ratCast_intCast {ι : Type*} (z : ι → ℤ) :
    ratCast (fun i ↦ (z i : ℚ)) = intCast z := by funext i; simp [ratCast]

/-- The rational polytope $\mathrm{conv}(\mathrm{ratCast}(S)) \subseteq \mathbb{R}^\iota$ generated
by a finite set $S$ of rational vectors. -/
def rationalPolytope {ι : Type*} (S : Finset (ι → ℚ)) : Set (ι → ℝ) :=
  convexHull ℝ (ratCast '' (S : Set (ι → ℚ)))

/-- Definitional unfolding of `LatticePolytope.rationalPolytope`. -/
theorem rationalPolytope_def {ι : Type*} (S : Finset (ι → ℚ)) :
    rationalPolytope S = convexHull ℝ (ratCast '' (S : Set (ι → ℚ))) := by rfl

/-- Membership characterization for `LatticePolytope.rationalPolytope`. -/
@[simp, grind =] theorem mem_rationalPolytope {ι : Type*} {S : Finset (ι → ℚ)} {x : ι → ℝ} :
    x ∈ rationalPolytope S ↔ x ∈ convexHull ℝ (ratCast '' (S : Set (ι → ℚ))) := by rfl

/-- Every rational generator $q \in S$ embeds into `rationalPolytope S`. -/
theorem ratCast_mem_rationalPolytope {ι : Type*} {S : Finset (ι → ℚ)} {q : ι → ℚ} (hq : q ∈ S) :
    ratCast q ∈ rationalPolytope S := subset_convexHull ℝ _ ⟨q, hq, rfl⟩

/-- Every rational polytope is convex over $\mathbb{R}$. -/
theorem convex_rationalPolytope {ι : Type*} (S : Finset (ι → ℚ)) :
    Convex ℝ (rationalPolytope S) := convex_convexHull ℝ _

/-- Every `rationalPolytope S` satisfies `Convex.IsPolytope`. -/
theorem isPolytope_rationalPolytope {ι : Type*} (S : Finset (ι → ℚ)) :
    Convex.IsPolytope (rationalPolytope S) := by
  classical
  exact Convex.isPolytope_iff.mpr ⟨S.image ratCast, by rw [Finset.coe_image, rationalPolytope_def]⟩

/-- Every `rationalPolytope S` is compact in the product topology on $\mathbb{R}^\iota$. -/
theorem isCompact_rationalPolytope {ι : Type*} (S : Finset (ι → ℚ)) :
    IsCompact (rationalPolytope S) := (isPolytope_rationalPolytope S).isCompact

/-- When $\iota$ is finite, every `rationalPolytope S` is metrically bounded. -/
theorem isBounded_rationalPolytope {ι : Type*} [Finite ι] (S : Finset (ι → ℚ)) :
    Bornology.IsBounded (rationalPolytope S) := by
  cases nonempty_fintype ι; exact (isCompact_rationalPolytope S).isBounded

/-- The rational polytope generated by the empty set is empty. -/
@[simp] theorem rationalPolytope_empty {ι : Type*} :
    rationalPolytope (∅ : Finset (ι → ℚ)) = ∅ := by simp [rationalPolytope_def]

/-- `rationalPolytope S` is nonempty if and only if $S$ is nonempty. -/
@[simp] theorem rationalPolytope_nonempty_iff {ι : Type*} {S : Finset (ι → ℚ)} :
    (rationalPolytope S).Nonempty ↔ S.Nonempty := by
  rw [rationalPolytope_def, convexHull_nonempty_iff, Set.image_nonempty, Finset.coe_nonempty]

/-- A subset $P \subseteq \mathbb{R}^\iota$ is a rational polytope if it equals `rationalPolytope S`
for some finite set $S \subseteq \mathbb{Q}^\iota$. -/
def IsRationalPolytope {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∃ S : Finset (ι → ℚ), P = rationalPolytope S

/-- Definitional unfolding of `LatticePolytope.IsRationalPolytope`. -/
theorem isRationalPolytope_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsRationalPolytope P = ∃ S : Finset (ι → ℚ), P = rationalPolytope S := by rfl

/-- Characterization of `LatticePolytope.IsRationalPolytope`. -/
@[simp, grind =] theorem isRationalPolytope_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsRationalPolytope P ↔ ∃ S : Finset (ι → ℚ), P = rationalPolytope S := by rfl

/-- `rationalPolytope S` satisfies `IsRationalPolytope`. -/
theorem isRationalPolytope_rationalPolytope {ι : Type*} (S : Finset (ι → ℚ)) :
    IsRationalPolytope (rationalPolytope S) := ⟨S, rfl⟩

/-- Every rational polytope is convex over $\mathbb{R}$. -/
theorem IsRationalPolytope.convex {ι : Type*} {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) :
    Convex ℝ P := by rcases hP with ⟨S, rfl⟩; exact convex_rationalPolytope S

/-- Every rational polytope satisfies `Convex.IsPolytope`. -/
theorem IsRationalPolytope.isPolytope {ι : Type*} {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) :
    Convex.IsPolytope P := by rcases hP with ⟨S, rfl⟩; exact isPolytope_rationalPolytope S

/-- Every rational polytope is compact. -/
theorem IsRationalPolytope.isCompact {ι : Type*} {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) :
    IsCompact P := by rcases hP with ⟨S, rfl⟩; exact isCompact_rationalPolytope S

/-- When $\iota$ is finite, every rational polytope is metrically bounded. -/
theorem IsRationalPolytope.isBounded {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) : Bornology.IsBounded P := by
  rcases hP with ⟨S, rfl⟩; exact isBounded_rationalPolytope S

/-- The empty set is a rational polytope. -/
theorem isRationalPolytope_empty {ι : Type*} : IsRationalPolytope (∅ : Set (ι → ℝ)) :=
  ⟨∅, rationalPolytope_empty.symm⟩

/-- Every integer lattice polytope `latticePolytope S` is a rational polytope. -/
theorem isRationalPolytope_latticePolytope {ι : Type*} (S : Finset (ι → ℤ)) :
    IsRationalPolytope (latticePolytope S) := by
  classical
  exact ⟨S.image (fun z i ↦ (z i : ℚ)), by
    simp [latticePolytope_def, rationalPolytope_def, Set.image_image]⟩

/-- Scaling a rational polytope by $r \in \mathbb{Q}$ yields a rational polytope. -/
theorem IsRationalPolytope.smul_rat {ι : Type*} {P : Set (ι → ℝ)} (hP : IsRationalPolytope P)
    (r : ℚ) : IsRationalPolytope ((r : ℝ) • P) := by
  classical
  rcases hP with ⟨S, rfl⟩; refine ⟨S.image (fun q ↦ r • q), ?_⟩
  rw [rationalPolytope_def, rationalPolytope_def, ← convexHull_smul]; congr 1; ext x
  simp only [Set.mem_smul_set, Set.mem_image, Finset.mem_coe, Finset.mem_image]
  exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨r • q, ⟨q, hq, rfl⟩, ratCast_smul_rat r q⟩,
    by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨ratCast q, ⟨q, hq, rfl⟩, (ratCast_smul_rat r q).symm⟩⟩

private lemma vadd_convexHull_eq {ι : Type*} (c : ι → ℝ) (A : Set (ι → ℝ)) :
    c +ᵥ convexHull ℝ A = convexHull ℝ (c +ᵥ A) := by
  refine Set.Subset.antisymm (fun _ ⟨y, hy, hcy⟩ ↦ ?_)
    (convexHull_min (Set.vadd_set_mono (subset_convexHull ℝ A)) ?_)
  · subst hcy
    have hsub : A ⊆ (-c) +ᵥ convexHull ℝ (c +ᵥ A) := fun a ha ↦
      ⟨c + a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩, by simp⟩
    have hconv : Convex ℝ ((-c) +ᵥ convexHull ℝ (c +ᵥ A)) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
      refine ⟨a • u + b • v, (convex_convexHull ℝ _) hu hv ha hb hab, funext fun i ↦ ?_⟩
      have hc1 : (a + b) * c i = c i := by rw [hab, one_mul]
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; linarith
    rcases convexHull_min hsub hconv hy with ⟨z, hz, rfl⟩; simpa [vadd_eq_add] using hz
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, (convex_convexHull ℝ A) hu hv ha hb hab, funext fun i ↦ ?_⟩
    have hc1 : (a + b) * c i = c i := by rw [hab, one_mul]
    simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Translating a rational polytope by `ratCast q₀` yields a rational polytope. -/
theorem IsRationalPolytope.vadd_ratCast {ι : Type*} {P : Set (ι → ℝ)} (hP : IsRationalPolytope P)
    (q₀ : ι → ℚ) : IsRationalPolytope (ratCast q₀ +ᵥ P) := by
  classical
  rcases hP with ⟨S, rfl⟩; refine ⟨S.image (fun q ↦ q₀ + q), ?_⟩
  rw [rationalPolytope_def, rationalPolytope_def, vadd_convexHull_eq]; congr 1; ext x
  simp only [Set.mem_vadd_set, Set.mem_image, Finset.mem_coe, Finset.mem_image, vadd_eq_add]
  exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q₀ + q, ⟨q, hq, rfl⟩, ratCast_add q₀ q⟩,
    by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨ratCast q, ⟨q, hq, rfl⟩, (ratCast_add q₀ q).symm⟩⟩

/-- When $\iota$ is finite, every exposed face of a rational polytope is a rational polytope. -/
theorem IsRationalPolytope.of_isFace {ι : Type*} [Finite ι] {P F : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hF : Convex.IsFace P F) : IsRationalPolytope F := by
  classical
  cases nonempty_fintype ι; rcases hP with ⟨S, hPS⟩
  have hPoly : Convex.IsPolytope P := hPS ▸ isPolytope_rationalPolytope S
  have hext : P.extremePoints ℝ ⊆ ratCast '' (S : Set (ι → ℚ)) := by
    rw [hPS, rationalPolytope_def]; exact extremePoints_convexHull_subset
  refine ⟨S.filter (fun q ↦ ratCast q ∈ P.extremePoints ℝ ∩ F), ?_⟩
  conv_lhs => rw [hF.eq_convexHull_extremePoints hPoly]
  rw [rationalPolytope_def]; congr 1; ext x
  simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun ⟨hxP, hxF⟩ ↦ by rcases hext hxP with ⟨q, hqS, rfl⟩; exact ⟨q, ⟨hqS, hxP, hxF⟩, rfl⟩,
    by rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact hq⟩

/-- Every rational polytope has a finite set of rational preimages mapping onto its extreme
points. -/
theorem IsRationalPolytope.exists_finset_ratCast_eq_extremePoints {ι : Type*}
    {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) :
    ∃ V : Finset (ι → ℚ), ratCast '' (V : Set (ι → ℚ)) = P.extremePoints ℝ := by
  classical
  rcases hP with ⟨S, rfl⟩
  have hext : (rationalPolytope S).extremePoints ℝ ⊆ ratCast '' (S : Set (ι → ℚ)) :=
    extremePoints_convexHull_subset
  refine ⟨S.filter (fun q ↦ ratCast q ∈ (rationalPolytope S).extremePoints ℝ), ?_⟩
  ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  exact ⟨by rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact hq,
    fun hx ↦ by rcases hext hx with ⟨q, hqS, rfl⟩; exact ⟨q, ⟨hqS, hx⟩, rfl⟩⟩

/-- Vertex characterization of rational polytopes: in finite dimension, $P \subseteq
\mathbb{R}^\iota$ is a rational polytope if and only if $P$ is a convex polytope and every extreme
point of $P$ has rational coordinates. -/
theorem isRationalPolytope_iff_extremePoints {ι : Type*} [Finite ι] {P : Set (ι → ℝ)} :
    IsRationalPolytope P ↔
      Convex.IsPolytope P ∧ ∀ v ∈ P.extremePoints ℝ, ∃ q : ι → ℚ, ratCast q = v := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hP ↦ ⟨hP.isPolytope, ?_⟩, fun ⟨hPoly, hrat⟩ ↦ ?_⟩
  · rcases hP with ⟨S, rfl⟩; intro v hv
    rcases extremePoints_convexHull_subset hv with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
  · let V := hPoly.extremePoints_finite.toFinset
    refine ⟨V.attach.image
      (fun v ↦ Classical.choose (hrat v.1 (hPoly.extremePoints_finite.mem_toFinset.mp v.2))), ?_⟩
    conv_lhs => rw [hPoly.convexHull_extremePoints]
    rw [rationalPolytope_def]; congr 1; ext x
    simp only [V, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Set.Finite.mem_toFinset]
    exact ⟨fun hx ↦ ⟨Classical.choose (hrat x hx), ⟨x, hx, rfl⟩, Classical.choose_spec (hrat x hx)⟩,
      by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [Classical.choose_spec (hrat v hv)]⟩

/-- Vertex characterization of integer lattice polytopes: in finite dimension, $P \subseteq
\mathbb{R}^\iota$ equals `latticePolytope S` for some $S : \mathrm{Finset}(\iota \to \mathbb{Z})$
if and only if $P$ is a convex polytope and every extreme point of $P$ has integer coordinates. -/
theorem exists_latticePolytope_iff_extremePoints {ι : Type*} [Finite ι] {P : Set (ι → ℝ)} :
    (∃ S : Finset (ι → ℤ), P = latticePolytope S) ↔
      Convex.IsPolytope P ∧ ∀ v ∈ P.extremePoints ℝ, ∃ z : ι → ℤ, intCast z = v := by
  classical
  cases nonempty_fintype ι
  refine ⟨?_, fun ⟨hPoly, hint⟩ ↦ ?_⟩
  · rintro ⟨S, rfl⟩; refine ⟨isPolytope_latticePolytope S, fun v hv ↦ ?_⟩
    rcases extremePoints_convexHull_subset hv with ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  · let V := hPoly.extremePoints_finite.toFinset
    refine ⟨V.attach.image
      (fun v ↦ Classical.choose (hint v.1 (hPoly.extremePoints_finite.mem_toFinset.mp v.2))), ?_⟩
    conv_lhs => rw [hPoly.convexHull_extremePoints]
    rw [latticePolytope_def]; congr 1; ext x
    simp only [V, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Set.Finite.mem_toFinset]
    exact ⟨fun hx ↦ ⟨Classical.choose (hint x hx), ⟨x, hx, rfl⟩, Classical.choose_spec (hint x hx)⟩,
      by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [Classical.choose_spec (hint v hv)]⟩

end RationalPolytopeBasic

/-! ### Denominator of a rational polytope -/

section PolytopeDenominator

private noncomputable def realRatDen (x : ℝ) : ℕ := by
  classical exact if h : ∃ q : ℚ, (q : ℝ) = x then (Classical.choose h).den else 1

private lemma realRatDen_ratCast (q : ℚ) : realRatDen (q : ℝ) = q.den := by
  unfold realRatDen; split_ifs with h
  · exact congrArg Rat.den (Rat.cast_injective (Classical.choose_spec h))
  · exact False.elim (h ⟨q, rfl⟩)

private lemma realRatDen_pos (x : ℝ) : 0 < realRatDen x := by
  unfold realRatDen; split_ifs with h
  · exact (Classical.choose h).pos
  · exact Nat.zero_lt_one

/-- The denominator of $P \subseteq \mathbb{R}^\iota$ (`[Fintype ι]`), defined when
$\mathrm{ext}(P)$ is finite as the least common multiple of the reduced rational denominators of
all extreme-point coordinates (taking value $1$ otherwise). -/
noncomputable def polytopeDenominator {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : ℕ := by
  classical
  exact if h : (P.extremePoints ℝ).Finite then
    (h.toFinset ×ˢ Finset.univ).lcm (fun vi ↦ realRatDen (vi.1 vi.2))
  else 1

/-- The denominator `polytopeDenominator P` is strictly positive for every $P \subseteq
\mathbb{R}^\iota$. -/
theorem polytopeDenominator_pos {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    0 < polytopeDenominator P := by
  classical
  unfold polytopeDenominator; split_ifs with h
  · refine Nat.pos_of_ne_zero fun hzero ↦ ?_
    rcases Finset.lcm_eq_zero_iff.mp hzero with ⟨vi, _, hvi⟩
    exact (realRatDen_pos (vi.1 vi.2)).ne' hvi
  · exact Nat.zero_lt_one

/-- For a convex polytope $P \subseteq \mathbb{R}^\iota$, the reduced denominator `q.den` of any
rational coordinate $v_i = q$ of an extreme point $v \in \mathrm{ext}(P)$ divides
`polytopeDenominator P`. -/
theorem dvd_polytopeDenominator_of_mem_extremePoints {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : Convex.IsPolytope P) {v : ι → ℝ} (hv : v ∈ P.extremePoints ℝ)
    (i : ι) {q : ℚ} (hq : (q : ℝ) = v i) :
    q.den ∣ polytopeDenominator P := by
  classical
  unfold polytopeDenominator; split_ifs with hfin
  · have hmem : (v, i) ∈ hfin.toFinset ×ˢ (Finset.univ : Finset ι) :=
      Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hv, Finset.mem_univ i⟩
    simpa only [← hq, realRatDen_ratCast] using
      Finset.dvd_lcm (f := fun vi : (ι → ℝ) × ι ↦ realRatDen (vi.1 vi.2)) hmem
  · exact False.elim (hfin hP.extremePoints_finite)

/-- Whenever $V \subseteq \mathbb{Q}^\iota$ is a finite set mapping onto $\mathrm{ext}(P)$,
`polytopeDenominator P` equals $\mathrm{lcm}_{(q, i) \in V \times \iota} \mathrm{den}(q_i)$. -/
theorem polytopeDenominator_eq_lcm_extremePoints {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} {V : Finset (ι → ℚ)}
    (hV : ratCast '' (V : Set (ι → ℚ)) = P.extremePoints ℝ) :
    polytopeDenominator P = (V ×ˢ Finset.univ).lcm (fun qi ↦ (qi.1 qi.2).den) := by
  classical
  unfold polytopeDenominator; split_ifs with hfin
  · refine Nat.dvd_antisymm (Finset.lcm_dvd fun vi hvi ↦ ?_) (Finset.lcm_dvd fun qi hqi ↦ ?_)
    · rcases Finset.mem_product.mp hvi with ⟨hv, hi⟩
      have hv' : vi.1 ∈ ratCast '' (V : Set (ι → ℚ)) := hV.symm ▸ hfin.mem_toFinset.mp hv
      rcases hv' with ⟨q, hqV, hqeq⟩
      rw [← congrFun hqeq vi.2, ratCast_apply, realRatDen_ratCast]
      have hmem : (q, vi.2) ∈ V ×ˢ (Finset.univ : Finset ι) :=
        Finset.mem_product.mpr ⟨Finset.mem_coe.mp hqV, hi⟩
      exact Finset.dvd_lcm (f := fun qi : (ι → ℚ) × ι ↦ (qi.1 qi.2).den) hmem
    · rcases Finset.mem_product.mp hqi with ⟨hqV, hi⟩
      have hv : ratCast qi.1 ∈ P.extremePoints ℝ := hV ▸ ⟨qi.1, hqV, rfl⟩
      have hmem : (ratCast qi.1, qi.2) ∈ hfin.toFinset ×ˢ (Finset.univ : Finset ι) :=
        Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hv, hi⟩
      simpa only [ratCast_apply, realRatDen_ratCast] using
        Finset.dvd_lcm (f := fun vi : (ι → ℝ) × ι ↦ realRatDen (vi.1 vi.2)) hmem
  · exact False.elim (hfin (hV ▸ V.finite_toSet.image ratCast))

private lemma den_dvd_of_nat_mul_eq_intCast {r : ℚ} {d : ℕ} {m : ℤ}
    (h : (d : ℚ) * r = (m : ℚ)) : r.den ∣ d := by
  have hmul : ((d : ℤ) * r.num : ℚ) = (m * (r.den : ℤ) : ℚ) := by
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    calc
      ((d : ℤ) * r.num : ℚ) = (d : ℚ) * (r.num / r.den) * r.den := by
        rw [mul_assoc, div_mul_cancel₀ _ hden_ne]; push_cast; rfl
      _ = (m * (r.den : ℤ) : ℚ) := by rw [Rat.num_div_den, h]; push_cast; rfl
  have hint : (d : ℤ) * r.num = m * (r.den : ℤ) := by exact_mod_cast hmul
  have hnat : r.num.natAbs * d = m.natAbs * r.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, mul_comm d] using congrArg Int.natAbs hint
  exact r.reduced.symm.dvd_of_dvd_mul_left ⟨m.natAbs, by linarith⟩

/-- Universal divisibility property of `polytopeDenominator`: for a rational polytope $P$ and any
$d \in \mathbb{N}$, `polytopeDenominator P` divides $d$ if and only if $d \cdot v \in
\mathbb{Z}^\iota$ for every extreme point $v \in \mathrm{ext}(P)$. -/
theorem polytopeDenominator_dvd_iff {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) {d : ℕ} :
    polytopeDenominator P ∣ d ↔
      ∀ v ∈ P.extremePoints ℝ, (d : ℝ) • v ∈ Set.range intCast := by
  obtain ⟨V, hV⟩ := hP.exists_finset_ratCast_eq_extremePoints
  rw [polytopeDenominator_eq_lcm_extremePoints hV]
  refine ⟨fun hd v hv ↦ ?_, fun h ↦ Finset.lcm_dvd fun qi hqi ↦ ?_⟩
  · have hv' : v ∈ ratCast '' (V : Set (ι → ℚ)) := hV.symm ▸ hv
    rcases hv' with ⟨q, hqV, rfl⟩
    refine ⟨fun i ↦ (q i).num * ((d / (q i).den : ℕ) : ℤ), funext fun i ↦ ?_⟩
    have hmem : (q, i) ∈ V ×ˢ (Finset.univ : Finset ι) :=
      Finset.mem_product.mpr ⟨Finset.mem_coe.mp hqV, Finset.mem_univ i⟩
    have hdvd : (q i).den ∣ d :=
      dvd_trans (Finset.dvd_lcm (f := fun qi : (ι → ℚ) × ι ↦ (qi.1 qi.2).den) hmem) hd
    have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
    have hq_eq : ((q i : ℚ) : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := Rat.cast_def (q i)
    have hd_eq : (d : ℝ) = ((q i).den : ℝ) * ((d / (q i).den : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    simp only [intCast_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul, hq_eq, hd_eq,
      Int.cast_mul, Int.cast_natCast]
    field_simp [hden_ne]
  · rcases Finset.mem_product.mp hqi with ⟨hqV, _⟩
    rcases h (ratCast qi.1) (hV ▸ ⟨qi.1, hqV, rfl⟩) with ⟨z, hz⟩
    have hcoord : (d : ℝ) * (qi.1 qi.2 : ℝ) = (z qi.2 : ℝ) := by
      simpa only [intCast_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul] using
        (congrFun hz qi.2).symm
    exact den_dvd_of_nat_mul_eq_intCast (by exact_mod_cast hcoord)

/-- Every integer lattice polytope `latticePolytope S` has denominator $1$. -/
@[simp] theorem polytopeDenominator_latticePolytope {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) :
    polytopeDenominator (latticePolytope S) = 1 := by
  refine Nat.eq_one_of_dvd_one ((polytopeDenominator_dvd_iff
    (isRationalPolytope_latticePolytope S)).mpr fun v hv ↦ ?_)
  rcases extremePoints_convexHull_subset hv with ⟨z, _, rfl⟩; exact ⟨z, by simp⟩

/-- Clearing denominators: scaling any rational polytope $P \subseteq \mathbb{R}^\iota$ by
`polytopeDenominator P` produces an integer lattice polytope `latticePolytope S` with $S$ nonempty
if and only if $P$ is nonempty. -/
theorem exists_latticePolytope_polytopeDenominator_smul {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) :
    ∃ S : Finset (ι → ℤ),
      (polytopeDenominator P : ℝ) • P = latticePolytope S ∧ (S.Nonempty ↔ P.Nonempty) := by
  classical
  let d := polytopeDenominator P
  have hd_int := (polytopeDenominator_dvd_iff hP (d := d)).mp dvd_rfl
  let W := hP.isPolytope.extremePoints_finite.toFinset
  let S : Finset (ι → ℤ) := W.attach.image
    (fun v ↦ Classical.choose (hd_int v.1 (hP.isPolytope.extremePoints_finite.mem_toFinset.mp v.2)))
  have hS : (d : ℝ) • P = latticePolytope S := by
    conv_lhs => rw [hP.isPolytope.convexHull_extremePoints]
    rw [← convexHull_smul, latticePolytope_def]; congr 1; ext x
    simp only [S, W, Set.mem_smul_set, Set.mem_image, Finset.mem_coe, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Set.Finite.mem_toFinset]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨Classical.choose (hd_int v hv), ⟨v, hv, rfl⟩,
        Classical.choose_spec (hd_int v hv)⟩,
      by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, (Classical.choose_spec (hd_int v hv)).symm⟩⟩
  refine ⟨S, hS, ?_⟩; rw [← latticePolytope_nonempty_iff, ← hS]
  exact ⟨fun ⟨_, x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨(d : ℝ) • x, x, hx, rfl⟩⟩

end PolytopeDenominator

/-! ### Rational cones and intersections with rational polytopes -/

section RationalCones

/-- A pointed cone $\sigma \subseteq \mathbb{R}^\iota$ is a rational cone if it is the conic hull
of a finite set of rational vectors. -/
def IsRationalCone {ι : Type*} (σ : PointedCone ℝ (ι → ℝ)) : Prop :=
  ∃ S : Finset (ι → ℚ), σ = PointedCone.hull ℝ (ratCast '' (S : Set (ι → ℚ)))

/-- Definitional unfolding of `LatticePolytope.IsRationalCone`. -/
theorem isRationalCone_def {ι : Type*} (σ : PointedCone ℝ (ι → ℝ)) :
    IsRationalCone σ =
      ∃ S : Finset (ι → ℚ), σ = PointedCone.hull ℝ (ratCast '' (S : Set (ι → ℚ))) := by rfl

/-- Characterization of `LatticePolytope.IsRationalCone`. -/
@[simp, grind =] theorem isRationalCone_iff {ι : Type*} {σ : PointedCone ℝ (ι → ℝ)} :
    IsRationalCone σ ↔
      ∃ S : Finset (ι → ℚ), σ = PointedCone.hull ℝ (ratCast '' (S : Set (ι → ℚ))) := by rfl

/-- Every rational cone is finitely generated over $\mathbb{R}_{\ge 0}$. -/
theorem IsRationalCone.fg {ι : Type*} {σ : PointedCone ℝ (ι → ℝ)} (hσ : IsRationalCone σ) :
    σ.FG := by
  classical
  rcases hσ with ⟨S, rfl⟩; exact ⟨S.image ratCast, by rw [Finset.coe_image, PointedCone.hull]⟩

/-- Every face of a rational pointed cone is a rational pointed cone. -/
theorem IsRationalCone.of_isFaceOf {ι : Type*} {σ τ : PointedCone ℝ (ι → ℝ)}
    (hσ : IsRationalCone σ) (hτ : τ.IsFaceOf σ) : IsRationalCone τ := by
  classical
  rcases hσ with ⟨S, hS⟩; refine ⟨S.filter (fun q ↦ ratCast q ∈ τ), ?_⟩
  conv_lhs => rw [hτ.eq_hull_inter_of_eq_hull hS]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  exact ⟨by rintro ⟨⟨q, hqS, rfl⟩, hxτ⟩; exact ⟨q, ⟨hqS, hxτ⟩, rfl⟩,
    by rintro ⟨q, ⟨hqS, hqτ⟩, rfl⟩; exact ⟨⟨q, hqS, rfl⟩, hqτ⟩⟩

private def ratDual {κ : Type*} [Fintype κ] (a : κ → ℚ) : (κ → ℚ) →ₗ[ℚ] ℚ where
  toFun w := ∑ k, a k * w k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

private def ratDualToReal {κ : Type*} [Fintype κ] (a : κ → ℚ) : (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, (a k : ℝ) * x k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

private lemma ratDualToReal_ratCast {κ : Type*} [Fintype κ] (a w : κ → ℚ) :
    ratDualToReal a (ratCast w) = (ratDual a w : ℝ) := by simp [ratDualToReal, ratDual]

private lemma boundaryCombination_ratCast {κ : Type*} [Fintype κ] (a u v : κ → ℚ) :
    (ratDualToReal a).boundaryCombination (ratCast u) (ratCast v) =
      ratCast ((ratDual a).boundaryCombination u v) := by
  funext k; simp [LinearMap.boundaryCombination_def, ratDualToReal_ratCast]

private lemma halfspaceGenerators_image_ratCast {κ : Type*} [Fintype κ]
    [DecidableEq (κ → ℝ)] (T : Finset (κ → ℚ)) (a : κ → ℚ) :
    (T.image ratCast).halfspaceGenerators (ratDualToReal a) =
      (T.halfspaceGenerators (ratDual a)).image ratCast := by
  ext x; simp only [Finset.mem_halfspaceGenerators_iff, Finset.mem_image]
  constructor
  · rintro (⟨⟨w, hwT, rfl⟩, hfw⟩ | ⟨u', ⟨u, huT, rfl⟩, v', ⟨v, hvT, rfl⟩, hfu, hfv, rfl⟩)
    · rw [ratDualToReal_ratCast, Rat.cast_nonneg] at hfw; exact ⟨w, Or.inl ⟨hwT, hfw⟩, rfl⟩
    · rw [ratDualToReal_ratCast, Rat.cast_pos] at hfu
      rw [ratDualToReal_ratCast, Rat.cast_lt_zero] at hfv
      exact ⟨(ratDual a).boundaryCombination u v,
        Or.inr ⟨u, huT, v, hvT, hfu, hfv, rfl⟩, (boundaryCombination_ratCast a u v).symm⟩
  · rintro ⟨g, ⟨hgT, hfg⟩ | ⟨u, huT, v, hvT, hfu, hfv, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨g, hgT, rfl⟩, by rw [ratDualToReal_ratCast]; exact_mod_cast hfg⟩
    · refine Or.inr ⟨ratCast u, ⟨u, huT, rfl⟩, ratCast v, ⟨v, hvT, rfl⟩, ?_, ?_,
        boundaryCombination_ratCast a u v⟩
      · rw [ratDualToReal_ratCast]; exact_mod_cast hfu
      · rw [ratDualToReal_ratCast]; exact_mod_cast hfv

private lemma mem_hull_option_iff_mem_rationalPolytope {ι : Type*}
    [DecidableEq (ι → ℚ)] {T : Finset (Option ι → ℚ)} (hT : ∀ t ∈ T, 0 < t none) (x : ι → ℝ) :
    Option.elim' 1 x ∈ PointedCone.hull ℝ (ratCast '' (T : Set (Option ι → ℚ))) ↔
      x ∈ rationalPolytope (T.image (fun t i ↦ t (some i) / t none)) := by
  classical
  let norm : (Option ι → ℚ) → (ι → ℚ) := fun t i ↦ t (some i) / t none
  let C : PointedCone ℝ (Option ι → ℝ) := PointedCone.hull ℝ (ratCast '' (T : Set _))
  have hslice_conv : Convex ℝ {y : ι → ℝ | Option.elim' 1 y ∈ C} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hcomb : Option.elim' 1 (a • y₁ + b • y₂) =
        a • Option.elim' 1 y₁ + b • Option.elim' 1 y₂ := by funext o; cases o <;> simp [hab]
    change Option.elim' 1 (a • y₁ + b • y₂) ∈ C; rw [hcomb]
    exact C.convex hy₁ hy₂ ha hb hab
  refine ⟨fun hx ↦ ?_, fun hx ↦ convexHull_min (fun y hy ↦ ?_) hslice_conv hx⟩
  · have hcoe : ratCast '' (T : Set (Option ι → ℚ)) = ((T.image ratCast : Finset _) : Set _) := by
      rw [Finset.coe_image]
    rw [hcoe, PointedCone.hull, Submodule.mem_span_finset] at hx; rcases hx with ⟨c, -, hsum⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ ratCast_injective h)] at hsum
    change ∑ t ∈ T, (c (ratCast t) : ℝ) • ratCast t = Option.elim' 1 x at hsum
    let α : (Option ι → ℚ) → ℝ := fun t ↦ (c (ratCast t) : ℝ) * (t none : ℝ)
    have hα_nonneg : ∀ t ∈ T, 0 ≤ α t := fun t ht ↦
      mul_nonneg (c (ratCast t)).2 (Rat.cast_nonneg.mpr (hT t ht).le)
    have hα_sum : ∑ t ∈ T, α t = 1 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul, Option.elim'_none]
        using congrFun hsum none
    have hx_eq : x = ∑ t ∈ T, α t • ratCast (norm t) := funext fun i ↦ by
      have hsome := (congrFun hsum (some i)).symm
      simp only [Finset.sum_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul,
        Option.elim'_some] at hsome
      rw [hsome, Finset.sum_apply]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_ne : (t none : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hT t ht).ne'
      simp only [α, norm, Pi.smul_apply, ratCast_apply, smul_eq_mul, Rat.cast_div]
      field_simp [ht_ne]
    rw [hx_eq]
    exact (convex_rationalPolytope (T.image norm)).sum_mem hα_nonneg hα_sum fun t ht ↦
      ratCast_mem_rationalPolytope (Finset.mem_image_of_mem norm ht)
  · rcases hy with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨t, htT, rfl⟩
    have ht_pos : 0 < (t none : ℝ) := Rat.cast_pos.mpr (hT t htT)
    have hmem : (t none : ℝ)⁻¹ • ratCast t ∈ C :=
      PointedCone.smul_mem C (inv_nonneg.mpr ht_pos.le) (PointedCone.subset_hull ⟨t, htT, rfl⟩)
    change Option.elim' 1 (ratCast (norm t)) ∈ C
    convert hmem using 1; funext o; cases o with
    | none => simp [ht_pos.ne']
    | some i => simp [norm, div_eq_inv_mul]

/-- Intersecting a rational polytope $P \subseteq \mathbb{R}^\iota$ (`[Fintype ι]`) with a closed
rational halfspace $\{x \mid \sum_i a_i x_i \le b\}$ produces a rational polytope. -/
theorem IsRationalPolytope.inter_rationalHalfspace {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsRationalPolytope P) (a : ι → ℚ) (b : ℚ) :
    IsRationalPolytope (P ∩ {x : ι → ℝ | ∑ i, (a i : ℝ) * x i ≤ (b : ℝ)}) := by
  classical
  rcases hP with ⟨S, rfl⟩
  let c : Option ι → ℚ := Option.elim' b (-a)
  let S_lift : Finset (Option ι → ℚ) := S.image (Option.elim' 1)
  let G : Finset (Option ι → ℚ) := S_lift.halfspaceGenerators (ratDual c)
  let norm : (Option ι → ℚ) → (ι → ℚ) := fun g i ↦ g (some i) / g none
  have hS_pos : ∀ t ∈ S_lift, 0 < t none := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨_, _, rfl⟩; exact zero_lt_one
  have hG_pos : ∀ g ∈ G, 0 < g none := fun g hg ↦ by
    rcases Finset.mem_halfspaceGenerators_iff.mp hg with ⟨hgS, _⟩ | ⟨u, huS, v, hvS, hfu, hfv, rfl⟩
    · exact hS_pos g hgS
    · rcases Finset.mem_image.mp huS with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hvS with ⟨_, _, rfl⟩
      simp only [LinearMap.boundaryCombination_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Option.elim'_none, mul_one]; linarith
  have hS_norm : S_lift.image norm = S := by
    ext q; simp only [S_lift, norm, Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩; simpa using hq',
      fun hq ↦ ⟨Option.elim' 1 q, ⟨q, hq, rfl⟩, by funext i; simp⟩⟩
  refine ⟨G.image norm, ?_⟩; ext x
  have hcut : 0 ≤ ratDualToReal c (Option.elim' 1 x) ↔ ∑ i, (a i : ℝ) * x i ≤ (b : ℝ) := by
    simp only [ratDualToReal, c, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_option,
      Option.elim'_none, mul_one, Option.elim'_some, Pi.neg_apply, Rat.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rw [← mem_hull_option_iff_mem_rationalPolytope hG_pos x]
  have hG_img : ratCast '' (G : Set (Option ι → ℚ)) =
      (((S_lift.image ratCast).halfspaceGenerators (ratDualToReal c) : Finset _) : Set _) := by
    rw [← Finset.coe_image, ← halfspaceGenerators_image_ratCast]
  rw [hG_img, Finset.hull_halfspaceGenerators]
  simp only [Submodule.mem_inf, PointedCone.mem_dual, Set.mem_singleton_iff, LinearMap.id_apply,
    forall_eq, Finset.coe_image, Set.mem_inter_iff, Set.mem_ofPred_eq, ← hcut]
  rw [mem_hull_option_iff_mem_rationalPolytope hS_pos x, hS_norm]

private lemma mem_hull_pm_single {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite ι] [DecidableEq ι] (v : ι → K) :
    v ∈ PointedCone.hull K ((Set.range fun i : ι ↦ Pi.single i (1 : K)) ∪
      Set.range fun i : ι ↦ Pi.single i (-1 : K)) := by
  cases nonempty_fintype ι
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : K) := by funext j; simp [Pi.single_apply]
  rw [hv]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hvi : 0 ≤ v i
  · exact PointedCone.smul_mem _ hvi (PointedCone.subset_hull (Or.inl ⟨i, rfl⟩))
  · have heq : v i • Pi.single i (1 : K) = (-v i) • Pi.single i (-1 : K) :=
      funext fun j ↦ by by_cases hij : j = i <;> simp [hij]
    rw [heq]
    exact PointedCone.smul_mem _ (by linarith) (PointedCone.subset_hull (Or.inr ⟨i, rfl⟩))

private lemma exists_finset_hull_eq_halfspaces {ι : Type*} [Fintype ι] (B : Finset (ι → ℚ)) :
    ∃ G : Finset (ι → ℚ),
      (∀ w : ι → ℚ, w ∈ PointedCone.hull ℚ (G : Set (ι → ℚ)) ↔
        ∀ a ∈ B, 0 ≤ ratDual a w) ∧
      (∀ x : ι → ℝ, x ∈ PointedCone.hull ℝ (ratCast '' (G : Set (ι → ℚ))) ↔
        ∀ a ∈ B, 0 ≤ ratDualToReal a x) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    let U₀ : Finset (ι → ℚ) := (Finset.univ.image fun i : ι ↦ Pi.single i (1 : ℚ)) ∪
      Finset.univ.image fun i : ι ↦ Pi.single i (-1 : ℚ)
    refine ⟨U₀, fun w ↦ ?_, fun x ↦ ?_⟩
    · simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
      refine Submodule.span_mono ?_ (mem_hull_pm_single w)
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
      refine Submodule.span_mono ?_ (mem_hull_pm_single x)
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨Pi.single i 1, Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_⟩
        funext j; by_cases hij : j = i <;> simp [hij]
      · refine ⟨Pi.single i (-1), Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_⟩
        funext j; by_cases hij : j = i <;> simp [hij]
  | @insert a B _ ih =>
    rcases ih with ⟨G, hG_rat, hG_real⟩
    refine ⟨G.halfspaceGenerators (ratDual a), fun w ↦ ?_, fun x ↦ ?_⟩
    · rw [Finset.hull_halfspaceGenerators]
      simp only [Submodule.mem_inf, PointedCone.mem_dual, Set.mem_singleton_iff,
        LinearMap.id_apply, forall_eq, hG_rat, Finset.mem_insert, forall_eq_or_imp, and_comm]
    · have himg : ratCast '' ((G.halfspaceGenerators (ratDual a) : Finset _) : Set (ι → ℚ)) =
          (((G.image ratCast).halfspaceGenerators (ratDualToReal a) : Finset _) : Set _) := by
        rw [← Finset.coe_image, ← halfspaceGenerators_image_ratCast]
      rw [himg, Finset.hull_halfspaceGenerators]
      simp only [Submodule.mem_inf, PointedCone.mem_dual, Set.mem_singleton_iff,
        LinearMap.id_apply, forall_eq, Finset.coe_image, hG_real, Finset.mem_insert,
        forall_eq_or_imp, and_comm]

private lemma hull_real_ratCast_mono_of_hull_rat_le {ι : Type*} {S G : Finset (ι → ℚ)}
    (hle : PointedCone.hull ℚ (S : Set (ι → ℚ)) ≤ PointedCone.hull ℚ (G : Set (ι → ℚ))) :
    PointedCone.hull ℝ (ratCast '' (S : Set (ι → ℚ))) ≤
      PointedCone.hull ℝ (ratCast '' (G : Set (ι → ℚ))) := by
  classical
  refine Submodule.span_le.mpr ?_; rintro _ ⟨s, hsS, rfl⟩
  have hsG : s ∈ PointedCone.hull ℚ (G : Set (ι → ℚ)) := hle (PointedCone.subset_hull hsS)
  rw [PointedCone.hull, Submodule.mem_span_finset] at hsG; rcases hsG with ⟨c, -, hsum⟩
  have hcast : ratCast s = ∑ g ∈ G, ((c g : ℚ) : ℝ) • ratCast g := funext fun i ↦ by
    have hi : s i = ∑ g ∈ G, c g • g i := by
      simpa only [Finset.sum_apply, Pi.smul_apply] using (congrFun hsum i).symm
    change s i = ∑ g ∈ G, (c g : ℚ) * g i at hi
    simp [ratCast_apply, hi]
  rw [hcast]
  exact Submodule.sum_mem _ fun g hgG ↦ PointedCone.smul_mem _
    (Rat.cast_nonneg.mpr (c g).2) (PointedCone.subset_hull ⟨g, hgG, rfl⟩)

/-- Minkowski–Weyl halfspace representation of a rational cone: in finite dimension, every rational
cone $\sigma \subseteq \mathbb{R}^\iota$ is cut out by finitely many homogeneous linear inequalities
with rational coefficients. -/
theorem IsRationalCone.exists_rationalHalfspaces {ι : Type*} [Fintype ι]
    {σ : PointedCone ℝ (ι → ℝ)} (hσ : IsRationalCone σ) :
    ∃ A : Finset (ι → ℚ),
      (σ : Set (ι → ℝ)) = {x : ι → ℝ | ∀ a ∈ A, 0 ≤ ∑ i, (a i : ℝ) * x i} := by
  classical
  rcases hσ with ⟨S, rfl⟩
  let σℚ : PointedCone ℚ (ι → ℚ) := PointedCone.hull ℚ (S : Set (ι → ℚ))
  obtain ⟨Φ, hΦ⟩ := PointedCone.fg_iff_dualFG.mp (Submodule.fg_span S.finite_toSet : σℚ.FG)
  let vec : Module.Dual ℚ (ι → ℚ) → (ι → ℚ) := fun φ i ↦ φ (Pi.single i 1)
  have hvec : ∀ (φ : Module.Dual ℚ (ι → ℚ)) (w : ι → ℚ), ratDual (vec φ) w = φ w := fun φ w ↦ by
    have hw : ∑ i : ι, w i • Pi.single i (1 : ℚ) = w := by funext j; simp [Pi.single_apply]
    calc
      ratDual (vec φ) w = ∑ i : ι, w i * φ (Pi.single i 1) := by simp [ratDual, vec, mul_comm]
      _ = φ (∑ i : ι, w i • Pi.single i (1 : ℚ)) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = φ w := by rw [hw]
  let A : Finset (ι → ℚ) := Φ.image vec
  obtain ⟨G, hG_rat, hG_real⟩ := exists_finset_hull_eq_halfspaces A
  have hσℚ_eq : PointedCone.hull ℚ (G : Set (ι → ℚ)) = σℚ := by
    ext w; dsimp only [σℚ, PointedCone.hull]; rw [hG_rat, ← hΦ]
    simp only [A, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hvec,
      PointedCone.mem_dual, Finset.mem_coe, LinearMap.id_apply]
  have hreal_eq : PointedCone.hull ℝ (ratCast '' (S : Set (ι → ℚ))) =
      PointedCone.hull ℝ (ratCast '' (G : Set (ι → ℚ))) :=
    le_antisymm (hull_real_ratCast_mono_of_hull_rat_le hσℚ_eq.ge)
      (hull_real_ratCast_mono_of_hull_rat_le hσℚ_eq.le)
  refine ⟨A, ?_⟩; ext x
  change x ∈ PointedCone.hull ℝ (ratCast '' (S : Set (ι → ℚ))) ↔ _
  rw [hreal_eq, hG_real]; rfl

/-- Rational Minkowski–Weyl equivalence: in finite dimension, a pointed cone $\sigma \subseteq
\mathbb{R}^\iota$ is generated by finitely many rational rays if and only if it is cut out by
finitely many rational linear halfspaces. -/
theorem isRationalCone_iff_exists_rationalHalfspaces {ι : Type*} [Fintype ι]
    {σ : PointedCone ℝ (ι → ℝ)} :
    IsRationalCone σ ↔
      ∃ A : Finset (ι → ℚ),
        (σ : Set (ι → ℝ)) = {x : ι → ℝ | ∀ a ∈ A, 0 ≤ ∑ i, (a i : ℝ) * x i} := by
  refine ⟨IsRationalCone.exists_rationalHalfspaces, fun ⟨A, hA⟩ ↦ ?_⟩
  obtain ⟨G, _, hG_real⟩ := exists_finset_hull_eq_halfspaces A
  refine ⟨G, SetLike.ext fun x ↦ ?_⟩
  change x ∈ (σ : Set (ι → ℝ)) ↔ _; rw [hA, hG_real]; rfl

/-- The intersection of two rational pointed cones in $\mathbb{R}^\iota$ (`[Finite ι]`) is a
rational pointed cone. -/
theorem IsRationalCone.inf {ι : Type*} [Finite ι] {σ τ : PointedCone ℝ (ι → ℝ)}
    (hσ : IsRationalCone σ) (hτ : IsRationalCone τ) : IsRationalCone (σ ⊓ τ) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨A₁, hA₁⟩ := hσ.exists_rationalHalfspaces
  obtain ⟨A₂, hA₂⟩ := hτ.exists_rationalHalfspaces
  refine isRationalCone_iff_exists_rationalHalfspaces.mpr ⟨A₁ ∪ A₂, ?_⟩
  ext x; change x ∈ (σ : Set (ι → ℝ)) ∧ x ∈ (τ : Set (ι → ℝ)) ↔ _; rw [hA₁, hA₂]
  simp only [Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]

/-- Intersecting a rational polytope $P \subseteq \mathbb{R}^\iota$ (`[Finite ι]`) with a rational
pointed cone $\sigma$ yields a rational polytope. -/
theorem IsRationalPolytope.inter_isRationalCone {ι : Type*} [Finite ι]
    {P : Set (ι → ℝ)} {σ : PointedCone ℝ (ι → ℝ)}
    (hP : IsRationalPolytope P) (hσ : IsRationalCone σ) :
    IsRationalPolytope (P ∩ (σ : Set (ι → ℝ))) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨A, hA⟩ := hσ.exists_rationalHalfspaces
  suffices ∀ B : Finset (ι → ℚ),
      IsRationalPolytope (P ∩ {x : ι → ℝ | ∀ a ∈ B, 0 ≤ ∑ i, (a i : ℝ) * x i}) by
    rw [hA]; exact this A
  intro B; induction B using Finset.induction_on with
  | empty =>
    have huniv : {x : ι → ℝ | ∀ a ∈ (∅ : Finset (ι → ℚ)), 0 ≤ ∑ i, (a i : ℝ) * x i} = Set.univ := by
      ext x; simp
    simpa only [huniv, Set.inter_univ] using hP
  | @insert a B _ ih =>
    have heq : P ∩ {x : ι → ℝ | ∀ b ∈ insert a B, 0 ≤ ∑ i, (b i : ℝ) * x i} =
        (P ∩ {x : ι → ℝ | ∀ b ∈ B, 0 ≤ ∑ i, (b i : ℝ) * x i}) ∩
          {x : ι → ℝ | ∑ i, ((-a) i : ℝ) * x i ≤ ((0 : ℚ) : ℝ)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
        Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, Rat.cast_zero, neg_nonpos]
      tauto
    rw [heq]; exact ih.inter_rationalHalfspace (-a) 0

end RationalCones

/-! ### Non-integer rational polytope witness -/

section Witness

/-- The rational interval $[0, 1/2] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$, generated by $0$ and
$1/2$. -/
def halfUnitIntervalPolytope : Set (Fin 1 → ℝ) :=
  rationalPolytope {0, fun _ ↦ (1 / 2 : ℚ)}

/-- Definitional unfolding of `LatticePolytope.halfUnitIntervalPolytope`. -/
theorem halfUnitIntervalPolytope_def :
    halfUnitIntervalPolytope = rationalPolytope {0, fun _ ↦ (1 / 2 : ℚ)} := by rfl

/-- `halfUnitIntervalPolytope` is a rational polytope. -/
theorem isRationalPolytope_halfUnitIntervalPolytope :
    IsRationalPolytope halfUnitIntervalPolytope :=
  isRationalPolytope_rationalPolytope _

/-- `halfUnitIntervalPolytope` has denominator $2$. -/
theorem polytopeDenominator_halfUnitIntervalPolytope :
    polytopeDenominator halfUnitIntervalPolytope = 2 := by
  have hsub : halfUnitIntervalPolytope ⊆ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> norm_num
    · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by positivity, by nlinarith⟩
  let v₁ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hv₁_mem : v₁ ∈ halfUnitIntervalPolytope := by
    rw [halfUnitIntervalPolytope_def]
    have hmem : (fun _ : Fin 1 ↦ (1 / 2 : ℚ)) ∈ ({0, fun _ ↦ (1 / 2 : ℚ)} : Finset _) := by simp
    convert ratCast_mem_rationalPolytope hmem using 1; funext i; norm_num
  have hv₁_ext : v₁ ∈ halfUnitIntervalPolytope.extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨hv₁_mem, fun x hx y hy hbtw ↦ ?_⟩
    rcases hbtw with ⟨a, b, ha, hb, hab, heq⟩
    have hx_le := (hsub hx).2; have hy_le := (hsub hy).2
    have heq0 : a * x 0 + b * y 0 = 1 / 2 := by simpa [v₁] using congrFun heq 0
    have hx0_eq : x 0 = 1 / 2 := by nlinarith
    have hy0_eq : y 0 = 1 / 2 := by nlinarith
    exact ⟨funext fun i ↦ by rw [Subsingleton.elim i 0, hx0_eq],
      funext fun i ↦ by rw [Subsingleton.elim i 0, hy0_eq]⟩
  have hdvd_left : 2 ∣ polytopeDenominator halfUnitIntervalPolytope := by
    simpa using dvd_polytopeDenominator_of_mem_extremePoints
      isRationalPolytope_halfUnitIntervalPolytope.isPolytope hv₁_ext 0 (q := 1 / 2) (by norm_num)
  have hdvd_right : polytopeDenominator halfUnitIntervalPolytope ∣ 2 := by
    refine (polytopeDenominator_dvd_iff isRationalPolytope_halfUnitIntervalPolytope).mpr
      fun v hv ↦ ?_
    rcases extremePoints_convexHull_subset hv with ⟨q, hq, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, by funext i; simp⟩
    · exact ⟨fun _ ↦ 1, by funext i; norm_num⟩
  exact Nat.dvd_antisymm hdvd_right hdvd_left

/-- `halfUnitIntervalPolytope` is not an integer lattice polytope, demonstrating that rational
polytopes strictly generalize integer lattice polytopes. -/
theorem not_exists_latticePolytope_halfUnitIntervalPolytope :
    ¬ ∃ S : Finset (Fin 1 → ℤ), halfUnitIntervalPolytope = latticePolytope S := by
  rintro ⟨S, hS⟩
  have hden := polytopeDenominator_halfUnitIntervalPolytope
  rw [hS, polytopeDenominator_latticePolytope] at hden; omega

end Witness

end LatticePolytope
