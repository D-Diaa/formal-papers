module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Convex.Slope

/-!
# Minkowski Gauge Norms on Centered Symmetric Convex Bodies and Planar Concave-Profile Bodies

This module develops Minkowski gauge norms associated to centered symmetric convex bodies in real
normed spaces, together with the geometry of planar symmetric convex bodies bounded by concave
upper profiles on $[-1, 1]$:

- **Centered symmetric convex bodies (`Convex.IsCenteredSymmetricConvexBody`)**: closed, bounded,
  convex, centrally symmetric subsets $K \subseteq E$ of a real normed space $E$ with
  $0 \in \mathrm{int}(K)$, with structural properties (`nonempty`, `absorbent`, `balanced`,
  `isVonNBounded`), exact gauge characterizations of membership, interior, frontier, and
  vanishing, norm equivalence of `gauge K`, continuous linear equivalence invariance, closed balls,
  and negation invariance of `extremePoints ℝ K`.
- **Minkowski normed spaces (`Convex.MinkowskiNormedSpace`)**: a transparent wrapper equipping $E$
  with $\|x\|_K = \mathrm{gauge}_K(x)$, carrying canonical `NormedAddCommGroup`, `NormedSpace ℝ`,
  `CompleteSpace` (when `[CompleteSpace E]`), `Module.Finite ℝ` (when `[Module.Finite ℝ E]`),
  `Nontrivial` (when `[Nontrivial E]`), `finrank` preservation, linear and continuous linear
  equivalences with $E$, unit-ball/sphere/open-ball identifications, and extreme-point
  correspondence with `extremePoints ℝ K`.
- **Planar symmetric concave-profile bodies (`Convex.planarSymmGraphBody`)**: for any upper
  profile $f \colon \mathbb{R} \to \mathbb{R}$ continuous and concave on $[-1, 1]$ with
  $0 < f(0)$ (without assuming $f$ is even),
  $\{(x, y) \in \mathbb{R}^2 \mid x \in [-1, 1],\; -f(-x) \le y \le f(x)\}$ is a centered symmetric
  convex body, with explicit interior and frontier characterizations, extreme-point criteria
  (endpoints, pointwise/local strict concavity, strict supporting lines, strict slope drops), and
  non-extremality on affine segments.
- **Concrete witnesses**: the planar $\ell^1$ unit ball `planarSymmGraphBody (fun x ↦ 1 - |x|)`
  with explicit Minkowski norm $\|(x, y)\| = |x| + |y|$, extreme points $(0, 1)$ and $(1, 0)$,
  non-extreme point $(1/2, 1/2)$, and negative witnesses for `IsCenteredSymmetricConvexBody`.

## Main declarations

- `Convex.IsCenteredSymmetricConvexBody` (`_def`, `_iff`, `nonempty`, `absorbent`, `balanced`,
  `pos_gauge_of_ne_zero`, `gauge_eq_zero_iff`, `mem_iff_gauge_le_one`,
  `mem_frontier_iff_gauge_eq_one`, `mem_interior_iff_gauge_lt_one`, `exists_gauge_equiv_norm`,
  `neg_mem_extremePoints_iff`, `image_continuousLinearEquiv`),
  `Convex.isCenteredSymmetricConvexBody_closedBall`.
- `Convex.MinkowskiNormedSpace` (`toMinkowski`, `ofMinkowski`, `linearEquiv`,
  `continuousLinearEquiv`, `norm_eq_gauge`, `closedBall_zero_one_eq`, `sphere_zero_one_eq`,
  `ball_zero_one_eq`, `finrank_eq`, `mem_extremePoints_closedBall_iff`,
  `extremePoints_closedBall_eq`).
- `Convex.planarSymmGraphBody`, `Convex.isCenteredSymmetricConvexBody_planarSymmGraphBody`,
  `Convex.mem_interior_planarSymmGraphBody_iff`, `Convex.mem_frontier_planarSymmGraphBody_iff`,
  `Convex.mem_frontier_planarSymmGraphBody_iff_of_eq_zero`,
  `Convex.mem_extremePoints_planarSymmGraphBody_one`,
  `Convex.mem_extremePoints_planarSymmGraphBody_neg_one`,
  `Convex.mem_extremePoints_planarSymmGraphBody_of_strictConcaveAt`,
  `Convex.mem_extremePoints_planarSymmGraphBody_of_strictConcaveOn`,
  `Convex.mem_extremePoints_planarSymmGraphBody_of_strictSupportLine`,
  `Convex.mem_extremePoints_planarSymmGraphBody_of_slope_drop`,
  `Convex.not_mem_extremePoints_planarSymmGraphBody_of_affineOn`.
- Witnesses: `Convex.isCenteredSymmetricConvexBody_planarSymmGraphBody_one_sub_abs`,
  `Convex.norm_minkowski_one_sub_abs`,
  `Convex.zero_one_mem_extremePoints_planarSymmGraphBody_one_sub_abs`,
  `Convex.one_zero_mem_extremePoints_planarSymmGraphBody_one_sub_abs`,
  `Convex.half_half_notMem_extremePoints_planarSymmGraphBody_one_sub_abs`,
  `Convex.not_isCenteredSymmetricConvexBody_empty`,
  `Convex.not_isCenteredSymmetricConvexBody_Icc_zero_one`.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology Pointwise

namespace Convex

/-! ### Centered symmetric convex bodies -/

section CenteredSymmetricConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset $K \subseteq E$ of a real normed space is a centered symmetric convex body if it is
convex, closed, bounded, contains $0$ in its interior, and is centrally symmetric
($-K \subseteq K$). -/
def IsCenteredSymmetricConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsClosed K ∧ Bornology.IsBounded K ∧ (0 : E) ∈ interior K ∧ ∀ x ∈ K, -x ∈ K

lemma isCenteredSymmetricConvexBody_def (K : Set E) :
    IsCenteredSymmetricConvexBody K ↔
      Convex ℝ K ∧ IsClosed K ∧ Bornology.IsBounded K ∧ (0 : E) ∈ interior K ∧ ∀ x ∈ K, -x ∈ K :=
  Iff.rfl

@[simp, grind =]
lemma isCenteredSymmetricConvexBody_iff (K : Set E) :
    IsCenteredSymmetricConvexBody K ↔
      Convex ℝ K ∧ IsClosed K ∧ Bornology.IsBounded K ∧ (0 : E) ∈ interior K ∧ ∀ x ∈ K, -x ∈ K :=
  Iff.rfl

namespace IsCenteredSymmetricConvexBody

variable {K : Set E}

/-- A centered symmetric convex body is convex. -/
theorem convex (hK : IsCenteredSymmetricConvexBody K) : Convex ℝ K := hK.1

/-- A centered symmetric convex body is closed. -/
theorem isClosed (hK : IsCenteredSymmetricConvexBody K) : IsClosed K := hK.2.1

/-- A centered symmetric convex body is bounded. -/
theorem isBounded (hK : IsCenteredSymmetricConvexBody K) : Bornology.IsBounded K := hK.2.2.1

/-- The origin lies in the interior of a centered symmetric convex body. -/
theorem zero_mem_interior (hK : IsCenteredSymmetricConvexBody K) : (0 : E) ∈ interior K :=
  hK.2.2.2.1

/-- A centered symmetric convex body is centrally symmetric. -/
theorem neg_mem (hK : IsCenteredSymmetricConvexBody K) {x : E} (hx : x ∈ K) : -x ∈ K :=
  hK.2.2.2.2 x hx

/-- Membership in a centered symmetric convex body is invariant under negation. -/
theorem neg_mem_iff (hK : IsCenteredSymmetricConvexBody K) {x : E} : -x ∈ K ↔ x ∈ K :=
  ⟨fun hx ↦ by simpa using hK.neg_mem hx, hK.neg_mem⟩

/-- The origin belongs to a centered symmetric convex body. -/
theorem zero_mem (hK : IsCenteredSymmetricConvexBody K) : (0 : E) ∈ K :=
  interior_subset hK.zero_mem_interior

/-- A centered symmetric convex body is nonempty. -/
theorem nonempty (hK : IsCenteredSymmetricConvexBody K) : K.Nonempty := ⟨0, hK.zero_mem⟩

/-- A centered symmetric convex body is a neighborhood of the origin. -/
theorem mem_nhds_zero (hK : IsCenteredSymmetricConvexBody K) : K ∈ 𝓝 (0 : E) :=
  mem_interior_iff_mem_nhds.mp hK.zero_mem_interior

/-- A centered symmetric convex body is absorbent over `ℝ`. -/
theorem absorbent (hK : IsCenteredSymmetricConvexBody K) : Absorbent ℝ K :=
  absorbent_nhds_zero hK.mem_nhds_zero

/-- A centered symmetric convex body is balanced over `ℝ`. -/
theorem balanced (hK : IsCenteredSymmetricConvexBody K) : Balanced ℝ K := by
  intro a ha; rw [Real.norm_eq_abs, abs_le] at ha
  rintro _ ⟨x, hx, rfl⟩
  have hmem := hK.convex hx (hK.neg_mem hx) (by linarith : 0 ≤ (1 + a) / 2)
    (by linarith : 0 ≤ (1 - a) / 2) (by ring)
  have hcomb : ((1 + a) / 2) • x + ((1 - a) / 2) • (-x) = a • x := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
  rwa [hcomb] at hmem

/-- A centered symmetric convex body is von Neumann bounded over `ℝ`. -/
theorem isVonNBounded (hK : IsCenteredSymmetricConvexBody K) : Bornology.IsVonNBounded ℝ K :=
  (NormedSpace.isVonNBounded_iff ℝ).mpr hK.isBounded

/-- The Minkowski gauge of a centered symmetric convex body is strictly positive away from `0`. -/
theorem pos_gauge_of_ne_zero (hK : IsCenteredSymmetricConvexBody K) {x : E} (hx : x ≠ 0) :
    0 < gauge K x := (gauge_pos hK.absorbent hK.isVonNBounded).mpr hx

/-- The Minkowski gauge of a centered symmetric convex body is positive iff `x ≠ 0`. -/
theorem gauge_pos_iff (hK : IsCenteredSymmetricConvexBody K) {x : E} : 0 < gauge K x ↔ x ≠ 0 :=
  gauge_pos hK.absorbent hK.isVonNBounded

/-- The Minkowski gauge of a centered symmetric convex body vanishes iff `x = 0`. -/
theorem gauge_eq_zero_iff (hK : IsCenteredSymmetricConvexBody K) {x : E} : gauge K x = 0 ↔ x = 0 :=
  gauge_eq_zero hK.absorbent hK.isVonNBounded

/-- A point lies in a centered symmetric convex body iff its Minkowski gauge is at most `1`. -/
theorem mem_iff_gauge_le_one (hK : IsCenteredSymmetricConvexBody K) {x : E} :
    x ∈ K ↔ gauge K x ≤ 1 := by
  simpa [hK.isClosed.closure_eq] using
    (gauge_le_one_iff_mem_closure hK.convex hK.mem_nhds_zero).symm

/-- A point lies in the frontier of a centered symmetric convex body iff its gauge equals `1`. -/
theorem mem_frontier_iff_gauge_eq_one (hK : IsCenteredSymmetricConvexBody K) {x : E} :
    x ∈ frontier K ↔ gauge K x = 1 :=
  (gauge_eq_one_iff_mem_frontier hK.convex hK.mem_nhds_zero).symm

/-- A point lies in the interior of a centered symmetric convex body iff its gauge is `< 1`. -/
theorem mem_interior_iff_gauge_lt_one (hK : IsCenteredSymmetricConvexBody K) {x : E} :
    x ∈ interior K ↔ gauge K x < 1 :=
  (gauge_lt_one_iff_mem_interior hK.convex hK.mem_nhds_zero).symm

/-- Subadditivity of the Minkowski gauge of a centered symmetric convex body. -/
theorem gauge_add_le (hK : IsCenteredSymmetricConvexBody K) (x y : E) :
    gauge K (x + y) ≤ gauge K x + gauge K y := _root_.gauge_add_le hK.convex hK.absorbent x y

/-- Absolute homogeneity of the Minkowski gauge of a centered symmetric convex body. -/
theorem gauge_smul (hK : IsCenteredSymmetricConvexBody K) (r : ℝ) (x : E) :
    gauge K (r • x) = |r| * gauge K x := by
  simpa [Real.norm_eq_abs] using _root_.gauge_smul hK.balanced r x

/-- Evenness of the Minkowski gauge of a centered symmetric convex body. -/
theorem gauge_neg (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    gauge K (-x) = gauge K x :=
  _root_.gauge_neg (fun _ hx ↦ hK.neg_mem hx) x

/-- The Minkowski gauge of a centered symmetric convex body is equivalent to the ambient norm. -/
theorem exists_gauge_equiv_norm (hK : IsCenteredSymmetricConvexBody K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ gauge K x ∧ gauge K x ≤ C * ‖x‖ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hK.mem_nhds_zero
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR'_sub : K ⊆ closedBall (0 : E) R' :=
    hR_sub.trans (closedBall_subset_closedBall (le_max_left R 1))
  refine ⟨R'⁻¹, r⁻¹, inv_pos.mpr hR'_pos, inv_pos.mpr hr_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlow : ‖x‖ / R' ≤ gauge K x :=
      le_gauge_of_subset_closedBall hK.absorbent hR'_pos.le hR'_sub
    simpa [div_eq_inv_mul] using hlow
  · have hhi : r * gauge K x ≤ ‖x‖ := mul_gauge_le_norm hr_sub
    calc gauge K x = r⁻¹ * (r * gauge K x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      _ ≤ r⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hr_pos.le)

/-- Negation preserves the extreme points of a centered symmetric convex body. -/
theorem neg_mem_extremePoints_iff (hK : IsCenteredSymmetricConvexBody K) {x : E} :
    -x ∈ extremePoints ℝ K ↔ x ∈ extremePoints ℝ K := by
  have haux : ∀ y : E, y ∈ extremePoints ℝ K → -y ∈ extremePoints ℝ K := by
    intro y hy
    rw [mem_extremePoints_iff_left] at hy ⊢
    refine ⟨hK.neg_mem hy.1, fun p hp q hq hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hneg_seg : y ∈ openSegment ℝ (-p) (-q) :=
      ⟨a, b, ha, hb, hab, by rw [smul_neg, smul_neg, ← neg_add, hcomb, neg_neg]⟩
    exact neg_eq_iff_eq_neg.mp (hy.2 (-p) (hK.neg_mem hp) (-q) (hK.neg_mem hq) hneg_seg)
  exact ⟨fun hx ↦ by simpa using haux (-x) hx, haux x⟩

/-- The image of a centered symmetric convex body under a continuous linear equivalence is again a
centered symmetric convex body. -/
theorem image_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hK : IsCenteredSymmetricConvexBody K) (e : E ≃L[ℝ] F) :
    IsCenteredSymmetricConvexBody (e '' K) := by
  refine ⟨hK.convex.linear_image e.toLinearMap, e.toHomeomorph.isClosed_image.mpr hK.isClosed,
    e.toContinuousLinearMap.lipschitzWith.isBounded_image hK.isBounded, ?_, ?_⟩
  · change (0 : F) ∈ interior (e.toHomeomorph '' K)
    rw [← e.toHomeomorph.image_interior]
    exact ⟨0, hK.zero_mem_interior, map_zero e⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK.neg_mem hx, map_neg e x⟩

end IsCenteredSymmetricConvexBody

/-- Every closed ball of positive radius centered at `0` in a real normed space is a centered
symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_closedBall {r : ℝ} (hr : 0 < r) :
    IsCenteredSymmetricConvexBody (closedBall (0 : E) r) := by
  refine ⟨convex_closedBall 0 r, isClosed_closedBall, isBounded_closedBall, ?_, ?_⟩
  · exact interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)
  · intro x hx
    simpa [mem_closedBall_zero_iff] using hx

/-- The empty set is not a centered symmetric convex body. -/
theorem not_isCenteredSymmetricConvexBody_empty :
    ¬ IsCenteredSymmetricConvexBody (∅ : Set E) := fun h ↦ by simpa using h.zero_mem

/-- The asymmetric interval `[0, 1]` in `ℝ` is not a centered symmetric convex body. -/
theorem not_isCenteredSymmetricConvexBody_Icc_zero_one :
    ¬ IsCenteredSymmetricConvexBody (Icc (0 : ℝ) 1) := fun h ↦ by
  have hneg : (-1 : ℝ) ∈ Icc (0 : ℝ) 1 := h.neg_mem ⟨zero_le_one, le_rfl⟩
  linarith [hneg.1]

end CenteredSymmetricConvexBody

/-! ### Minkowski normed spaces -/

section MinkowskiNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Type wrapper equipping a real normed space `E` with the Minkowski gauge norm of a centered
symmetric convex body `K ⊆ E`. -/
@[ext]
structure MinkowskiNormedSpace (K : Set E) (hK : IsCenteredSymmetricConvexBody K) where
  /-- Unwrap an element of `MinkowskiNormedSpace K hK` back to the ambient normed space `E`. -/
  ofMinkowski : E

namespace MinkowskiNormedSpace

variable {K : Set E} {hK : IsCenteredSymmetricConvexBody K}

/-- Wrap an element of `E` into `MinkowskiNormedSpace K hK`. -/
def toMinkowski (K : Set E) (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    MinkowskiNormedSpace K hK := ⟨x⟩

lemma toMinkowski_def (K : Set E) (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    toMinkowski K hK x = ⟨x⟩ := rfl

@[simp, grind =] lemma ofMinkowski_toMinkowski (x : E) : (toMinkowski K hK x).ofMinkowski = x := rfl

@[simp, grind =] lemma toMinkowski_ofMinkowski (x : MinkowskiNormedSpace K hK) :
    toMinkowski K hK x.ofMinkowski = x := rfl

/-- Additive commutative group structure on `MinkowskiNormedSpace K hK`. -/
instance instAddCommGroup : AddCommGroup (MinkowskiNormedSpace K hK) where
  zero := ⟨0⟩; add x y := ⟨x.ofMinkowski + y.ofMinkowski⟩; neg x := ⟨-x.ofMinkowski⟩
  sub x y := ⟨x.ofMinkowski - y.ofMinkowski⟩
  nsmul n x := ⟨n • x.ofMinkowski⟩; zsmul n x := ⟨n • x.ofMinkowski⟩
  add_assoc x y z := MinkowskiNormedSpace.ext (add_assoc x.ofMinkowski y.ofMinkowski z.ofMinkowski)
  zero_add x := MinkowskiNormedSpace.ext (zero_add x.ofMinkowski)
  add_zero x := MinkowskiNormedSpace.ext (add_zero x.ofMinkowski)
  nsmul_zero x := MinkowskiNormedSpace.ext (zero_nsmul x.ofMinkowski)
  nsmul_succ n x := MinkowskiNormedSpace.ext (succ_nsmul x.ofMinkowski n)
  zsmul_zero' x := MinkowskiNormedSpace.ext (zero_zsmul x.ofMinkowski)
  zsmul_succ' n x := MinkowskiNormedSpace.ext (SubNegMonoid.zsmul_succ' n x.ofMinkowski)
  zsmul_neg' n x := MinkowskiNormedSpace.ext (SubNegMonoid.zsmul_neg' n x.ofMinkowski)
  sub_eq_add_neg x y := MinkowskiNormedSpace.ext (sub_eq_add_neg x.ofMinkowski y.ofMinkowski)
  neg_add_cancel x := MinkowskiNormedSpace.ext (neg_add_cancel x.ofMinkowski)
  add_comm x y := MinkowskiNormedSpace.ext (add_comm x.ofMinkowski y.ofMinkowski)

/-- Real vector space structure on `MinkowskiNormedSpace K hK`. -/
instance instModule : Module ℝ (MinkowskiNormedSpace K hK) where
  smul r x := ⟨r • x.ofMinkowski⟩
  one_smul x := MinkowskiNormedSpace.ext (one_smul ℝ x.ofMinkowski)
  mul_smul a b x := MinkowskiNormedSpace.ext (mul_smul a b x.ofMinkowski)
  smul_zero a := MinkowskiNormedSpace.ext (smul_zero a)
  smul_add a x y := MinkowskiNormedSpace.ext (smul_add a x.ofMinkowski y.ofMinkowski)
  add_smul a b x := MinkowskiNormedSpace.ext (add_smul a b x.ofMinkowski)
  zero_smul x := MinkowskiNormedSpace.ext (zero_smul ℝ x.ofMinkowski)

@[simp, grind =] lemma ofMinkowski_zero : (0 : MinkowskiNormedSpace K hK).ofMinkowski = 0 := rfl

@[simp, grind =] lemma ofMinkowski_add (x y : MinkowskiNormedSpace K hK) :
    (x + y).ofMinkowski = x.ofMinkowski + y.ofMinkowski := rfl

@[simp, grind =] lemma ofMinkowski_neg (x : MinkowskiNormedSpace K hK) :
    (-x).ofMinkowski = -x.ofMinkowski := rfl

@[simp, grind =] lemma ofMinkowski_sub (x y : MinkowskiNormedSpace K hK) :
    (x - y).ofMinkowski = x.ofMinkowski - y.ofMinkowski := rfl

@[simp, grind =] lemma ofMinkowski_smul (r : ℝ) (x : MinkowskiNormedSpace K hK) :
    (r • x).ofMinkowski = r • x.ofMinkowski := rfl

@[simp, grind =] lemma toMinkowski_zero : toMinkowski K hK 0 = 0 := rfl

@[simp, grind =] lemma toMinkowski_add (x y : E) :
    toMinkowski K hK (x + y) = toMinkowski K hK x + toMinkowski K hK y := rfl

@[simp, grind =] lemma toMinkowski_neg (x : E) : toMinkowski K hK (-x) = -toMinkowski K hK x := rfl

@[simp, grind =] lemma toMinkowski_sub (x y : E) :
    toMinkowski K hK (x - y) = toMinkowski K hK x - toMinkowski K hK y := rfl

@[simp, grind =] lemma toMinkowski_smul (r : ℝ) (x : E) :
    toMinkowski K hK (r • x) = r • toMinkowski K hK x := rfl

/-- Canonical `ℝ`-linear equivalence `MinkowskiNormedSpace K hK ≃ₗ[ℝ] E`. -/
def linearEquiv (K : Set E) (hK : IsCenteredSymmetricConvexBody K) :
    MinkowskiNormedSpace K hK ≃ₗ[ℝ] E where
  toFun := ofMinkowski; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := toMinkowski K hK; left_inv _ := rfl; right_inv _ := rfl

lemma linearEquiv_def (K : Set E) (hK : IsCenteredSymmetricConvexBody K)
    (x : MinkowskiNormedSpace K hK) : linearEquiv K hK x = x.ofMinkowski := rfl

@[simp, grind =] lemma linearEquiv_apply (x : MinkowskiNormedSpace K hK) :
    linearEquiv K hK x = x.ofMinkowski := rfl

@[simp, grind =] lemma linearEquiv_symm_apply (x : E) :
    (linearEquiv K hK).symm x = toMinkowski K hK x := rfl

/-- Minkowski gauge norm on `MinkowskiNormedSpace K hK`. -/
noncomputable instance instNorm : Norm (MinkowskiNormedSpace K hK) :=
  ⟨fun x ↦ gauge K x.ofMinkowski⟩

/-- The norm on `MinkowskiNormedSpace K hK` is the Minkowski gauge `gauge K`. -/
@[simp, grind =] theorem norm_eq_gauge (x : MinkowskiNormedSpace K hK) :
    ‖x‖ = gauge K x.ofMinkowski := rfl

/-- `NormedAddCommGroup` structure on `MinkowskiNormedSpace K hK` induced by `gauge K`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (MinkowskiNormedSpace K hK) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ gauge_nonneg x.ofMinkowski
      norm_eq_zero_iff := fun x ↦ by
        rw [norm_eq_gauge, hK.gauge_eq_zero_iff]
        exact ⟨fun h ↦ MinkowskiNormedSpace.ext h, fun h ↦ congrArg ofMinkowski h⟩
      norm_smul := fun r x ↦ by
        rw [norm_eq_gauge, norm_eq_gauge, ofMinkowski_smul, Real.norm_eq_abs]
        exact hK.gauge_smul r x.ofMinkowski
      norm_triangle := fun x y ↦ hK.gauge_add_le x.ofMinkowski y.ofMinkowski }

/-- `NormedSpace ℝ` structure on `MinkowskiNormedSpace K hK` induced by `gauge K`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (MinkowskiNormedSpace K hK) where
  norm_smul_le r x := by
    rw [norm_eq_gauge, norm_eq_gauge, ofMinkowski_smul, Real.norm_eq_abs]
    exact (hK.gauge_smul r x.ofMinkowski).le

/-- Membership in the closed unit ball of `MinkowskiNormedSpace K hK` is membership in `K`. -/
theorem mem_closedBall_zero_one_iff {x : MinkowskiNormedSpace K hK} :
    x ∈ closedBall (0 : MinkowskiNormedSpace K hK) 1 ↔ x.ofMinkowski ∈ K := by
  rw [mem_closedBall_zero_iff, norm_eq_gauge, hK.mem_iff_gauge_le_one]

/-- Membership in the unit sphere of `MinkowskiNormedSpace K hK` is membership in `frontier K`. -/
theorem mem_sphere_zero_one_iff {x : MinkowskiNormedSpace K hK} :
    x ∈ sphere (0 : MinkowskiNormedSpace K hK) 1 ↔ x.ofMinkowski ∈ frontier K := by
  rw [mem_sphere_zero_iff_norm, norm_eq_gauge, hK.mem_frontier_iff_gauge_eq_one]

/-- Membership in the open unit ball of `MinkowskiNormedSpace K hK` is membership in
`interior K`. -/
theorem mem_ball_zero_one_iff {x : MinkowskiNormedSpace K hK} :
    x ∈ ball (0 : MinkowskiNormedSpace K hK) 1 ↔ x.ofMinkowski ∈ interior K := by
  rw [mem_ball_zero_iff, norm_eq_gauge, hK.mem_interior_iff_gauge_lt_one]

/-- The closed unit ball of `MinkowskiNormedSpace K hK` is the preimage of `K`. -/
theorem closedBall_zero_one_eq :
    closedBall (0 : MinkowskiNormedSpace K hK) 1 = ofMinkowski ⁻¹' K :=
  Set.ext fun _ ↦ mem_closedBall_zero_one_iff

/-- The unit sphere of `MinkowskiNormedSpace K hK` is the preimage of `frontier K`. -/
theorem sphere_zero_one_eq :
    sphere (0 : MinkowskiNormedSpace K hK) 1 = ofMinkowski ⁻¹' frontier K :=
  Set.ext fun _ ↦ mem_sphere_zero_one_iff

/-- The open unit ball of `MinkowskiNormedSpace K hK` is the preimage of `interior K`. -/
theorem ball_zero_one_eq :
    ball (0 : MinkowskiNormedSpace K hK) 1 = ofMinkowski ⁻¹' interior K :=
  Set.ext fun _ ↦ mem_ball_zero_one_iff

/-- Canonical continuous linear equivalence `MinkowskiNormedSpace K hK ≃L[ℝ] E`. -/
noncomputable def continuousLinearEquiv (K : Set E) (hK : IsCenteredSymmetricConvexBody K) :
    MinkowskiNormedSpace K hK ≃L[ℝ] E where
  toLinearEquiv := linearEquiv K hK
  continuous_toFun := by
    obtain ⟨c, _, hc_pos, _, hle⟩ := hK.exists_gauge_equiv_norm
    exact ((linearEquiv K hK).toLinearMap.mkContinuous c⁻¹ fun x ↦ by
      have h1 : c * ‖x.ofMinkowski‖ ≤ ‖x‖ := (hle x.ofMinkowski).1
      calc ‖(linearEquiv K hK) x‖ = c⁻¹ * (c * ‖x.ofMinkowski‖) := by
            rw [linearEquiv_apply, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ ≤ c⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)).continuous
  continuous_invFun := by
    obtain ⟨_, C, _, _, hle⟩ := hK.exists_gauge_equiv_norm
    exact ((linearEquiv K hK).symm.toLinearMap.mkContinuous C fun x ↦ (hle x).2).continuous

lemma continuousLinearEquiv_def (K : Set E) (hK : IsCenteredSymmetricConvexBody K)
    (x : MinkowskiNormedSpace K hK) : continuousLinearEquiv K hK x = x.ofMinkowski := rfl

@[simp, grind =] lemma continuousLinearEquiv_apply (x : MinkowskiNormedSpace K hK) :
    continuousLinearEquiv K hK x = x.ofMinkowski := rfl

@[simp, grind =] lemma continuousLinearEquiv_symm_apply (x : E) :
    (continuousLinearEquiv K hK).symm x = toMinkowski K hK x := rfl

@[simp] lemma toLinearEquiv_continuousLinearEquiv :
    (continuousLinearEquiv K hK).toLinearEquiv = linearEquiv K hK := rfl

/-- Completeness transfers from `E` to `MinkowskiNormedSpace K hK`. -/
noncomputable instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (MinkowskiNormedSpace K hK) := by
  let e : MinkowskiNormedSpace K hK ≃ᵤ E :=
    { toEquiv := (continuousLinearEquiv K hK).toEquiv
      uniformContinuous_toFun :=
        (continuousLinearEquiv K hK).toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun :=
        (continuousLinearEquiv K hK).symm.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

/-- Finite-dimensionality transfers from `E` to `MinkowskiNormedSpace K hK`. -/
instance instModuleFinite [Module.Finite ℝ E] : Module.Finite ℝ (MinkowskiNormedSpace K hK) :=
  Module.Finite.equiv (linearEquiv K hK).symm

/-- Nontriviality transfers from `E` to `MinkowskiNormedSpace K hK`. -/
instance instNontrivial [Nontrivial E] : Nontrivial (MinkowskiNormedSpace K hK) :=
  (linearEquiv K hK).symm.injective.nontrivial

/-- The Minkowski normed space has the same `ℝ`-dimension as the ambient space `E`. -/
@[simp] theorem finrank_eq : Module.finrank ℝ (MinkowskiNormedSpace K hK) = Module.finrank ℝ E :=
  (linearEquiv K hK).finrank_eq

/-- Extreme points of the closed unit ball in `MinkowskiNormedSpace K hK` correspond precisely to
the extreme points of `K` in `E`. -/
@[simp, grind =] theorem mem_extremePoints_closedBall_iff {x : MinkowskiNormedSpace K hK} :
    x ∈ extremePoints ℝ (closedBall (0 : MinkowskiNormedSpace K hK) 1) ↔
      x.ofMinkowski ∈ extremePoints ℝ K := by
  rw [mem_extremePoints_iff_left, mem_extremePoints_iff_left, mem_closedBall_zero_one_iff]
  constructor
  · rintro ⟨hxK, h⟩
    refine ⟨hxK, fun p hp q hq hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    exact congrArg ofMinkowski <| h (toMinkowski K hK p) (mem_closedBall_zero_one_iff.mpr hp)
      (toMinkowski K hK q) (mem_closedBall_zero_one_iff.mpr hq)
      ⟨a, b, ha, hb, hab, MinkowskiNormedSpace.ext hcomb⟩
  · rintro ⟨hxK, h⟩
    refine ⟨hxK, fun p hp q hq hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    exact MinkowskiNormedSpace.ext <| h p.ofMinkowski (mem_closedBall_zero_one_iff.mp hp)
      q.ofMinkowski (mem_closedBall_zero_one_iff.mp hq)
      ⟨a, b, ha, hb, hab, congrArg ofMinkowski hcomb⟩

/-- The extreme points of the closed unit ball equal the preimage of `extremePoints ℝ K`. -/
theorem extremePoints_closedBall_eq :
    extremePoints ℝ (closedBall (0 : MinkowskiNormedSpace K hK) 1) =
      ofMinkowski ⁻¹' extremePoints ℝ K :=
  Set.ext fun _ ↦ mem_extremePoints_closedBall_iff

end MinkowskiNormedSpace

end MinkowskiNormedSpace

/-! ### Planar symmetric concave-profile convex bodies -/

section PlanarSymmGraphBody

/-- Centrally symmetric planar body bounded above by the graph of `f` on `[-1, 1]` and below by its
central reflection `x ↦ -f (-x)`. No evenness hypothesis on `f` is required. -/
def planarSymmGraphBody (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ -f (-p.1) ≤ p.2 ∧ p.2 ≤ f p.1}

lemma planarSymmGraphBody_def (f : ℝ → ℝ) :
    planarSymmGraphBody f =
      {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ -f (-p.1) ≤ p.2 ∧ p.2 ≤ f p.1} := rfl

@[simp, grind =] lemma mem_planarSymmGraphBody_iff {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ planarSymmGraphBody f ↔ p.1 ∈ Icc (-1 : ℝ) 1 ∧ -f (-p.1) ≤ p.2 ∧ p.2 ≤ f p.1 := Iff.rfl

/-- `planarSymmGraphBody f` is centrally symmetric for every profile `f : ℝ → ℝ`. -/
theorem neg_mem_planarSymmGraphBody_iff {f : ℝ → ℝ} {p : ℝ × ℝ} :
    -p ∈ planarSymmGraphBody f ↔ p ∈ planarSymmGraphBody f := by
  simp only [mem_planarSymmGraphBody_iff, Prod.fst_neg, Prod.snd_neg, neg_neg]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A concave profile on `[-1, 1]` defines a convex planar symmetric graph body. -/
theorem convex_planarSymmGraphBody {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f) :
    Convex ℝ (planarSymmGraphBody f) := by
  intro p hp q hq a b ha hb hab
  rw [mem_planarSymmGraphBody_iff] at hp hq ⊢
  have hup := @hconc.2 p.1 hp.1 q.1 hq.1 a b ha hb hab
  have hlo := @hconc.2 (-p.1) ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    (-q.1) ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩ a b ha hb hab
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hup hlo ⊢
  refine ⟨convex_Icc (-1 : ℝ) 1 hp.1 hq.1 ha hb hab, ?_, ?_⟩
  · rw [show a * -p.1 + b * -q.1 = -(a * p.1 + b * q.1) by ring] at hlo
    linarith [add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha)
      (mul_le_mul_of_nonneg_left hq.2.1 hb)]
  · linarith [add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha)
      (mul_le_mul_of_nonneg_left hq.2.2 hb)]

private lemma continuousOn_planarProfile_sub {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc (-1 : ℝ) 1))
    {S : Set (ℝ × ℝ)} (hS : S ⊆ Prod.fst ⁻¹' Icc (-1 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - (-f (-p.1))) S ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 - p.2) S := by
  have hf_fst : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) S :=
    hcont.comp continuous_fst.continuousOn hS
  have hf_neg : ContinuousOn (fun p : ℝ × ℝ ↦ -f (-p.1)) S :=
    (hcont.comp (continuous_neg.comp continuous_fst).continuousOn fun p hp ↦ by
      have h := hS hp; dsimp; exact ⟨by linarith [h.2], by linarith [h.1]⟩).neg
  exact ⟨continuous_snd.continuousOn.sub hf_neg, hf_fst.sub continuous_snd.continuousOn⟩

/-- Continuity of `f` on `[-1, 1]` implies closedness of `planarSymmGraphBody f`. -/
theorem isClosed_planarSymmGraphBody {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IsClosed (planarSymmGraphBody f) := by
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Icc (-1 : ℝ) 1
  have hS : IsClosed S := isClosed_Icc.preimage continuous_fst
  obtain ⟨hc_lo, hc_up⟩ := continuousOn_planarProfile_sub hcont Subset.rfl
  have heq : planarSymmGraphBody f =
      (S ∩ (fun p : ℝ × ℝ ↦ p.2 - (-f (-p.1))) ⁻¹' Ici (0 : ℝ)) ∩
        (S ∩ (fun p : ℝ × ℝ ↦ f p.1 - p.2) ⁻¹' Ici (0 : ℝ)) := by
    ext p; simp only [mem_planarSymmGraphBody_iff, mem_inter_iff, mem_preimage, mem_Ici, S,
      sub_nonneg]; tauto
  exact heq ▸ (hc_lo.preimage_isClosed_of_isClosed hS isClosed_Ici).inter
    (hc_up.preimage_isClosed_of_isClosed hS isClosed_Ici)

/-- Continuity of `f` on `[-1, 1]` implies boundedness of `planarSymmGraphBody f`. -/
theorem isBounded_planarSymmGraphBody {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Bornology.IsBounded (planarSymmGraphBody f) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : ℝ)
  refine ((isBounded_Icc (-1 : ℝ) 1).prod (isBounded_Icc (-M) M)).subset fun p hp ↦ ?_
  rw [mem_planarSymmGraphBody_iff] at hp
  have hpM : |f p.1| ≤ M := by simpa [Real.norm_eq_abs] using hM (mem_image_of_mem f hp.1)
  have hnpM : |f (-p.1)| ≤ M := by
    simpa [Real.norm_eq_abs] using
      hM (mem_image_of_mem f ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)
  rw [abs_le] at hpM hnpM
  exact ⟨hp.1, ⟨by linarith [hp.2.1, hnpM.2], by linarith [hp.2.2, hpM.2]⟩⟩

private lemma profile_nonneg_of_concaveOn {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f) (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1)
    (hf_zero : 0 ≤ f 0) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ f x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · have h := @hconc.2 (-1) ⟨le_rfl, (by norm_num : (-1 : ℝ) ≤ 1)⟩
      0 ⟨(by norm_num : (-1 : ℝ) ≤ 0), zero_le_one⟩ (-x) (1 + x)
      (by linarith) (by linarith [hx.1]) (by ring)
    simp only [smul_eq_mul] at h
    rw [show -x * (-1) + (1 + x) * 0 = x by ring] at h; nlinarith [hx.1]
  · have h := @hconc.2 0 ⟨(by norm_num : (-1 : ℝ) ≤ 0), zero_le_one⟩
      1 ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩ (1 - x) x (by linarith [hx.2]) hx0.le (by ring)
    simp only [smul_eq_mul] at h
    rw [show (1 - x) * 0 + x * 1 = x by ring] at h; nlinarith [hx.2]

/-- Explicit characterization of the interior of `planarSymmGraphBody f` for any profile `f`
continuous on `[-1, 1]`. -/
theorem mem_interior_planarSymmGraphBody_iff {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (-1 : ℝ) 1)) {p : ℝ × ℝ} :
    p ∈ interior (planarSymmGraphBody f) ↔
      p.1 ∈ Ioo (-1 : ℝ) 1 ∧ -f (-p.1) < p.2 ∧ p.2 < f p.1 := by
  constructor
  · intro hp
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hq : ∀ q : ℝ × ℝ, |q.1 - p.1| < δ → |q.2 - p.2| < δ → q ∈ planarSymmGraphBody f :=
      fun q h1 h2 ↦ hball <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2⟩
    have hh : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ_pos)]; linarith
    have hnh : |-(δ / 2)| < δ := by rwa [abs_neg]
    have h0 : |(0 : ℝ)| < δ := by simpa using hδ_pos
    have hR := hq (p.1 + δ / 2, p.2) (by simpa using hh) (by simpa using h0)
    have hL := hq (p.1 - δ / 2, p.2) (by simpa [sub_eq_add_neg] using hnh) (by simpa using h0)
    have hU := hq (p.1, p.2 + δ / 2) (by simpa using h0) (by simpa using hh)
    have hD := hq (p.1, p.2 - δ / 2) (by simpa using h0) (by simpa [sub_eq_add_neg] using hnh)
    rw [mem_planarSymmGraphBody_iff] at hR hL hU hD
    exact ⟨⟨by linarith [hL.1.1], by linarith [hR.1.2]⟩, by linarith [hD.2.1], by linarith [hU.2.2]⟩
  · intro hp
    let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Ioo (-1 : ℝ) 1 ∧ -f (-q.1) < q.2 ∧ q.2 < f q.1}
    let S₀ : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (-1 : ℝ) 1
    have hS₀ : IsOpen S₀ := isOpen_Ioo.preimage continuous_fst
    obtain ⟨hc_lo, hc_up⟩ :=
      continuousOn_planarProfile_sub hcont (S := S₀) fun _ hq ↦ Ioo_subset_Icc_self hq
    have hU_eq : U = (S₀ ∩ (fun q : ℝ × ℝ ↦ q.2 - (-f (-q.1))) ⁻¹' Ioi (0 : ℝ)) ∩
        (S₀ ∩ (fun q : ℝ × ℝ ↦ f q.1 - q.2) ⁻¹' Ioi (0 : ℝ)) := by
      ext q; simp only [U, S₀, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]; tauto
    exact interior_maximal (show U ⊆ planarSymmGraphBody f from
        fun _ hq ↦ ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩)
      (hU_eq ▸ (hc_lo.isOpen_inter_preimage hS₀ isOpen_Ioi).inter
        (hc_up.isOpen_inter_preimage hS₀ isOpen_Ioi)) hp

/-- Explicit characterization of the frontier of `planarSymmGraphBody f` for any profile `f`
continuous on `[-1, 1]`. -/
theorem mem_frontier_planarSymmGraphBody_iff {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (-1 : ℝ) 1)) {p : ℝ × ℝ} :
    p ∈ frontier (planarSymmGraphBody f) ↔
      p ∈ planarSymmGraphBody f ∧
        (p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -f (-p.1) ∨ p.2 = f p.1) := by
  rw [frontier, (isClosed_planarSymmGraphBody hcont).closure_eq, Set.mem_sdiff,
    mem_interior_planarSymmGraphBody_iff hcont]
  constructor
  · rintro ⟨hp, hnot⟩; refine ⟨hp, ?_⟩
    rw [mem_planarSymmGraphBody_iff] at hp; by_contra h; push Not at h
    rcases h with ⟨h1, h2, h3, h4⟩
    exact hnot ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm h1), lt_of_le_of_ne hp.1.2 h2⟩,
      lt_of_le_of_ne hp.2.1 (Ne.symm h3), lt_of_le_of_ne hp.2.2 h4⟩
  · rintro ⟨hp, hcase⟩; refine ⟨hp, fun hint ↦ ?_⟩
    rcases hcase with h1 | h2 | h3 | h4 <;> linarith [hint.1.1, hint.1.2, hint.2.1, hint.2.2]

/-- Any continuous concave profile `f` on `[-1, 1]` with `0 < f 0` yields a centered symmetric
convex body `planarSymmGraphBody f`. -/
theorem isCenteredSymmetricConvexBody_planarSymmGraphBody {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f) (hf_zero : 0 < f 0) :
    IsCenteredSymmetricConvexBody (planarSymmGraphBody f) := by
  refine ⟨convex_planarSymmGraphBody hconc, isClosed_planarSymmGraphBody hcont,
    isBounded_planarSymmGraphBody hcont, ?_, fun _ hp ↦ neg_mem_planarSymmGraphBody_iff.mpr hp⟩
  rw [mem_interior_planarSymmGraphBody_iff hcont]
  exact ⟨⟨by norm_num, by norm_num⟩, by simp [hf_zero], by simpa using hf_zero⟩

/-- Simplified frontier characterization when the profile vanishes at both endpoints
`f (-1) = 0` and `f 1 = 0`. -/
theorem mem_frontier_planarSymmGraphBody_iff_of_eq_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hf_neg : f (-1) = 0) (hf_one : f 1 = 0) (hf_zero : 0 < f 0) {p : ℝ × ℝ} :
    p ∈ frontier (planarSymmGraphBody f) ↔
      p.1 ∈ Icc (-1 : ℝ) 1 ∧ (p.2 = f p.1 ∨ p.2 = -f (-p.1)) := by
  rw [mem_frontier_planarSymmGraphBody_iff hcont]
  have hnn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x := fun _ hx ↦
    profile_nonneg_of_concaveOn hconc hf_neg.ge hf_one.ge hf_zero.le hx
  constructor
  · rintro ⟨hp, hcase⟩; rw [mem_planarSymmGraphBody_iff] at hp; refine ⟨hp.1, ?_⟩
    rcases hcase with h1 | h2 | h3 | h4
    · left; rw [h1, hf_neg] at hp ⊢
      linarith [hp.2.2, show (0 : ℝ) ≤ p.2 by simpa [hf_one] using hp.2.1]
    · left; rw [h2, hf_one] at hp ⊢
      linarith [hp.2.2, show (0 : ℝ) ≤ p.2 by simpa [hf_neg] using hp.2.1]
    · exact Or.inr h3
    · exact Or.inl h4
  · rintro ⟨hx, hup | hlo⟩
    · have hnx : -p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact ⟨⟨hx, by linarith [hnn p.1 hx, hnn (-p.1) hnx], hup.le⟩, Or.inr (Or.inr (Or.inr hup))⟩
    · have hnx : -p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact ⟨⟨hx, hlo.ge, by linarith [hnn p.1 hx, hnn (-p.1) hnx]⟩, Or.inr (Or.inr (Or.inl hlo))⟩

/-! ### Extreme points of planar symmetric concave-profile bodies -/

/-- The right corner `(1, f 1)` is an extreme point of `planarSymmGraphBody f` whenever
`0 ≤ f (-1)` and `0 ≤ f 1`. -/
theorem mem_extremePoints_planarSymmGraphBody_one {f : ℝ → ℝ}
    (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1) :
    ((1 : ℝ), f 1) ∈ extremePoints ℝ (planarSymmGraphBody f) := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨⟨by norm_num, le_rfl⟩, by linarith, le_rfl⟩, fun p hp q hq hseg ↦ ?_⟩
  rw [mem_planarSymmGraphBody_iff] at hp hq; rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have h1 : a * p.1 + b * q.1 = 1 := by
    simpa [Prod.smul_fst, Prod.fst_add] using congrArg Prod.fst hcomb
  have h2 : a * p.2 + b * q.2 = f 1 := by
    simpa [Prod.smul_snd, Prod.snd_add] using congrArg Prod.snd hcomb
  have hp1 : p.1 = 1 := by nlinarith [hp.1.2, hq.1.2]
  have hq1 : q.1 = 1 := by nlinarith [hp.1.2, hq.1.2]
  exact Prod.ext hp1 (by nlinarith [hp1 ▸ hp.2.2, hq1 ▸ hq.2.2])

/-- The left corner `(-1, f (-1))` is an extreme point of `planarSymmGraphBody f` whenever
`0 ≤ f (-1)` and `0 ≤ f 1`. -/
theorem mem_extremePoints_planarSymmGraphBody_neg_one {f : ℝ → ℝ}
    (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1) :
    ((-1 : ℝ), f (-1)) ∈ extremePoints ℝ (planarSymmGraphBody f) := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨⟨le_rfl, by norm_num⟩, by simp; linarith, le_rfl⟩, fun p hp q hq hseg ↦ ?_⟩
  rw [mem_planarSymmGraphBody_iff] at hp hq; rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have h1 : a * p.1 + b * q.1 = -1 := by
    simpa [Prod.smul_fst, Prod.fst_add] using congrArg Prod.fst hcomb
  have h2 : a * p.2 + b * q.2 = f (-1) := by
    simpa [Prod.smul_snd, Prod.snd_add] using congrArg Prod.snd hcomb
  have hp1 : p.1 = -1 := by nlinarith [hp.1.1, hq.1.1]
  have hq1 : q.1 = -1 := by nlinarith [hp.1.1, hq.1.1]
  exact Prod.ext hp1 (by nlinarith [hp1 ▸ hp.2.2, hq1 ▸ hq.2.2])

/-- Pointwise strict-concavity criterion for upper-boundary extreme points of
`planarSymmGraphBody f`. -/
theorem mem_extremePoints_planarSymmGraphBody_of_strictConcaveAt {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1) (hf_zero : 0 < f 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1)
    (hstrict : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, x ≠ y →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a * x + b * y = x₀ →
        a * f x + b * f y < f x₀) :
    (x₀, f x₀) ∈ extremePoints ℝ (planarSymmGraphBody f) := by
  have hnn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x := fun _ hx ↦
    profile_nonneg_of_concaveOn hconc hf_neg hf_one hf_zero.le hx
  have hnx₀ : -x₀ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨hx₀, by linarith [hnn x₀ hx₀, hnn (-x₀) hnx₀], le_rfl⟩, fun p hp q hq hseg ↦ ?_⟩
  rw [mem_planarSymmGraphBody_iff] at hp hq; rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have h1 : a * p.1 + b * q.1 = x₀ := by
    simpa [Prod.smul_fst, Prod.fst_add] using congrArg Prod.fst hcomb
  have h2 : a * p.2 + b * q.2 = f x₀ := by
    simpa [Prod.smul_snd, Prod.snd_add] using congrArg Prod.snd hcomb
  have hle : f x₀ ≤ a * f p.1 + b * f q.1 := by
    linarith [add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha.le)
      (mul_le_mul_of_nonneg_left hq.2.2 hb.le)]
  have hpq1 : p.1 = q.1 := by
    by_contra hne; exact not_lt_of_ge hle (hstrict p.1 hp.1 q.1 hq.1 hne a b ha hb hab h1)
  have hp1 : p.1 = x₀ := by
    have : (a + b) * p.1 = x₀ := by rw [← h1, hpq1]; ring
    rwa [hab, one_mul] at this
  have hq1 : q.1 = x₀ := hpq1.symm.trans hp1
  have hpu : p.2 ≤ f x₀ := hp1 ▸ hp.2.2
  have hqu : q.2 ≤ f x₀ := hq1 ▸ hq.2.2
  have hp2 : p.2 = f x₀ := le_antisymm hpu <| by
    have : a * (f x₀ - p.2) + b * (f x₀ - q.2) = 0 := by
      calc a * (f x₀ - p.2) + b * (f x₀ - q.2)
          = (a + b) * f x₀ - (a * p.2 + b * q.2) := by ring
        _ = 0 := by rw [hab, one_mul, h2, sub_self]
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hqu)]
  exact Prod.ext hp1 hp2

private lemma concaveOn_left_secant_le {f : ℝ → ℝ} {s : Set ℝ} (hconc : ConcaveOn ℝ s f)
    {x u x₀ : ℝ} (hx : x ∈ s) (hx₀ : x₀ ∈ s) (hxu : x < u) (hux₀ : u < x₀) :
    (f x₀ - f u) / (x₀ - u) ≤ (f x₀ - f x) / (x₀ - x) := by
  have h := hconc.neg.secant_mono_aux3 hx hx₀ hxu hux₀
  simp only [Pi.neg_apply] at h
  have h1 : (-f x₀ - -f x) / (x₀ - x) = -((f x₀ - f x) / (x₀ - x)) := by ring
  have h2 : (-f x₀ - -f u) / (x₀ - u) = -((f x₀ - f u) / (x₀ - u)) := by ring
  linarith

private lemma concaveOn_right_secant_le {f : ℝ → ℝ} {s : Set ℝ} (hconc : ConcaveOn ℝ s f)
    {x₀ v x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) (hx₀v : x₀ < v) (hvx : v < x) :
    (f x - f x₀) / (x - x₀) ≤ (f v - f x₀) / (v - x₀) := by
  have h := hconc.neg.secant_mono_aux1 hx₀ hx hx₀v hvx
  simp only [Pi.neg_apply] at h
  rw [div_le_div_iff₀ (sub_pos.mpr (hx₀v.trans hvx)) (sub_pos.mpr hx₀v)]
  linarith

/-- Local strict concavity on a subinterval `[a, b] ⊆ [-1, 1]` containing `x₀` in its interior
implies that `(x₀, f x₀)` is an extreme point of `planarSymmGraphBody f`. -/
theorem mem_extremePoints_planarSymmGraphBody_of_strictConcaveOn {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1) (hf_zero : 0 < f 0)
    {a b x₀ : ℝ} (hab_sub : Icc a b ⊆ Icc (-1 : ℝ) 1) (hx₀ : x₀ ∈ Ioo a b)
    (hstrict : StrictConcaveOn ℝ (Icc a b) f) :
    (x₀, f x₀) ∈ extremePoints ℝ (planarSymmGraphBody f) := by
  have hx₀_Icc : x₀ ∈ Icc (-1 : ℝ) 1 := hab_sub (Ioo_subset_Icc_self hx₀)
  refine mem_extremePoints_planarSymmGraphBody_of_strictConcaveAt hconc hf_neg hf_one hf_zero
    hx₀_Icc fun x hx y hy hxy α β hα hβ hαβ hcomb ↦ ?_
  have haux : ∀ {u v s t : ℝ}, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 → u < v →
      0 < s → 0 < t → s + t = 1 → s * u + t * v = x₀ → s * f u + t * f v < f x₀ := by
    intro u v s t hu hv huv hs ht hst hmix
    have hux : u < x₀ := by
      have : x₀ - u = t * (v - u) := by
        calc x₀ - u = s * u + t * v - (s + t) * u := by rw [hst, one_mul, hmix]
          _ = t * (v - u) := by ring
      linarith [mul_pos ht (sub_pos.mpr huv)]
    have hxv : x₀ < v := by
      have : v - x₀ = s * (v - u) := by
        calc v - x₀ = (s + t) * v - (s * u + t * v) := by rw [hst, one_mul, hmix]
          _ = s * (v - u) := by ring
      linarith [mul_pos hs (sub_pos.mpr huv)]
    let u' : ℝ := (max u a + x₀) / 2
    let v' : ℝ := (x₀ + min v b) / 2
    have hmax_lt : max u a < x₀ := max_lt hux hx₀.1
    have hmin_gt : x₀ < min v b := lt_min hxv hx₀.2
    have hu'_mem : u' ∈ Icc a b :=
      ⟨by dsimp [u']; linarith [le_max_right u a, hx₀.1], by dsimp [u']; linarith [hx₀.2]⟩
    have hv'_mem : v' ∈ Icc a b :=
      ⟨by dsimp [v']; linarith [hx₀.1], by dsimp [v']; linarith [min_le_right v b, hx₀.2]⟩
    have hslope : (f v - f x₀) / (v - x₀) < (f x₀ - f u) / (x₀ - u) :=
      lt_of_le_of_lt (concaveOn_right_secant_le hconc hx₀_Icc hv (by dsimp [v']; linarith)
          (by dsimp [v']; linarith [min_le_left v b]))
        (lt_of_lt_of_le (hstrict.slope_anti_adjacent hu'_mem hv'_mem
            (by dsimp [u']; linarith) (by dsimp [v']; linarith))
          (concaveOn_left_secant_le hconc hu hx₀_Icc (by dsimp [u']; linarith [le_max_left u a])
            (by dsimp [u']; linarith)))
    have h1 : 0 < v - x₀ := sub_pos.mpr hxv
    rw [div_lt_div_iff₀ h1 (sub_pos.mpr hux)] at hslope
    have hrel : s * (x₀ - u) = t * (v - x₀) := by
      have : s * u + t * v = (s + t) * x₀ := by rw [hst, one_mul, hmix]
      linarith
    have hprod := mul_lt_mul_of_pos_left hslope hs
    have hkey : (v - x₀) * (s * f u + t * f v) < (v - x₀) * f x₀ := by
      have hsub1 : s * ((f v - f x₀) * (x₀ - u)) = (v - x₀) * (t * (f v - f x₀)) := by
        calc s * ((f v - f x₀) * (x₀ - u)) = (s * (x₀ - u)) * (f v - f x₀) := by ring
          _ = (t * (v - x₀)) * (f v - f x₀) := by rw [hrel]
          _ = (v - x₀) * (t * (f v - f x₀)) := by ring
      have hsub2 : s * ((f x₀ - f u) * (v - x₀)) = (v - x₀) * (s * (f x₀ - f u)) := by ring
      rw [hsub1, hsub2] at hprod
      have : (v - x₀) * (f x₀ - (s * f u + t * f v)) =
          (v - x₀) * (s * (f x₀ - f u)) - (v - x₀) * (t * (f v - f x₀)) := by
        calc (v - x₀) * (f x₀ - (s * f u + t * f v))
            = (v - x₀) * ((s + t) * f x₀ - (s * f u + t * f v)) := by rw [hst, one_mul]
          _ = (v - x₀) * (s * (f x₀ - f u)) - (v - x₀) * (t * (f v - f x₀)) := by ring
      linarith
    exact lt_of_mul_lt_mul_left hkey h1.le
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact haux hx hy hlt hα hβ hαβ hcomb
  · linarith [haux hy hx hgt hβ hα (by linarith) (by linarith)]

/-- Strict upper supporting line criterion: if `f x < f x₀ + m * (x - x₀)` for all
`x ∈ [-1, 1] \ {x₀}`, then `(x₀, f x₀)` is an extreme point of `planarSymmGraphBody f`. -/
theorem mem_extremePoints_planarSymmGraphBody_of_strictSupportLine {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1) (hf_zero : 0 < f 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1)
    {m : ℝ} (hsupp : ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ x₀ → f x < f x₀ + m * (x - x₀)) :
    (x₀, f x₀) ∈ extremePoints ℝ (planarSymmGraphBody f) := by
  refine mem_extremePoints_planarSymmGraphBody_of_strictConcaveAt hconc hf_neg hf_one hf_zero
    hx₀ fun x hx y hy hxy a b ha hb hab hcomb ↦ ?_
  have hx_ne : x ≠ x₀ := fun h ↦ hxy <| by
    have : b * (y - x) = 0 := by
      linarith [show a * x + b * y = (a + b) * x by rw [hab, one_mul, hcomb, h]]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb.ne')).symm
  have hy_ne : y ≠ x₀ := fun h ↦ hxy <| by
    have : a * (x - y) = 0 := by
      linarith [show a * x + b * y = (a + b) * y by rw [hab, one_mul, hcomb, h]]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha.ne')
  have h1 := mul_lt_mul_of_pos_left (hsupp x hx hx_ne) ha
  have h2 := mul_lt_mul_of_pos_left (hsupp y hy hy_ne) hb
  have hrhs : a * (f x₀ + m * (x - x₀)) + b * (f x₀ + m * (y - x₀)) = f x₀ := by
    calc a * (f x₀ + m * (x - x₀)) + b * (f x₀ + m * (y - x₀))
        = (a + b) * f x₀ + m * ((a * x + b * y) - (a + b) * x₀) := by ring
      _ = f x₀ := by rw [hab, hcomb]; ring
  linarith

/-- Corner extreme-point criterion: if the right secant slopes near `x₀` are bounded above by `mR`
and the left secant slopes near `x₀` are bounded below by `mL` with `mR < mL`, then `(x₀, f x₀)`
is an extreme point of `planarSymmGraphBody f`. -/
theorem mem_extremePoints_planarSymmGraphBody_of_slope_drop {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1) (hf_zero : 0 < f 0)
    {a b x₀ mL mR : ℝ} (hab_sub : Icc a b ⊆ Icc (-1 : ℝ) 1) (hx₀ : x₀ ∈ Ioo a b)
    (hdrop : mR < mL)
    (hleft : ∀ u ∈ Ioo a x₀, mL ≤ (f x₀ - f u) / (x₀ - u))
    (hright : ∀ v ∈ Ioo x₀ b, (f v - f x₀) / (v - x₀) ≤ mR) :
    (x₀, f x₀) ∈ extremePoints ℝ (planarSymmGraphBody f) := by
  have hx₀_Icc : x₀ ∈ Icc (-1 : ℝ) 1 := hab_sub (Ioo_subset_Icc_self hx₀)
  refine mem_extremePoints_planarSymmGraphBody_of_strictSupportLine hconc hf_neg hf_one hf_zero
    hx₀_Icc (m := (mL + mR) / 2) fun x hx hx_ne ↦ ?_
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · let u : ℝ := (max x a + x₀) / 2
    have hmax_lt : max x a < x₀ := max_lt hlt hx₀.1
    have hu_mem : u ∈ Ioo a x₀ :=
      ⟨by dsimp [u]; linarith [le_max_right x a, hx₀.1], by dsimp [u]; linarith⟩
    have hxu : x < u := by dsimp [u]; linarith [le_max_left x a]
    have hslope := (hleft u hu_mem).trans (concaveOn_left_secant_le hconc hx hx₀_Icc hxu hu_mem.2)
    have hpos : 0 < x₀ - x := sub_pos.mpr hlt
    have hmul := (le_div_iff₀ hpos).mp hslope
    nlinarith [hdrop, hpos]
  · let v : ℝ := (x₀ + min x b) / 2
    have hmin_gt : x₀ < min x b := lt_min hgt hx₀.2
    have hv_mem : v ∈ Ioo x₀ b :=
      ⟨by dsimp [v]; linarith, by dsimp [v]; linarith [min_le_right x b, hx₀.2]⟩
    have hvx : v < x := by dsimp [v]; linarith [min_le_left x b]
    have hslope := (concaveOn_right_secant_le hconc hx₀_Icc hx hv_mem.1 hvx).trans (hright v hv_mem)
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    have hmul := (div_le_iff₀ hpos).mp hslope
    nlinarith [hdrop, hpos]

/-- Non-extremality on an affine segment: if `f` is affine on `[a, b] ⊆ [-1, 1]` and `a < x₀ < b`,
then `(x₀, f x₀)` is not an extreme point of `planarSymmGraphBody f`. -/
theorem not_mem_extremePoints_planarSymmGraphBody_of_affineOn {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hf_neg : 0 ≤ f (-1)) (hf_one : 0 ≤ f 1) (hf_zero : 0 < f 0)
    {a b x₀ : ℝ} (hab_sub : Icc a b ⊆ Icc (-1 : ℝ) 1) (hx₀ : x₀ ∈ Ioo a b)
    (haff : ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c) :
    (x₀, f x₀) ∉ extremePoints ℝ (planarSymmGraphBody f) := by
  intro hextr
  rcases haff with ⟨m, c, hmc⟩
  have hnonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x := fun _ hx ↦
    profile_nonneg_of_concaveOn hconc hf_neg hf_one hf_zero.le hx
  have ha_mem : a ∈ Icc (-1 : ℝ) 1 := hab_sub ⟨le_rfl, (hx₀.1.trans hx₀.2).le⟩
  have hb_mem : b ∈ Icc (-1 : ℝ) 1 := hab_sub ⟨(hx₀.1.trans hx₀.2).le, le_rfl⟩
  have hna : -a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha_mem.2], by linarith [ha_mem.1]⟩
  have hnb : -b ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hb_mem.2], by linarith [hb_mem.1]⟩
  have hp : (a, f a) ∈ planarSymmGraphBody f :=
    ⟨ha_mem, by linarith [hnonneg a ha_mem, hnonneg (-a) hna], le_rfl⟩
  have hq : (b, f b) ∈ planarSymmGraphBody f :=
    ⟨hb_mem, by linarith [hnonneg b hb_mem, hnonneg (-b) hnb], le_rfl⟩
  have hba : 0 < b - a := sub_pos.mpr (hx₀.1.trans hx₀.2)
  set s : ℝ := (b - x₀) / (b - a)
  set t : ℝ := (x₀ - a) / (b - a)
  have hst : s + t = 1 := by dsimp [s, t]; field_simp [hba.ne']; ring
  have hcomb1 : s * a + t * b = x₀ := by dsimp [s, t]; field_simp [hba.ne']; ring
  have hcomb2 : s * f a + t * f b = f x₀ := by
    rw [hmc a ⟨le_rfl, (hx₀.1.trans hx₀.2).le⟩, hmc b ⟨(hx₀.1.trans hx₀.2).le, le_rfl⟩,
      hmc x₀ (Ioo_subset_Icc_self hx₀)]
    calc s * (m * a + c) + t * (m * b + c) = m * (s * a + t * b) + (s + t) * c := by ring
      _ = m * x₀ + c := by rw [hcomb1, hst, one_mul]
  have hseg : (x₀, f x₀) ∈ openSegment ℝ (a, f a) (b, f b) :=
    ⟨s, t, div_pos (sub_pos.mpr hx₀.2) hba, div_pos (sub_pos.mpr hx₀.1) hba, hst,
      Prod.ext hcomb1 hcomb2⟩
  exact hx₀.1.ne (congrArg Prod.fst ((mem_extremePoints_iff_left.mp hextr).2 (a, f a) hp
    (b, f b) hq hseg))

end PlanarSymmGraphBody

/-! ### Concrete planar witness: the $\ell^1$ unit ball -/

section PlanarWitness

private lemma continuousOn_one_sub_abs :
    ContinuousOn (fun x : ℝ ↦ 1 - |x|) (Icc (-1 : ℝ) 1) :=
  (continuous_const.sub continuous_abs).continuousOn

private lemma concaveOn_one_sub_abs :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ 1 - |x|) := by
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := (abs_add_le (a * x) (b * y)).trans
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

/-- The planar $\ell^1$ diamond `planarSymmGraphBody (fun x ↦ 1 - |x|)` is a centered symmetric
convex body. -/
theorem isCenteredSymmetricConvexBody_planarSymmGraphBody_one_sub_abs :
    IsCenteredSymmetricConvexBody (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|)) :=
  isCenteredSymmetricConvexBody_planarSymmGraphBody continuousOn_one_sub_abs
    concaveOn_one_sub_abs (by norm_num)

/-- The Minkowski gauge norm of the planar $\ell^1$ diamond equals $|x| + |y|$. -/
theorem norm_minkowski_one_sub_abs
    (p : MinkowskiNormedSpace (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|))
      isCenteredSymmetricConvexBody_planarSymmGraphBody_one_sub_abs) :
    ‖p‖ = |p.ofMinkowski.1| + |p.ofMinkowski.2| := by
  have hK := isCenteredSymmetricConvexBody_planarSymmGraphBody_one_sub_abs
  have hmem : ∀ q : ℝ × ℝ, q ∈ planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|) ↔ |q.1| + |q.2| ≤ 1 := by
    intro q; simp only [mem_planarSymmGraphBody_iff, abs_neg]
    constructor
    · rintro ⟨_, h3, h4⟩
      have hq2 : |q.2| ≤ 1 - |q.1| := abs_le.mpr ⟨by linarith, by linarith⟩; linarith
    · intro h
      have hq1 : |q.1| ≤ 1 := by linarith [abs_nonneg q.2]
      have hq2 : |q.2| ≤ 1 - |q.1| := by linarith
      rw [abs_le] at hq1 hq2; exact ⟨hq1, by linarith [hq2.1], by linarith [hq2.2]⟩
  set s : ℝ := |p.ofMinkowski.1| + |p.ofMinkowski.2|
  rcases eq_or_lt_of_le (add_nonneg (abs_nonneg p.ofMinkowski.1) (abs_nonneg p.ofMinkowski.2))
      with hs0 | hs_pos
  · have hp1 : p.ofMinkowski.1 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg p.ofMinkowski.1, abs_nonneg p.ofMinkowski.2])
    have hp2 : p.ofMinkowski.2 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg p.ofMinkowski.1, abs_nonneg p.ofMinkowski.2])
    rw [show p = 0 from MinkowskiNormedSpace.ext (Prod.ext hp1 hp2), norm_zero]; exact hs0
  · have hsum : |s⁻¹ * p.ofMinkowski.1| + |s⁻¹ * p.ofMinkowski.2| = 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos), ← mul_add]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hfront : (s⁻¹ • p.ofMinkowski) ∈ frontier (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|)) := by
      rw [mem_frontier_planarSymmGraphBody_iff continuousOn_one_sub_abs]
      refine ⟨(hmem _).mpr hsum.le, ?_⟩
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_neg]
      rcases le_total 0 (s⁻¹ * p.ofMinkowski.2) with h2 | h2
      · rw [abs_of_nonneg h2] at hsum; exact Or.inr (Or.inr (Or.inr (by linarith)))
      · rw [abs_of_nonpos h2] at hsum; exact Or.inr (Or.inr (Or.inl (by linarith)))
    have hgauge1 := hK.mem_frontier_iff_gauge_eq_one.mp hfront
    rw [hK.gauge_smul, abs_of_pos (inv_pos.mpr hs_pos)] at hgauge1
    rw [MinkowskiNormedSpace.norm_eq_gauge]
    calc gauge (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|)) p.ofMinkowski
        = s * (s⁻¹ * gauge (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|)) p.ofMinkowski) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      _ = s := by rw [hgauge1, mul_one]

/-- `(0, 1)` is an extreme point of the planar $\ell^1$ diamond. -/
theorem zero_one_mem_extremePoints_planarSymmGraphBody_one_sub_abs :
    ((0 : ℝ), 1) ∈ extremePoints ℝ (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|)) := by
  have h := mem_extremePoints_planarSymmGraphBody_of_slope_drop concaveOn_one_sub_abs
    (by norm_num) (by norm_num) (by norm_num) (a := -1) (b := 1) (x₀ := 0)
    (mL := 1) (mR := -1) Subset.rfl ⟨by norm_num, by norm_num⟩ (by norm_num)
    (fun u hu ↦ by
      rw [abs_zero, abs_of_neg hu.2]; have hne : (0 : ℝ) - u ≠ 0 := by linarith [hu.2]
      have : (1 - 0 - (1 - -u)) / (0 - u) = 1 := by field_simp [hne]; ring
      linarith)
    (fun v hv ↦ by
      rw [abs_zero, abs_of_pos hv.1]; have hne : v - 0 ≠ 0 := by linarith [hv.1]
      have : (1 - v - (1 - 0)) / (v - 0) = -1 := by field_simp [hne]; ring
      linarith)
  simpa using h

/-- `(1, 0)` is an extreme point of the planar $\ell^1$ diamond. -/
theorem one_zero_mem_extremePoints_planarSymmGraphBody_one_sub_abs :
    ((1 : ℝ), 0) ∈ extremePoints ℝ (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|)) := by
  simpa using mem_extremePoints_planarSymmGraphBody_one
    (f := fun x : ℝ ↦ 1 - |x|) (by norm_num) (by norm_num)

/-- `(1 / 2, 1 / 2)` is not an extreme point of the planar $\ell^1$ diamond. -/
theorem half_half_notMem_extremePoints_planarSymmGraphBody_one_sub_abs :
    ((1 / 2 : ℝ), 1 / 2) ∉ extremePoints ℝ (planarSymmGraphBody (fun x : ℝ ↦ 1 - |x|)) := by
  have h := not_mem_extremePoints_planarSymmGraphBody_of_affineOn concaveOn_one_sub_abs
    (by norm_num) (by norm_num) (by norm_num) (a := 0) (b := 1) (x₀ := 1 / 2)
    (Icc_subset_Icc_left (by norm_num)) ⟨by norm_num, by norm_num⟩
    ⟨-1, 1, fun x hx ↦ by rw [abs_of_nonneg hx.1]; ring⟩
  have hval : (1 : ℝ) - |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rwa [hval] at h

end PlanarWitness

end Convex
