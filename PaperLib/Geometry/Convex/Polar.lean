module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Polar

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# One-Sided Polarity, the Convex Bipolar Theorem, and Gauge–Support Duality

This module develops the one-sided polarity theory of convex geometry on real vector spaces,
locally convex topological vector spaces, real inner product spaces, and origin-interior convex
bodies (`ConvexBody E`), building directly on `Mathlib.Analysis.LocallyConvex.Polar`,
`TauCeti.Analysis.Convex.Body`, `TauCeti.Analysis.Convex.Gauge`, and
`PaperLib.Geometry.Convex.SupportFunction`:

- **One-sided polars and polar convex bodies**: `LinearMap.oneSidedPolar` for general real bilinear
  pairings $B \colon E \times F \to \mathbb{R}$, `StrongDual.oneSidedPolar` for continuous dual
  pairings, `InnerProductSpace.oneSidedPolar` for real inner product spaces, and bundled polar
  convex bodies `ConvexBody.polarBody` for convex bodies containing $0$ in their interior.
- **Calculus of one-sided polars and comparison with symmetric polars**: origin membership,
  convexity, antitonicity, union-to-intersection, invariance under adjoining $0$ and convex hulls,
  positive dilation inversion, norm/metric closedness, invariance under closed convex hulls
  adjoining $0$, and the exact criterion `LinearMap.oneSidedPolar_eq_polar_iff` characterizing
  agreement with Mathlib's symmetric polar `LinearMap.polar`, illustrated by nontrivial positive
  and negative witnesses on $\mathbb{R}$.
- **One-sided convex bipolar theorem**: `StrongDual.bipolar_oneSidedPolar` on arbitrary locally
  convex real topological vector spaces (requiring neither completeness nor Hausdorffness) and
  `InnerProductSpace.oneSidedPolar_oneSidedPolar` on complete real inner product spaces.
- **Origin-interior polar bodies, gauge–support duality, and intersection–hull duality**:
  involutivity `ConvexBody.polarBody_polarBody`, order-reversing equivalence
  `ConvexBody.polarBody_le_polarBody_iff`, orthogonal equivariance, explicit closed-ball polarity
  $(\overline{B}(0, R))^\circ = \overline{B}(0, R^{-1})$, Minkowski gauge–support identities
  `ConvexBody.gauge_eq_innerSupportFun_polarBody` and
  `ConvexBody.gauge_polarBody_eq_innerSupportFun`, and the polar-of-intersection formula
  `InnerProductSpace.oneSidedPolar_inter_coe` and `ConvexBody.polarBody_interOfZeroMemInterior`.

## Main declarations

- `LinearMap.oneSidedPolar`, `StrongDual.oneSidedPolar`, `InnerProductSpace.oneSidedPolar`:
  one-sided polars for bilinear pairings, continuous duals, and real inner product spaces.
- `LinearMap.oneSidedPolar_eq_polar_iff`, `LinearMap.oneSidedPolar_mul_Icc_neg_one_one`,
  `LinearMap.oneSidedPolar_mul_Icc_zero_one_ne_polar`: comparison with symmetric polars and
  nontrivial witnesses on $\mathbb{R}$.
- `StrongDual.bipolar_oneSidedPolar`, `InnerProductSpace.oneSidedPolar_oneSidedPolar`,
  `InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex`: one-sided convex bipolar
  theorems.
- `ConvexBody.polarBody`, `ConvexBody.zero_mem_interior_polarBody`,
  `ConvexBody.polarBody_polarBody`, `ConvexBody.polarBody_le_polarBody_iff`,
  `ConvexBody.polarBody_closedBall`: polarity of origin-interior convex bodies.
- `ConvexBody.gauge_eq_innerSupportFun_polarBody`,
  `ConvexBody.gauge_polarBody_eq_innerSupportFun`: Minkowski gauge–support duality.
- `ConvexBody.interOfZeroMemInterior`, `InnerProductSpace.oneSidedPolar_inter_coe`,
  `ConvexBody.polarBody_interOfZeroMemInterior`: intersection–hull polarity.
-/

public section

open Set
open scoped Pointwise Topology

/-! ### Private analytic helpers -/

/-- Two nonnegative real numbers satisfying the same strict-positive upper bounds are equal. -/
private lemma eq_of_nonneg_of_forall_pos_le_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → (a ≤ t ↔ b ≤ t)) : a = b := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact (h (b + ε) (by linarith)).mpr (by linarith)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact (h (a + ε) (by linarith)).mp (by linarith)

/-! ### One-sided polar for general real bilinear pairings -/

namespace LinearMap

section AddCommMonoid

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- The one-sided polar $S^{\circ, B} = \{ y \in F \mid \forall x \in S,\; B(x, y) \le 1 \}$ of a
subset $S \subseteq E$ with respect to an $\mathbb{R}$-bilinear pairing $B \colon E \times F \to
\mathbb{R}$. -/
def oneSidedPolar (S : Set E) : Set F :=
  {y : F | ∀ x ∈ S, B x y ≤ 1}

/-- Definitional unfolding of `LinearMap.oneSidedPolar`. -/
theorem oneSidedPolar_def (S : Set E) :
    B.oneSidedPolar S = {y : F | ∀ x ∈ S, B x y ≤ 1} := (rfl)

/-- Membership criterion for `LinearMap.oneSidedPolar`: `y ∈ B.oneSidedPolar S` if and only if
`B x y ≤ 1` for all `x ∈ S`. -/
@[simp, grind =]
theorem mem_oneSidedPolar {S : Set E} {y : F} :
    y ∈ B.oneSidedPolar S ↔ ∀ x ∈ S, B x y ≤ 1 :=
  Iff.rfl

/-- The origin `0` belongs to every one-sided polar `B.oneSidedPolar S`. -/
theorem zero_mem_oneSidedPolar (S : Set E) : (0 : F) ∈ B.oneSidedPolar S :=
  fun _ _ ↦ by simp

/-- Every one-sided polar contains $0$ and is therefore nonempty. -/
theorem oneSidedPolar_nonempty (S : Set E) : (B.oneSidedPolar S).Nonempty :=
  ⟨0, B.zero_mem_oneSidedPolar S⟩

/-- The one-sided polar $S^{\circ, B}$ is convex for every subset $S \subseteq E$. -/
theorem convex_oneSidedPolar (S : Set E) : Convex ℝ (B.oneSidedPolar S) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc a * B x y₁ + b * B x y₂
      ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hy₁ x hx) ha)
        (mul_le_mul_of_nonneg_left (hy₂ x hx) hb)
    _ = 1 := by linarith

/-- One-sided polarity reverses inclusion: $S \subseteq T \implies T^{\circ, B} \subseteq
S^{\circ, B}$. -/
theorem oneSidedPolar_antitone : Antitone B.oneSidedPolar :=
  fun _ _ hST _ hy x hx ↦ hy x (hST hx)

/-- The one-sided polar of the empty set is `Set.univ`. -/
@[simp, grind =]
theorem oneSidedPolar_empty : B.oneSidedPolar ∅ = univ := by
  ext y
  simp

/-- The one-sided polar of `{0}` is `Set.univ`. -/
@[simp, grind =]
theorem oneSidedPolar_singleton_zero : B.oneSidedPolar {0} = univ := by
  ext y
  simp

/-- The one-sided polar of a union is the intersection of the one-sided polars:
$(S \cup T)^{\circ, B} = S^{\circ, B} \cap T^{\circ, B}$. -/
@[simp, grind =]
theorem oneSidedPolar_union (S T : Set E) :
    B.oneSidedPolar (S ∪ T) = B.oneSidedPolar S ∩ B.oneSidedPolar T := by
  ext y
  simp only [mem_oneSidedPolar, mem_union, or_imp, forall_and, mem_inter_iff]

/-- Adjoining `0` to `S` does not change its one-sided polar:
$(\{0\} \cup S)^{\circ, B} = S^{\circ, B}$. -/
@[simp, grind =]
theorem oneSidedPolar_insert_zero (S : Set E) :
    B.oneSidedPolar (insert 0 S) = B.oneSidedPolar S := by
  rw [← singleton_union, oneSidedPolar_union, oneSidedPolar_singleton_zero, univ_inter]

/-- Taking the convex hull of $S$ leaves its one-sided polar unchanged:
$(\mathrm{conv}(S))^{\circ, B} = S^{\circ, B}$. -/
@[simp, grind =]
theorem oneSidedPolar_convexHull (S : Set E) :
    B.oneSidedPolar (convexHull ℝ S) = B.oneSidedPolar S := by
  refine Subset.antisymm (B.oneSidedPolar_antitone (subset_convexHull ℝ S)) fun y hy ↦ ?_
  have hconv : Convex ℝ {x : E | B x y ≤ 1} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [mem_ofPred_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at hx₁ hx₂ ⊢
    calc a * B x₁ y + b * B x₂ y
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
          (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = 1 := by linarith
  exact convexHull_min (fun x hx ↦ hy x hx) hconv

/-- Under positive scalar dilation $c > 0$, $(c S)^{\circ, B} = c^{-1} S^{\circ, B}$. -/
theorem oneSidedPolar_smul {c : ℝ} (hc : 0 < c) (S : Set E) :
    B.oneSidedPolar (c • S) = c⁻¹ • B.oneSidedPolar S := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv, mem_oneSidedPolar,
    mem_oneSidedPolar]
  constructor
  · intro hy x hx
    simpa [map_smul, LinearMap.smul_apply, smul_eq_mul] using hy (c • x) (smul_mem_smul_set hx)
  · rintro hy _ ⟨x, hx, rfl⟩
    simpa [map_smul, LinearMap.smul_apply, smul_eq_mul] using hy x hx

end AddCommMonoid

section AddCommGroup

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- Mathlib's symmetric (absolute) polar equals the intersection of the one-sided polars of $S$
and $-S$: $B.\mathrm{polar}(S) = S^{\circ, B} \cap (-S)^{\circ, B}$. -/
theorem polar_eq_oneSidedPolar_inter_neg (S : Set E) :
    B.polar S = B.oneSidedPolar S ∩ B.oneSidedPolar (-S) := by
  ext y
  simp only [polar_mem_iff, Real.norm_eq_abs, abs_le, mem_inter_iff, mem_oneSidedPolar, mem_neg]
  constructor
  · intro hy
    refine ⟨fun x hx ↦ (hy x hx).2, fun x hx ↦ ?_⟩
    have h := (hy (-x) hx).1
    simp only [map_neg, LinearMap.neg_apply] at h
    linarith
  · rintro ⟨h1, h2⟩ x hx
    refine ⟨?_, h1 x hx⟩
    have h := h2 (-x) (by simpa using hx)
    simp only [map_neg, LinearMap.neg_apply] at h
    linarith

/-- The one-sided polar $S^{\circ, B}$ coincides with the symmetric polar $B.\mathrm{polar}(S)$ if
and only if $-S$ lies in the bipolar $\{ x \in E \mid \forall y \in S^{\circ, B},\; B(x, y) \le 1
\}$. -/
theorem oneSidedPolar_eq_polar_iff {S : Set E} :
    B.oneSidedPolar S = B.polar S ↔ -S ⊆ B.flip.oneSidedPolar (B.oneSidedPolar S) := by
  rw [polar_eq_oneSidedPolar_inter_neg, left_eq_inter]
  constructor
  · intro h x hx y hy
    simpa [flip_apply] using h hy x hx
  · intro h y hy x hx
    simpa [flip_apply] using h hx y hy

/-- Positive witness on $\mathbb{R}$: for the symmetric interval $[-1, 1]$, the one-sided polar
with respect to multiplication coincides with the symmetric polar. -/
theorem oneSidedPolar_mul_Icc_neg_one_one :
    (LinearMap.mul ℝ ℝ).oneSidedPolar (Icc (-1 : ℝ) 1) =
      (LinearMap.mul ℝ ℝ).polar (Icc (-1 : ℝ) 1) := by
  rw [oneSidedPolar_eq_polar_iff]
  intro x hx y hy
  rw [mem_neg, mem_Icc] at hx
  exact hy x ⟨by linarith, by linarith⟩

/-- Negative witness on $\mathbb{R}$: for the asymmetric interval $[0, 1]$, the one-sided polar
$(-\infty, 1]$ strictly differs from the symmetric polar $[-1, 1]$. -/
theorem oneSidedPolar_mul_Icc_zero_one_ne_polar :
    (LinearMap.mul ℝ ℝ).oneSidedPolar (Icc (0 : ℝ) 1) ≠
      (LinearMap.mul ℝ ℝ).polar (Icc (0 : ℝ) 1) := by
  intro heq
  have hmem : (-2 : ℝ) ∈ (LinearMap.mul ℝ ℝ).oneSidedPolar (Icc (0 : ℝ) 1) := by
    rw [mem_oneSidedPolar]
    intro x hx
    simp only [mul_apply']
    nlinarith [hx.1]
  rw [heq, polar_mem_iff] at hmem
  have h1 := hmem 1 ⟨zero_le_one, le_rfl⟩
  norm_num [mul_apply', Real.norm_eq_abs] at h1

end AddCommGroup

end LinearMap

/-! ### One-sided polar in the continuous dual and the locally convex bipolar theorem -/

namespace StrongDual

section TopologicalVectorSpace

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- The one-sided dual polar $S^\circ = \{ f \in E^* \mid \forall x \in S,\; f(x) \le 1 \}$ of a
subset $S \subseteq E$ in the continuous dual `StrongDual ℝ E`. -/
def oneSidedPolar (S : Set E) : Set (StrongDual ℝ E) :=
  {f : StrongDual ℝ E | ∀ x ∈ S, f x ≤ 1}

/-- Definitional unfolding of `StrongDual.oneSidedPolar`. -/
theorem oneSidedPolar_def (S : Set E) :
    oneSidedPolar S = {f : StrongDual ℝ E | ∀ x ∈ S, f x ≤ 1} := (rfl)

/-- Membership criterion for `StrongDual.oneSidedPolar`: `f ∈ oneSidedPolar S` if and only if
`f x ≤ 1` for all `x ∈ S`. -/
@[simp, grind =]
theorem mem_oneSidedPolar {S : Set E} {f : StrongDual ℝ E} :
    f ∈ oneSidedPolar S ↔ ∀ x ∈ S, f x ≤ 1 :=
  Iff.rfl

/-- Identification of `StrongDual.oneSidedPolar` with `LinearMap.oneSidedPolar` along the flipped
canonical dual pairing `(topDualPairing ℝ E).flip`. -/
theorem oneSidedPolar_eq_flip_topDualPairing (S : Set E) :
    oneSidedPolar S = (topDualPairing ℝ E).flip.oneSidedPolar S := (rfl)

/-- The zero functional belongs to every one-sided dual polar `oneSidedPolar S`. -/
theorem zero_mem_oneSidedPolar (S : Set E) : (0 : StrongDual ℝ E) ∈ oneSidedPolar S :=
  (topDualPairing ℝ E).flip.zero_mem_oneSidedPolar S

/-- The one-sided dual polar $S^\circ \subseteq E^*$ is convex. -/
theorem convex_oneSidedPolar (S : Set E) : Convex ℝ (oneSidedPolar S) :=
  (topDualPairing ℝ E).flip.convex_oneSidedPolar S

/-- One-sided dual polarity reverses inclusion. -/
theorem oneSidedPolar_antitone : Antitone (oneSidedPolar (E := E)) :=
  (topDualPairing ℝ E).flip.oneSidedPolar_antitone

/-- The one-sided dual polar of the empty set is `Set.univ`. -/
@[simp, grind =]
theorem oneSidedPolar_empty : oneSidedPolar (∅ : Set E) = univ :=
  (topDualPairing ℝ E).flip.oneSidedPolar_empty

/-- The one-sided dual polar of `{0}` is `Set.univ`. -/
@[simp, grind =]
theorem oneSidedPolar_singleton_zero : oneSidedPolar ({0} : Set E) = univ :=
  (topDualPairing ℝ E).flip.oneSidedPolar_singleton_zero

/-- The one-sided dual polar of a union is the intersection of the one-sided dual polars:
$(S \cup T)^\circ = S^\circ \cap T^\circ$. -/
@[simp, grind =]
theorem oneSidedPolar_union (S T : Set E) :
    oneSidedPolar (S ∪ T) = oneSidedPolar S ∩ oneSidedPolar T :=
  (topDualPairing ℝ E).flip.oneSidedPolar_union S T

/-- Adjoining `0` to `S` does not change its one-sided dual polar:
$(\{0\} \cup S)^\circ = S^\circ$. -/
@[simp, grind =]
theorem oneSidedPolar_insert_zero (S : Set E) :
    oneSidedPolar (insert (0 : E) S) = oneSidedPolar S :=
  (topDualPairing ℝ E).flip.oneSidedPolar_insert_zero S

/-- Taking the convex hull of `S` leaves its one-sided dual polar unchanged:
$(\mathrm{conv}(S))^\circ = S^\circ$. -/
@[simp, grind =]
theorem oneSidedPolar_convexHull (S : Set E) :
    oneSidedPolar (convexHull ℝ S) = oneSidedPolar S :=
  (topDualPairing ℝ E).flip.oneSidedPolar_convexHull S

/-- Positive dilation rule $(c S)^\circ = c^{-1} S^\circ$ ($c > 0$) in `StrongDual ℝ E`. -/
theorem oneSidedPolar_smul {c : ℝ} (hc : 0 < c) (S : Set E) :
    oneSidedPolar (c • S) = c⁻¹ • oneSidedPolar S :=
  (topDualPairing ℝ E).flip.oneSidedPolar_smul hc S

/-- Replacing $S$ by $\overline{\mathrm{conv}}(\{0\} \cup S)$ leaves its one-sided dual polar
unchanged in any real topological vector space. -/
@[simp, grind =]
theorem oneSidedPolar_closure_convexHull_insert_zero (S : Set E) :
    oneSidedPolar (closure (convexHull ℝ (insert (0 : E) S))) = oneSidedPolar S := by
  refine Subset.antisymm ?_ ?_
  · calc oneSidedPolar (closure (convexHull ℝ (insert (0 : E) S)))
        ⊆ oneSidedPolar (convexHull ℝ (insert (0 : E) S)) :=
          oneSidedPolar_antitone subset_closure
      _ = oneSidedPolar S := by rw [oneSidedPolar_convexHull, oneSidedPolar_insert_zero]
  · intro f hf
    have hf1 : f ∈ oneSidedPolar (convexHull ℝ (insert (0 : E) S)) := by
      rwa [oneSidedPolar_convexHull, oneSidedPolar_insert_zero]
    have hf2 : convexHull ℝ (insert (0 : E) S) ⊆ {x : E | f x ≤ 1} :=
      fun x hx ↦ mem_oneSidedPolar.mp hf1 x hx
    exact fun x hx ↦ closure_minimal hf2 (isClosed_le f.continuous continuous_const) hx

end TopologicalVectorSpace

section SeminormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real seminormed space, the one-sided polar $S^\circ \subseteq E^*$ is closed in the
operator-norm topology. -/
theorem isClosed_oneSidedPolar (S : Set E) : IsClosed (oneSidedPolar S) := by
  have heq : oneSidedPolar S = ⋂ x ∈ S, {f : StrongDual ℝ E | f x ≤ 1} := by
    ext f
    simp
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_le (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const

end SeminormedSpace

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **One-Sided Convex Bipolar Theorem** in a locally convex real topological vector space: for any
subset $S \subseteq E$, $\{ x \in E \mid \forall f \in S^\circ,\; f(x) \le 1 \} =
\overline{\mathrm{conv}}(\{0\} \cup S)$. -/
theorem bipolar_oneSidedPolar (S : Set E) :
    {x : E | ∀ f ∈ oneSidedPolar S, f x ≤ 1} = closure (convexHull ℝ (insert (0 : E) S)) := by
  set C := closure (convexHull ℝ (insert (0 : E) S))
  refine Subset.antisymm (fun x₀ hx₀ ↦ ?_) (fun x hx f hf ↦ ?_)
  · by_contra hx₀C
    obtain ⟨g, u, hgC, hgx₀⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ (insert (0 : E) S)).closure
        isClosed_closure hx₀C
    have h0C : (0 : E) ∈ C := subset_closure (subset_convexHull ℝ _ (mem_insert 0 S))
    have hu_pos : 0 < u := by simpa using hgC 0 h0C
    let f : StrongDual ℝ E := u⁻¹ • g
    have hf_mem : f ∈ oneSidedPolar S := by
      rw [mem_oneSidedPolar]
      intro z hz
      have hzC : z ∈ C := subset_closure (subset_convexHull ℝ _ (mem_insert_of_mem 0 hz))
      have hgz : g z < u := hgC z hzC
      have hfz : f z < 1 := by
        simpa [f, smul_eq_mul, inv_mul_cancel₀ hu_pos.ne'] using
          mul_lt_mul_of_pos_left hgz (inv_pos.mpr hu_pos)
      exact hfz.le
    have hfx₀_gt : 1 < f x₀ := by
      simpa [f, smul_eq_mul, inv_mul_cancel₀ hu_pos.ne'] using
        mul_lt_mul_of_pos_left hgx₀ (inv_pos.mpr hu_pos)
    exact hfx₀_gt.not_ge (hx₀ f hf_mem)
  · rw [← oneSidedPolar_closure_convexHull_insert_zero] at hf
    exact mem_oneSidedPolar.mp hf x hx

end LocallyConvex

end StrongDual

/-! ### One-sided polar in real inner product spaces -/

namespace InnerProductSpace

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The one-sided polar $S^\circ = \{ y \in E \mid \forall x \in S,\; \langle x, y \rangle \le 1
\}$ of a subset $S$ of a real inner product space $E$. -/
def oneSidedPolar (S : Set E) : Set E :=
  {y : E | ∀ x ∈ S, inner ℝ x y ≤ 1}

/-- Definitional unfolding of `InnerProductSpace.oneSidedPolar`. -/
theorem oneSidedPolar_def (S : Set E) :
    oneSidedPolar S = {y : E | ∀ x ∈ S, inner ℝ x y ≤ 1} := (rfl)

/-- Membership criterion for `InnerProductSpace.oneSidedPolar`: `y ∈ oneSidedPolar S` if and only
if `inner ℝ x y ≤ 1` for all `x ∈ S`. -/
@[simp, grind =]
theorem mem_oneSidedPolar {S : Set E} {y : E} :
    y ∈ oneSidedPolar S ↔ ∀ x ∈ S, inner ℝ x y ≤ 1 :=
  Iff.rfl

/-- Identification of `InnerProductSpace.oneSidedPolar` with `LinearMap.oneSidedPolar` along the
real inner-product bilinear form `innerₗ E`. -/
theorem oneSidedPolar_eq_innerₗ (S : Set E) :
    oneSidedPolar S = (innerₗ E).oneSidedPolar S := (rfl)

/-- The origin `0` belongs to every inner-product one-sided polar `oneSidedPolar S`. -/
theorem zero_mem_oneSidedPolar (S : Set E) : (0 : E) ∈ oneSidedPolar S :=
  (innerₗ E).zero_mem_oneSidedPolar S

/-- The one-sided polar $S^\circ \subseteq E$ is convex. -/
theorem convex_oneSidedPolar (S : Set E) : Convex ℝ (oneSidedPolar S) :=
  (innerₗ E).convex_oneSidedPolar S

/-- One-sided polarity in an inner product space reverses inclusion. -/
theorem oneSidedPolar_antitone : Antitone (oneSidedPolar (E := E)) :=
  (innerₗ E).oneSidedPolar_antitone

/-- The inner-product one-sided polar of the empty set is `Set.univ`. -/
@[simp, grind =]
theorem oneSidedPolar_empty : oneSidedPolar (∅ : Set E) = univ :=
  (innerₗ E).oneSidedPolar_empty

/-- The inner-product one-sided polar of `{0}` is `Set.univ`. -/
@[simp, grind =]
theorem oneSidedPolar_singleton_zero : oneSidedPolar ({0} : Set E) = univ :=
  (innerₗ E).oneSidedPolar_singleton_zero

/-- The inner-product one-sided polar of a union is the intersection of the one-sided polars:
$(S \cup T)^\circ = S^\circ \cap T^\circ$. -/
@[simp, grind =]
theorem oneSidedPolar_union (S T : Set E) :
    oneSidedPolar (S ∪ T) = oneSidedPolar S ∩ oneSidedPolar T :=
  (innerₗ E).oneSidedPolar_union S T

/-- Adjoining `0` to `S` does not change its inner-product one-sided polar:
$(\{0\} \cup S)^\circ = S^\circ$. -/
@[simp, grind =]
theorem oneSidedPolar_insert_zero (S : Set E) :
    oneSidedPolar (insert (0 : E) S) = oneSidedPolar S :=
  (innerₗ E).oneSidedPolar_insert_zero S

/-- Taking the convex hull of `S` leaves its inner-product one-sided polar unchanged:
$(\mathrm{conv}(S))^\circ = S^\circ$. -/
@[simp, grind =]
theorem oneSidedPolar_convexHull (S : Set E) :
    oneSidedPolar (convexHull ℝ S) = oneSidedPolar S :=
  (innerₗ E).oneSidedPolar_convexHull S

/-- Positive dilation rule $(c S)^\circ = c^{-1} S^\circ$ ($c > 0$) in a real inner product
space. -/
theorem oneSidedPolar_smul {c : ℝ} (hc : 0 < c) (S : Set E) :
    oneSidedPolar (c • S) = c⁻¹ • oneSidedPolar S :=
  (innerₗ E).oneSidedPolar_smul hc S

/-- The one-sided polar $S^\circ$ in a real inner product space is closed. -/
theorem isClosed_oneSidedPolar (S : Set E) : IsClosed (oneSidedPolar S) := by
  have heq : oneSidedPolar S = ⋂ x ∈ S, {y : E | inner ℝ x y ≤ 1} := by
    ext y
    simp
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Replacing $S$ by $\overline{\mathrm{conv}}(\{0\} \cup S)$ leaves its inner-product one-sided
polar unchanged. -/
@[simp, grind =]
theorem oneSidedPolar_closure_convexHull_insert_zero (S : Set E) :
    oneSidedPolar (closure (convexHull ℝ (insert (0 : E) S))) = oneSidedPolar S := by
  refine Subset.antisymm ?_ ?_
  · calc oneSidedPolar (closure (convexHull ℝ (insert (0 : E) S)))
        ⊆ oneSidedPolar (convexHull ℝ (insert (0 : E) S)) :=
          oneSidedPolar_antitone subset_closure
      _ = oneSidedPolar S := by rw [oneSidedPolar_convexHull, oneSidedPolar_insert_zero]
  · intro y hy
    have hy1 : y ∈ oneSidedPolar (convexHull ℝ (insert (0 : E) S)) := by
      rwa [oneSidedPolar_convexHull, oneSidedPolar_insert_zero]
    have hy2 : convexHull ℝ (insert (0 : E) S) ⊆ {x : E | inner ℝ x y ≤ 1} :=
      fun x hx ↦ mem_oneSidedPolar.mp hy1 x hx
    exact fun x hx ↦
      closure_minimal hy2 (isClosed_le (continuous_id.inner continuous_const) continuous_const) hx

/-- Equivariance of `InnerProductSpace.oneSidedPolar` under linear isometric equivalences:
$(U(S))^\circ = U(S^\circ)$. -/
theorem oneSidedPolar_image_linearIsometryEquiv {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (S : Set E) :
    oneSidedPolar (U '' S) = U '' oneSidedPolar S := by
  ext z
  constructor
  · intro hz
    refine ⟨U.symm z, mem_oneSidedPolar.mpr fun x hx ↦ ?_, U.apply_symm_apply z⟩
    have h := mem_oneSidedPolar.mp hz (U x) (mem_image_of_mem U hx)
    rwa [← U.inner_map_map x (U.symm z), U.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_oneSidedPolar]
    rintro _ ⟨x, hx, rfl⟩
    rw [U.inner_map_map]
    exact mem_oneSidedPolar.mp hy x hx

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every radius $R > 0$ in a real inner product space, the one-sided polar of the closed ball
$\overline{B}(0, R)$ is the closed ball $\overline{B}(0, R^{-1})$. -/
@[simp, grind =]
theorem oneSidedPolar_closedBall {R : ℝ} (hR : 0 < R) :
    oneSidedPolar (Metric.closedBall (0 : E) R) = Metric.closedBall (0 : E) R⁻¹ := by
  ext y
  rw [mem_oneSidedPolar, mem_closedBall_zero_iff]
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · simp [hy0, inv_nonneg.mpr hR.le]
    · have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let x : E := (R * ‖y‖⁻¹) • y
      have hx_mem : x ∈ Metric.closedBall (0 : E) R := by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hR.le (inv_nonneg.mpr hynorm.le)),
          mul_assoc, inv_mul_cancel₀ hynorm.ne', mul_one]
      have hxy := hy x hx_mem
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hxy
      have hcalc : R * ‖y‖⁻¹ * ‖y‖ ^ 2 = R * ‖y‖ := by
        have hnz : ‖y‖ ≠ 0 := hynorm.ne'
        field_simp [hnz]
      rw [hcalc, ← le_inv_mul_iff₀ hR, mul_one] at hxy
      exact hxy
  · intro hy x hx
    rw [mem_closedBall_zero_iff] at hx
    calc inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ R * R⁻¹ := mul_le_mul hx hy (norm_nonneg y) hR.le
      _ = 1 := mul_inv_cancel₀ hR.ne'

/-- **One-Sided Hilbert Bipolar Theorem**: on a complete real inner product space $E$,
$(S^\circ)^\circ = \overline{\mathrm{conv}}(\{0\} \cup S)$ for every subset $S \subseteq E$. -/
theorem oneSidedPolar_oneSidedPolar [CompleteSpace E] (S : Set E) :
    oneSidedPolar (oneSidedPolar S) = closure (convexHull ℝ (insert (0 : E) S)) := by
  rw [← StrongDual.bipolar_oneSidedPolar S]
  ext x
  simp only [mem_oneSidedPolar, mem_ofPred_eq]
  constructor
  · intro hx f hf
    let y : E := (toDual ℝ E).symm f
    have hy : y ∈ oneSidedPolar S := by
      rw [mem_oneSidedPolar]
      intro z hz
      rw [real_inner_comm, toDual_symm_apply]
      exact StrongDual.mem_oneSidedPolar.mp hf z hz
    have hxy := hx y hy
    rwa [toDual_symm_apply] at hxy
  · intro hx y hy
    let f : StrongDual ℝ E := toDual ℝ E y
    have hf : f ∈ StrongDual.oneSidedPolar S := by
      rw [StrongDual.mem_oneSidedPolar]
      intro z hz
      simpa [f, toDual_apply_apply, real_inner_comm] using mem_oneSidedPolar.mp hy z hz
    simpa [f, toDual_apply_apply] using hx f hf

/-- On a complete real inner product space, any closed convex set $S \subseteq E$ containing $0$
satisfies $(S^\circ)^\circ = S$. -/
theorem oneSidedPolar_oneSidedPolar_of_isClosed_of_convex [CompleteSpace E] {S : Set E}
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (h0 : (0 : E) ∈ S) :
    oneSidedPolar (oneSidedPolar S) = S := by
  rw [oneSidedPolar_oneSidedPolar, insert_eq_of_mem h0, hS_conv.convexHull_eq, hS_cl.closure_eq]

end Normed

end InnerProductSpace

/-! ### Polar convex bodies, gauge–support duality, and intersection–hull polarity -/

namespace ConvexBody

section PolarBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma oneSidedPolar_subset_closedBall_of_zero_mem_interior {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ r > 0, InnerProductSpace.oneSidedPolar (K : Set E) ⊆ Metric.closedBall (0 : E) r⁻¹ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have hsub : Metric.closedBall (0 : E) (ε / 2) ⊆ (K : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  calc InnerProductSpace.oneSidedPolar (K : Set E)
      ⊆ InnerProductSpace.oneSidedPolar (Metric.closedBall (0 : E) (ε / 2)) :=
        InnerProductSpace.oneSidedPolar_antitone hsub
    _ = Metric.closedBall (0 : E) (ε / 2)⁻¹ :=
        InnerProductSpace.oneSidedPolar_closedBall (half_pos hε)

/-- For a convex body $K \subseteq E$ containing $0$ in its interior, the one-sided polar $K^\circ$
is compact (since $0 \in \mathrm{int}(K)$ forces $E$ to be finite-dimensional and $K^\circ$ to be
closed and bounded). -/
theorem isCompact_oneSidedPolar (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    IsCompact (InnerProductSpace.oneSidedPolar (K : Set E)) := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  obtain ⟨r, -, hsub⟩ := oneSidedPolar_subset_closedBall_of_zero_mem_interior hK
  exact (isCompact_closedBall (0 : E) r⁻¹).of_isClosed_subset
    (InnerProductSpace.isClosed_oneSidedPolar _) hsub

/-- The polar convex body $K^\circ$ of a convex body $K \subseteq E$ satisfying
$0 \in \mathrm{int}(K)$. -/
def polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) : ConvexBody E where
  carrier := InnerProductSpace.oneSidedPolar (K : Set E)
  convex' := InnerProductSpace.convex_oneSidedPolar (K : Set E)
  isCompact' := K.isCompact_oneSidedPolar hK
  nonempty' := ⟨0, InnerProductSpace.zero_mem_oneSidedPolar (K : Set E)⟩

/-- Definitional unfolding of `ConvexBody.polarBody`. -/
theorem polarBody_def (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    K.polarBody hK = ⟨InnerProductSpace.oneSidedPolar (K : Set E),
      InnerProductSpace.convex_oneSidedPolar (K : Set E), K.isCompact_oneSidedPolar hK,
      ⟨0, InnerProductSpace.zero_mem_oneSidedPolar (K : Set E)⟩⟩ := (rfl)

/-- The underlying set of `K.polarBody hK` is `InnerProductSpace.oneSidedPolar (K : Set E)`. -/
@[simp, grind =]
theorem coe_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK : Set E) = InnerProductSpace.oneSidedPolar (K : Set E) := (rfl)

/-- Membership criterion for `ConvexBody.polarBody`: `y ∈ K.polarBody hK` if and only if
`inner ℝ x y ≤ 1` for all `x ∈ K`. -/
@[simp, grind =]
theorem mem_polarBody {K : ConvexBody E} {hK : (0 : E) ∈ interior (K : Set E)} {y : E} :
    y ∈ K.polarBody hK ↔ ∀ x ∈ K, inner ℝ x y ≤ 1 :=
  InnerProductSpace.mem_oneSidedPolar

/-- The origin `0` belongs to the polar body `K.polarBody hK`. -/
theorem zero_mem_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ K.polarBody hK :=
  mem_polarBody.mpr fun _ _ ↦ by simp

/-- The polar body $K^\circ$ of a convex body $K$ with $0 \in \mathrm{int}(K)$ also contains $0$ in
its interior. -/
theorem zero_mem_interior_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (K.polarBody hK : Set E) := by
  obtain ⟨R, hR_pos, hK_sub⟩ := K.isBounded.exists_pos_norm_le
  have hK_ball : (K : Set E) ⊆ Metric.closedBall (0 : E) R :=
    fun x hx ↦ mem_closedBall_zero_iff.mpr (hK_sub x hx)
  have hball_polar : Metric.closedBall (0 : E) R⁻¹ ⊆ (K.polarBody hK : Set E) := by
    rw [coe_polarBody, ← InnerProductSpace.oneSidedPolar_closedBall hR_pos]
    exact InnerProductSpace.oneSidedPolar_antitone hK_ball
  exact interior_mono hball_polar
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hR_pos)))

/-- Set-level involutivity $(K^\circ)^\circ = K$ for any convex body $K$ with
$0 \in \mathrm{int}(K)$. -/
theorem oneSidedPolar_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    InnerProductSpace.oneSidedPolar (K.polarBody hK : Set E) = (K : Set E) := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  rw [coe_polarBody]
  exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex K.isClosed K.convex
    (interior_subset hK)

/-- Bundled involutivity $(K^\circ)^\circ = K$ on origin-interior convex bodies. -/
@[simp, grind =]
theorem polarBody_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK).polarBody (K.zero_mem_interior_polarBody hK) = K := by
  apply ConvexBody.ext
  rw [coe_polarBody, K.oneSidedPolar_polarBody hK]

/-- Polarity is an order-reversing equivalence on origin-interior convex bodies:
$K^\circ \le L^\circ \iff L \le K$. -/
@[simp, grind =]
theorem polarBody_le_polarBody_iff {K L : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) :
    K.polarBody hK ≤ L.polarBody hL ↔ L ≤ K := by
  constructor
  · intro h
    have h' : InnerProductSpace.oneSidedPolar (L.polarBody hL : Set E) ⊆
        InnerProductSpace.oneSidedPolar (K.polarBody hK : Set E) :=
      InnerProductSpace.oneSidedPolar_antitone h
    rwa [L.oneSidedPolar_polarBody hL, K.oneSidedPolar_polarBody hK] at h'
  · intro h
    rw [← SetLike.coe_subset_coe, coe_polarBody, coe_polarBody]
    exact InnerProductSpace.oneSidedPolar_antitone h

/-- Applying a linear isometric equivalence preserves $0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (K.map U.toContinuousLinearEquiv.toContinuousLinearMap : Set E) := by
  rw [coe_map]
  change (0 : E) ∈ interior (U.toHomeomorph '' (K : Set E))
  rw [← U.toHomeomorph.image_interior]
  exact ⟨0, hK, map_zero U⟩

/-- Equivariance of `ConvexBody.polarBody` under linear isometric equivalences:
$(U(K))^\circ = U(K^\circ)$. -/
theorem polarBody_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).polarBody
        (zero_mem_interior_map_linearIsometryEquiv U hK) =
      (K.polarBody hK).map U.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ConvexBody.ext
  rw [coe_polarBody, coe_map, coe_map, coe_polarBody]
  exact InnerProductSpace.oneSidedPolar_image_linearIsometryEquiv U (K : Set E)

section FiniteDimensionalClosedBall

variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, every positive-radius closed ball
`ConvexBody.closedBall 0 hR.le` contains `0` in its interior. -/
theorem zero_mem_interior_closedBall {R : ℝ} (hR : 0 < R) :
    (0 : E) ∈ interior (closedBall (0 : E) _ hR.le : Set E) := by
  rw [coe_closedBall]
  exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hR)

/-- The polar body of $\overline{B}(0, R)$ ($R > 0$) is $\overline{B}(0, R^{-1})$. -/
@[simp, grind =]
theorem polarBody_closedBall {R : ℝ} (hR : 0 < R) :
    (closedBall (0 : E) _ hR.le).polarBody (zero_mem_interior_closedBall hR) =
      closedBall (0 : E) _ (inv_nonneg.mpr hR.le) := by
  apply ConvexBody.ext
  rw [coe_polarBody, coe_closedBall, coe_closedBall, InnerProductSpace.oneSidedPolar_closedBall hR]

end FiniteDimensionalClosedBall

/-! ### Minkowski gauge–support identities -/

/-- **Minkowski Gauge–Support Identity**: for any convex body $K \subseteq E$ with
$0 \in \mathrm{int}(K)$, the Minkowski gauge of its polar body $K^\circ$ equals the inner support
function of $K$: $\gamma_{K^\circ}(x) = H_K(x)$. -/
theorem gauge_polarBody_eq_innerSupportFun (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) (x : E) :
    gauge (K.polarBody hK : Set E) x = K.innerSupportFun x := by
  have hHK_nonneg : 0 ≤ K.innerSupportFun x := by
    simpa using K.inner_le_innerSupportFun x (interior_subset hK)
  refine eq_of_nonneg_of_forall_pos_le_iff (gauge_nonneg x) hHK_nonneg fun t ht ↦ ?_
  rw [ConvexBody.gauge_le_iff_mem_smul (K.zero_mem_interior_polarBody hK) ht,
    mem_smul_set_iff_inv_smul_mem₀ ht.ne', coe_polarBody, InnerProductSpace.mem_oneSidedPolar,
    K.innerSupportFun_le_iff]
  refine forall₂_congr fun z _ ↦ ?_
  rw [real_inner_smul_right, inv_mul_le_iff₀ ht, mul_one]

/-- **Dual Minkowski Gauge–Support Identity**: for any convex body $K \subseteq E$ with
$0 \in \mathrm{int}(K)$, the Minkowski gauge of $K$ equals the inner support function of its polar
body $K^\circ$: $\gamma_K(x) = H_{K^\circ}(x)$. -/
theorem gauge_eq_innerSupportFun_polarBody (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) (x : E) :
    gauge (K : Set E) x = (K.polarBody hK).innerSupportFun x := by
  have h := gauge_polarBody_eq_innerSupportFun (K.polarBody hK)
    (K.zero_mem_interior_polarBody hK) x
  rwa [K.polarBody_polarBody hK] at h

/-! ### Polar of intersections of origin-interior convex bodies -/

/-- If two convex bodies $K, L \subseteq E$ both contain $0$ in their interior, then $0$ lies in
the interior of $K \cap L$. -/
theorem zero_mem_interior_inter {K L : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) :
    (0 : E) ∈ interior ((K : Set E) ∩ (L : Set E)) := by
  rw [interior_inter]
  exact ⟨hK, hL⟩

/-- The intersection $K \cap L$ of two convex bodies containing $0$ in their interior, bundled as a
convex body. -/
def interOfZeroMemInterior (K L : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) : ConvexBody E where
  carrier := (K : Set E) ∩ (L : Set E)
  convex' := K.convex.inter L.convex
  isCompact' := K.isCompact.inter_right L.isClosed
  nonempty' := ⟨0, interior_subset hK, interior_subset hL⟩

/-- Definitional unfolding of `ConvexBody.interOfZeroMemInterior`. -/
theorem interOfZeroMemInterior_def (K L : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) :
    K.interOfZeroMemInterior L hK hL = ⟨(K : Set E) ∩ (L : Set E), K.convex.inter L.convex,
      K.isCompact.inter_right L.isClosed, ⟨0, interior_subset hK, interior_subset hL⟩⟩ := (rfl)

/-- The underlying set of `K.interOfZeroMemInterior L hK hL` is `(K : Set E) ∩ (L : Set E)`. -/
@[simp, grind =]
theorem coe_interOfZeroMemInterior (K L : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) :
    (K.interOfZeroMemInterior L hK hL : Set E) = (K : Set E) ∩ (L : Set E) := (rfl)

/-- Membership criterion for `ConvexBody.interOfZeroMemInterior`: `x` belongs to
`K.interOfZeroMemInterior L hK hL` if and only if `x ∈ K` and `x ∈ L`. -/
@[simp, grind =]
theorem mem_interOfZeroMemInterior {K L : ConvexBody E} {hK : (0 : E) ∈ interior (K : Set E)}
    {hL : (0 : E) ∈ interior (L : Set E)} {x : E} :
    x ∈ K.interOfZeroMemInterior L hK hL ↔ x ∈ K ∧ x ∈ L :=
  Iff.rfl

/-- `0` lies in the interior of `K.interOfZeroMemInterior L hK hL`. -/
theorem zero_mem_interior_interOfZeroMemInterior {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    (0 : E) ∈ interior (K.interOfZeroMemInterior L hK hL : Set E) := by
  rw [coe_interOfZeroMemInterior]
  exact zero_mem_interior_inter hK hL

/-- Compactness of the convex hull $\mathrm{conv}(K^\circ \cup L^\circ)$ for origin-interior convex
bodies $K, L \subseteq E$. -/
theorem isCompact_convexHull_polarBody_union (K L : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    IsCompact (convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E))) := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  exact IsCompact.convexHull ((K.polarBody hK).isCompact.union (L.polarBody hL).isCompact)

/-- **Polar of an Intersection**: for convex bodies $K, L \subseteq E$ satisfying
$0 \in \mathrm{int}(K)$ and $0 \in \mathrm{int}(L)$,
$(K \cap L)^\circ = \mathrm{conv}(K^\circ \cup L^\circ)$. -/
theorem _root_.InnerProductSpace.oneSidedPolar_inter_coe {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    InnerProductSpace.oneSidedPolar ((K : Set E) ∩ (L : Set E)) =
      convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E)) := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  set M : Set E := convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E))
  have hM_cpt : IsCompact M := K.isCompact_convexHull_polarBody_union L hK hL
  have h0M : (0 : E) ∈ M :=
    subset_convexHull ℝ _ (Or.inl (K.zero_mem_polarBody hK))
  have hM_polar : InnerProductSpace.oneSidedPolar M = (K : Set E) ∩ (L : Set E) := by
    rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.oneSidedPolar_union,
      K.oneSidedPolar_polarBody hK, L.oneSidedPolar_polarBody hL]
  rw [← hM_polar]
  exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hM_cpt.isClosed
    (convex_convexHull ℝ _) h0M

/-- The convex hull $\mathrm{conv}(K^\circ \cup L^\circ)$ bundled as a convex body in $E$. -/
def polarUnionHullBody (K L : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) : ConvexBody E where
  carrier := convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E))
  convex' := convex_convexHull ℝ _
  isCompact' := K.isCompact_convexHull_polarBody_union L hK hL
  nonempty' := ⟨0, subset_convexHull ℝ _ (Or.inl (K.zero_mem_polarBody hK))⟩

/-- Definitional unfolding of `ConvexBody.polarUnionHullBody`. -/
theorem polarUnionHullBody_def (K L : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) :
    K.polarUnionHullBody L hK hL =
      ⟨convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E)),
        convex_convexHull ℝ _, K.isCompact_convexHull_polarBody_union L hK hL,
        ⟨0, subset_convexHull ℝ _ (Or.inl (K.zero_mem_polarBody hK))⟩⟩ := (rfl)

/-- The underlying set of `K.polarUnionHullBody L hK hL` is
`convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E))`. -/
@[simp, grind =]
theorem coe_polarUnionHullBody (K L : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) :
    (K.polarUnionHullBody L hK hL : Set E) =
      convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E)) := (rfl)

/-- Membership criterion for `ConvexBody.polarUnionHullBody`: `y` belongs to
`K.polarUnionHullBody L hK hL` if and only if
`y ∈ convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E))`. -/
@[simp, grind =]
theorem mem_polarUnionHullBody {K L : ConvexBody E} {hK : (0 : E) ∈ interior (K : Set E)}
    {hL : (0 : E) ∈ interior (L : Set E)} {y : E} :
    y ∈ K.polarUnionHullBody L hK hL ↔
      y ∈ convexHull ℝ ((K.polarBody hK : Set E) ∪ (L.polarBody hL : Set E)) :=
  Iff.rfl

/-- Bundled form of `(K ∩ L)° = conv(K° ∪ L°)` for origin-interior convex bodies. -/
@[simp, grind =]
theorem polarBody_interOfZeroMemInterior (K L : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    (K.interOfZeroMemInterior L hK hL).polarBody
        (zero_mem_interior_interOfZeroMemInterior hK hL) =
      K.polarUnionHullBody L hK hL := by
  apply ConvexBody.ext
  rw [coe_polarBody, coe_interOfZeroMemInterior, coe_polarUnionHullBody,
    InnerProductSpace.oneSidedPolar_inter_coe hK hL]

end PolarBody

end ConvexBody
