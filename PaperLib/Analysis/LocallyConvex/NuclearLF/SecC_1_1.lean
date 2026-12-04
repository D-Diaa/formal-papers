module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Lemmas
public import PaperLib.Analysis.LocallyConvex.Bornological

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Basic Convex, Balanced, Absorbing, and Locally Convex Hulls

Foundational theory of convex sets, balanced (circled) sets, absolutely convex (convex circled)
sets, absorbing (radial) sets, their algebraic and closed hulls, locally convex neighborhood bases
over $\mathbb{R}$ and $\mathbb{C}$, and the hyperbola counterexample showing that taking the
closure and taking the balanced hull do not commute.

## Main declarations

### Convexity and convex hulls over $\mathbb{R}$ and $\mathbb{C}$
- `convexHull_RCLike_eq_real`: over `[RCLike 𝕜]`, `convexHull 𝕜 s = convexHull ℝ s`.
- `mem_convexHull_iff_exists_finset_sum`, `mem_convexHull_RCLike_iff_exists_finset_sum`:
  description of the convex hull as finite nonnegative real linear combinations summing to `1`.
- `closedConvexHull_RCLike_eq_real`: over `[RCLike 𝕜]`,
  `closedConvexHull 𝕜 s = closedConvexHull ℝ s`.
- `convexHull_closure_subset_closure_convexHull`:
  `convexHull 𝕜 (closure s) ⊆ closure (convexHull 𝕜 s)`.

### Balanced (circled) sets and closed balanced hulls
- `balancedHull_eq_self`, `Balanced.balancedHull_eq`, `balancedHull_empty`, `balancedHull_univ`,
  `balancedHull_eq_empty`, `balancedHull_nonempty_iff`, `zero_mem_balancedHull`,
  `balancedHull_singleton`, `Balanced.linear_image`, `Balanced.linear_preimage`,
  `LinearMap.image_balancedHull`, `balancedHull_smul`: algebraic API for balanced hulls.
- `unitCircle_rotation_invariant_not_balanced`: separation witness distinguishing rotation
  invariance ($\|\lambda\| = 1$) from balancedness ($\|\lambda\| \le 1$) in $\mathbb{C}$.
- `closedBalancedHull`: closure operator yielding the smallest closed balanced superset, with
  `closedBalancedHull_eq_closure_balancedHull`, `balancedHull_closure_subset_closure_balancedHull`,
  and `closure_balancedHull_closure_eq`.

### Absolutely convex (convex circled) sets and hulls
- `AbsConvex.zero_mem`, `AbsConvex.neg`, `AbsConvex.add`, `AbsConvex.sub`, `AbsConvex.smul`,
  `AbsConvex.linear_image`, `AbsConvex.linear_preimage`, `AbsConvex.interior`,
  `LinearMap.image_absConvexHull`, `absConvexHull_smul`, `absConvexHull_singleton`.
- `AbsConvex.sum_mem_of_zero_mem_of_sum_norm_le_one`, `AbsConvex.sum_mem_of_sum_norm_le_one`,
  `absConvex_iff_forall_norm_add_le_one`, `absConvexHull_eq_self_iff_forall_norm_add_le_one`,
  `absConvex_iff_forall_finset_sum_norm_le_one`: two-element and finite $\ell^1$-combination
  criteria for absolute convexity.
- `mem_absConvexHull_of_sum_norm_le_one`, `mem_absConvexHull_iff_exists_finset_sum`,
  `mem_absConvexHull_iff_exists_finset_sum_of_nonempty`: direct $\ell^1$-combination
  characterizations of `absConvexHull`.
- `absConvexHull_eq_convexHull_real_balancedHull`,
  `absConvexHull_closure_subset_closure_absConvexHull`,
  `closedAbsConvexHull_eq_closedConvexHull_balancedHull`,
  `closedAbsConvexHull_eq_closedConvexHull_closedBalancedHull`,
  `closedAbsConvexHull_eq_closure_convexHull_balancedHull`,
  `closedAbsConvexHull_eq_closure_convexHull_real_balancedHull`.

### Absorbing sets and locally convex neighborhood bases
- `absorbent_iff_exists_pos_smul_mem`: $\varepsilon$-scaling characterization of absorbing sets.
- `Absorbent.balancedCore`, `Absorbent.balancedHull`, `Absorbent.convexHull`,
  `Absorbent.absConvexHull`, `Absorbent.inter`, `Absorbent.smul_of_ne_zero`,
  `Absorbent.linear_preimage`, `Absorbent.linear_image_of_surjective`.
- `LocallyConvexSpace.to_real`, `locallyConvexSpace_RCLike_iff_real`,
  `nhds_hasBasis_absConvex_absorbent`, `nhds_hasBasis_absConvex_closed_absorbent`,
  `nhds_hasBasis_absConvex_open_absorbent`, `nhds_hasBasis_vadd_absConvex`,
  `nhds_hasBasis_vadd_absConvex_absorbent`, `nhds_hasBasis_vadd_absConvex_closed`,
  `nhds_hasBasis_vadd_absConvex_open`, `locallyConvexSpace_tfae`.

### Counterexamples and concrete examples
- `hyperbolaSet`, `isClosed_hyperbolaSet`, `closure_hyperbolaSet`, `balancedHull_hyperbolaSet`,
  `closure_balancedHull_hyperbolaSet`, `closedBalancedHull_hyperbolaSet`,
  `balancedHull_closure_ne_closure_balancedHull_hyperbolaSet`: the hyperbola $\{xy = 1\}$ in
  $\mathbb{R}^2$ demonstrating $\mathrm{ch}(\overline{A}) \neq \overline{\mathrm{ch}(A)}$.
- `complexHyperbolaSet`, `isClosed_complexHyperbolaSet`, `balancedHull_complexHyperbolaSet`,
  `closure_balancedHull_complexHyperbolaSet`,
  `balancedHull_closure_ne_closure_balancedHull_complexHyperbolaSet`: complex analogue in
  $\mathbb{C}^2$.
- `locallyConvexSpace_complex_euclideanSpace_two`, `absConvex_closedBall_complex_euclideanSpace`,
  `locallyConvexSpace_complex_seqSpace`: concrete finite- and infinite-dimensional complex locally
  convex space examples.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder Pointwise

/-! ### Convexity and convex hulls over `ℝ` and `ℂ` -/

section ConvexRCLike

variable {𝕜 E : Type*}

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the $\mathbb{K}$-convex hull coincides with
the $\mathbb{R}$-convex hull. -/
theorem convexHull_RCLike_eq_real [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] (s : Set E) : convexHull 𝕜 s = convexHull ℝ s :=
  le_antisymm
    (convexHull_min (subset_convexHull ℝ s)
      (convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ s)))
    (convexHull_min (subset_convexHull 𝕜 s)
      (convex_RCLike_iff_convex_real.mp (convex_convexHull 𝕜 s)))

/-- A point belongs to the real convex hull of `s` if and only if it is a finite convex combination
of elements of `s` indexed by a finite subset of `E`. -/
theorem mem_convexHull_iff_exists_finset_sum [AddCommGroup E] [Module ℝ E] {s : Set E} {x : E} :
    x ∈ convexHull ℝ s ↔
      ∃ (t : Finset E) (w : E → ℝ),
        (t : Set E) ⊆ s ∧ (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = x := by
  constructor
  · intro hx
    rw [convexHull_eq_union_convexHull_finite_subsets] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    rw [Finset.convexHull_eq] at hxt
    obtain ⟨w, hw0, hw1, hcm⟩ := hxt
    refine ⟨t, w, ht, hw0, hw1, ?_⟩
    simpa [Finset.centerMass_eq_of_sum_1 t id hw1] using hcm
  · rintro ⟨t, w, ht, hw0, hw1, rfl⟩
    have hcm : t.centerMass w id = ∑ y ∈ t, w y • y := Finset.centerMass_eq_of_sum_1 t id hw1
    rw [← hcm]
    exact t.centerMass_mem_convexHull hw0 (hw1.symm ▸ zero_lt_one) fun y hy ↦ ht hy

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a point belongs to `convexHull 𝕜 s` if and
only if it is a finite real convex combination of elements of `s`. -/
theorem mem_convexHull_RCLike_iff_exists_finset_sum [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E} {x : E} :
    x ∈ convexHull 𝕜 s ↔
      ∃ (t : Finset E) (w : E → ℝ),
        (t : Set E) ⊆ s ∧ (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = x := by
  rw [convexHull_RCLike_eq_real, mem_convexHull_iff_exists_finset_sum]

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the closed $\mathbb{K}$-convex hull coincides
with the closed $\mathbb{R}$-convex hull. -/
theorem closedConvexHull_RCLike_eq_real [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] (s : Set E) :
    closedConvexHull 𝕜 s = closedConvexHull ℝ s :=
  le_antisymm
    (closedConvexHull_min subset_closedConvexHull
      (convex_RCLike_iff_convex_real.mpr convex_closedConvexHull) isClosed_closedConvexHull)
    (closedConvexHull_min subset_closedConvexHull
      (convex_RCLike_iff_convex_real.mp convex_closedConvexHull) isClosed_closedConvexHull)

/-- In a topological vector space, the convex hull of the closure of a set is contained in the
closure of its convex hull. -/
theorem convexHull_closure_subset_closure_convexHull [Field 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] (s : Set E) :
    convexHull 𝕜 (closure s) ⊆ closure (convexHull 𝕜 s) :=
  convexHull_min (closure_mono (subset_convexHull 𝕜 s)) (convex_convexHull 𝕜 s).closure

end ConvexRCLike

/-! ### Balanced (circled) sets, hulls, and closed balanced hulls -/

section BalancedAPI

variable {𝕜 E F : Type*}

section SeminormedRingSMul

variable [SeminormedRing 𝕜] [SMul 𝕜 E] {s t : Set E}

/-- A set equals its own balanced hull if and only if it is balanced. -/
theorem balancedHull_eq_self : balancedHull 𝕜 s = s ↔ Balanced 𝕜 s :=
  (balancedHull 𝕜).isClosed_iff.symm

/-- A balanced set equals its own balanced hull. -/
theorem Balanced.balancedHull_eq (hs : Balanced 𝕜 s) : balancedHull 𝕜 s = s :=
  balancedHull_eq_self.mpr hs

/-- The balanced hull of the empty set is empty. -/
theorem balancedHull_empty : balancedHull 𝕜 (∅ : Set E) = ∅ :=
  balanced_empty.balancedHull_eq

/-- The balanced hull of `univ` is `univ`. -/
theorem balancedHull_univ : balancedHull 𝕜 (univ : Set E) = univ :=
  balanced_univ.balancedHull_eq

/-- The balanced hull of a set is empty if and only if the set is empty. -/
theorem balancedHull_eq_empty : balancedHull 𝕜 s = ∅ ↔ s = ∅ := by
  constructor
  · intro h
    rw [← subset_empty_iff, ← h]
    exact subset_balancedHull 𝕜
  · rintro rfl
    exact balancedHull_empty

/-- The balanced hull of a set is nonempty if and only if the set is nonempty. -/
theorem balancedHull_nonempty_iff : (balancedHull 𝕜 s).Nonempty ↔ s.Nonempty := by
  rw [nonempty_iff_ne_empty, nonempty_iff_ne_empty, Ne, Ne]
  exact not_congr balancedHull_eq_empty

end SeminormedRingSMul

section SeminormedRingModule

variable [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The balanced hull of any nonempty set contains `0`. -/
theorem zero_mem_balancedHull {s : Set E} (hs : s.Nonempty) : (0 : E) ∈ balancedHull 𝕜 s :=
  (balancedHull.balanced s).zero_mem (balancedHull_nonempty_iff.mpr hs)

/-- The balanced hull of a singleton `{x}` consists of all scalar multiples `a • x` with
`‖a‖ ≤ 1`. -/
theorem balancedHull_singleton [NormOneClass 𝕜] (x : E) :
    balancedHull 𝕜 ({x} : Set E) = {y : E | ∃ a : 𝕜, ‖a‖ ≤ 1 ∧ a • x = y} := by
  ext y
  simp [mem_balancedHull_iff, eq_comm]

/-- The image of a balanced set under a linear map is balanced. -/
theorem Balanced.linear_image (f : E →ₗ[𝕜] F) {s : Set E} (hs : Balanced 𝕜 s) :
    Balanced 𝕜 (f '' s) := by
  intro a ha
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨a • x, hs.smul_mem ha hx, map_smul f a x⟩

/-- The preimage of a balanced set under a linear map is balanced. -/
theorem Balanced.linear_preimage (f : E →ₗ[𝕜] F) {t : Set F} (ht : Balanced 𝕜 t) :
    Balanced 𝕜 (f ⁻¹' t) :=
  ht.mulActionHom_preimage f.toMulActionHom

/-- Linear maps commute with taking balanced hulls. -/
theorem LinearMap.image_balancedHull (f : E →ₗ[𝕜] F) (s : Set E) :
    f '' balancedHull 𝕜 s = balancedHull 𝕜 (f '' s) :=
  Subset.antisymm
    (image_subset_iff.mpr <|
      ((balancedHull.balanced (f '' s)).linear_preimage f).balancedHull_subset_of_subset
        (image_subset_iff.mp (subset_balancedHull 𝕜)))
    (((balancedHull.balanced s).linear_image f).balancedHull_subset_of_subset
      (image_mono (subset_balancedHull 𝕜)))

end SeminormedRingModule

/-- Scaling commutes with taking balanced hulls over a commutative seminormed ring. -/
theorem balancedHull_smul [SeminormedCommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (a : 𝕜) (s : Set E) : balancedHull 𝕜 (a • s) = a • balancedHull 𝕜 s :=
  (LinearMap.lsmul 𝕜 E a).image_balancedHull s |>.symm

/-- The unit circle in $\mathbb{C}$ is invariant under multiplication by unit-modulus scalars
(rotations), but is not balanced (circled). -/
theorem unitCircle_rotation_invariant_not_balanced :
    (∀ c : ℂ, ‖c‖ = 1 → c • Metric.sphere (0 : ℂ) 1 ⊆ Metric.sphere (0 : ℂ) 1) ∧
      ¬ Balanced ℂ (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨fun c hc ↦ ?_, fun hbal ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Metric.mem_sphere, dist_zero_right] at hz ⊢
    rw [smul_eq_mul, norm_mul, hc, hz, one_mul]
  · have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have h0 : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa using hbal.smul_mem (a := (0 : ℂ)) (by simp) h1
    simp at h0

section ClosedBalancedHull

variable (𝕜 : Type*) [SeminormedRing 𝕜] [SMul 𝕜 E] [TopologicalSpace E]

/-- The closed balanced (circled) hull of a set `s` is the smallest closed balanced subset
containing `s`. -/
@[simps! isClosed]
def closedBalancedHull : ClosureOperator (Set E) :=
  .ofCompletePred (fun s ↦ Balanced 𝕜 s ∧ IsClosed s) fun _ h ↦
    ⟨.sInter fun s hs ↦ (h s hs).1, isClosed_sInter fun s hs ↦ (h s hs).2⟩

variable {𝕜} {s t : Set E}

/-- The closed balanced hull of any set is balanced. -/
theorem balanced_closedBalancedHull : Balanced 𝕜 (closedBalancedHull 𝕜 s) :=
  ((closedBalancedHull 𝕜).isClosed_closure s).1

/-- The closed balanced hull of any set is closed. -/
theorem isClosed_closedBalancedHull : IsClosed (closedBalancedHull 𝕜 s) :=
  ((closedBalancedHull 𝕜).isClosed_closure s).2

/-- Every set is contained in its closed balanced hull. -/
theorem subset_closedBalancedHull : s ⊆ closedBalancedHull 𝕜 s :=
  (closedBalancedHull 𝕜).le_closure s

/-- The closure of a set is contained in its closed balanced hull. -/
theorem closure_subset_closedBalancedHull : closure s ⊆ closedBalancedHull 𝕜 s :=
  closure_minimal subset_closedBalancedHull isClosed_closedBalancedHull

/-- The closed balanced hull of `s` is contained in every closed balanced superset of `s`. -/
theorem closedBalancedHull_min (hst : s ⊆ t) (hbal : Balanced 𝕜 t) (hclosed : IsClosed t) :
    closedBalancedHull 𝕜 s ⊆ t :=
  (closedBalancedHull 𝕜).closure_min hst ⟨hbal, hclosed⟩

/-- The balanced hull is contained in the closed balanced hull. -/
theorem balancedHull_subset_closedBalancedHull : balancedHull 𝕜 s ⊆ closedBalancedHull 𝕜 s :=
  balanced_closedBalancedHull.balancedHull_subset_of_subset subset_closedBalancedHull

/-- Monotonicity of the closed balanced hull. -/
@[mono, gcongr]
theorem closedBalancedHull_mono (hst : s ⊆ t) :
    closedBalancedHull 𝕜 s ⊆ closedBalancedHull 𝕜 t :=
  (closedBalancedHull 𝕜).monotone hst

/-- A set equals its closed balanced hull if and only if it is both balanced and closed. -/
theorem closedBalancedHull_eq_self : closedBalancedHull 𝕜 s = s ↔ Balanced 𝕜 s ∧ IsClosed s :=
  (closedBalancedHull 𝕜).isClosed_iff.symm

/-- The closed balanced hull of the empty set is empty. -/
@[simp]
theorem closedBalancedHull_empty : closedBalancedHull 𝕜 (∅ : Set E) = ∅ :=
  closedBalancedHull_eq_self.mpr ⟨balanced_empty, isClosed_empty⟩

/-- The closed balanced hull of `univ` is `univ`. -/
@[simp]
theorem closedBalancedHull_univ : closedBalancedHull 𝕜 (univ : Set E) = univ :=
  closedBalancedHull_eq_self.mpr ⟨balanced_univ, isClosed_univ⟩

/-- Taking the closure of a set does not change its closed balanced hull. -/
@[simp]
theorem closedBalancedHull_closure_eq_closedBalancedHull :
    closedBalancedHull 𝕜 (closure s) = closedBalancedHull 𝕜 s :=
  Subset.antisymm
    (closedBalancedHull_min closure_subset_closedBalancedHull
      balanced_closedBalancedHull isClosed_closedBalancedHull)
    (closedBalancedHull_mono subset_closure)

/-- When scalar multiplication by constants is continuous, the closed balanced hull equals the
closure of the balanced hull. -/
theorem closedBalancedHull_eq_closure_balancedHull [ContinuousConstSMul 𝕜 E] :
    closedBalancedHull 𝕜 s = closure (balancedHull 𝕜 s) :=
  Subset.antisymm
    (closedBalancedHull_min ((subset_balancedHull 𝕜).trans subset_closure)
      (balancedHull.balanced s).closure isClosed_closure)
    (closure_minimal balancedHull_subset_closedBalancedHull isClosed_closedBalancedHull)

/-- When scalar multiplication by constants is continuous, the balanced hull of the closure is
contained in the closure of the balanced hull. -/
theorem balancedHull_closure_subset_closure_balancedHull [ContinuousConstSMul 𝕜 E] :
    balancedHull 𝕜 (closure s) ⊆ closure (balancedHull 𝕜 s) :=
  (balancedHull.balanced s).closure.balancedHull_subset_of_subset
    (closure_mono (subset_balancedHull 𝕜))

/-- When scalar multiplication by constants is continuous, the closure of the balanced hull of the
closure equals the closure of the balanced hull. -/
theorem closure_balancedHull_closure_eq [ContinuousConstSMul 𝕜 E] :
    closure (balancedHull 𝕜 (closure s)) = closure (balancedHull 𝕜 s) := by
  rw [← closedBalancedHull_eq_closure_balancedHull, ← closedBalancedHull_eq_closure_balancedHull,
    closedBalancedHull_closure_eq_closedBalancedHull]

end ClosedBalancedHull

end BalancedAPI

/-! ### Absolutely convex (convex circled) sets and hulls -/

section AbsConvexAPI

variable {𝕜 E F : Type*}

section BasicStability

variable [SeminormedRing 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Every nonempty absolutely convex set contains `0`. -/
theorem AbsConvex.zero_mem {s : Set E} (hs : AbsConvex 𝕜 s) (hne : s.Nonempty) : (0 : E) ∈ s :=
  hs.1.zero_mem hne

/-- The negation of an absolutely convex set is absolutely convex. -/
theorem AbsConvex.neg {s : Set E} (hs : AbsConvex 𝕜 s) : AbsConvex 𝕜 (-s) :=
  ⟨hs.1.neg, hs.2.neg⟩

/-- The Minkowski sum of two absolutely convex sets is absolutely convex. -/
theorem AbsConvex.add {s t : Set E} (hs : AbsConvex 𝕜 s) (ht : AbsConvex 𝕜 t) :
    AbsConvex 𝕜 (s + t) :=
  ⟨hs.1.add ht.1, hs.2.add ht.2⟩

/-- The Minkowski difference of two absolutely convex sets is absolutely convex. -/
theorem AbsConvex.sub {s t : Set E} (hs : AbsConvex 𝕜 s) (ht : AbsConvex 𝕜 t) :
    AbsConvex 𝕜 (s - t) :=
  ⟨hs.1.sub ht.1, hs.2.sub ht.2⟩

/-- The image of an absolutely convex set under a linear map is absolutely convex. -/
theorem AbsConvex.linear_image (f : E →ₗ[𝕜] F) {s : Set E} (hs : AbsConvex 𝕜 s) :
    AbsConvex 𝕜 (f '' s) :=
  ⟨hs.1.linear_image f, hs.2.linear_image f⟩

/-- The preimage of an absolutely convex set under a linear map is absolutely convex. -/
theorem AbsConvex.linear_preimage (f : E →ₗ[𝕜] F) {t : Set F} (ht : AbsConvex 𝕜 t) :
    AbsConvex 𝕜 (f ⁻¹' t) :=
  ⟨ht.1.linear_preimage f, ht.2.linear_preimage f⟩

/-- Linear maps commute with taking absolutely convex hulls. -/
theorem LinearMap.image_absConvexHull (f : E →ₗ[𝕜] F) (s : Set E) :
    f '' absConvexHull 𝕜 s = absConvexHull 𝕜 (f '' s) :=
  Subset.antisymm
    (image_subset_iff.mpr <|
      absConvexHull_min (image_subset_iff.mp subset_absConvexHull)
        (absConvex_absConvexHull.linear_preimage f))
    (absConvexHull_min (image_mono subset_absConvexHull)
      (absConvex_absConvexHull.linear_image f))

end BasicStability

section CommStability

variable [SeminormedCommRing 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Scalar multiples of an absolutely convex set are absolutely convex. -/
theorem AbsConvex.smul (a : 𝕜) {s : Set E} (hs : AbsConvex 𝕜 s) : AbsConvex 𝕜 (a • s) :=
  ⟨hs.1.smul a, hs.2.smul a⟩

/-- Scalar multiplication commutes with taking absolutely convex hulls. -/
theorem absConvexHull_smul (a : 𝕜) (s : Set E) :
    absConvexHull 𝕜 (a • s) = a • absConvexHull 𝕜 s :=
  (LinearMap.lsmul 𝕜 E a).image_absConvexHull s |>.symm

end CommStability

/-- The interior of an absolutely convex set containing `0` in its interior is absolutely convex. -/
theorem AbsConvex.interior [NormedField 𝕜] [PartialOrder 𝕜] [ZeroLEOneClass 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {s : Set E} (hs : AbsConvex 𝕜 s) (h0 : (0 : E) ∈ interior s) :
    AbsConvex 𝕜 (interior s) :=
  ⟨hs.1.interior h0, hs.2.interior⟩

section RCLikeClosedHullRelations

variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The absolutely convex hull of a singleton equals its balanced hull. -/
theorem absConvexHull_singleton (x : E) :
    absConvexHull 𝕜 ({x} : Set E) = balancedHull 𝕜 ({x} : Set E) := by
  refine Subset.antisymm (absConvexHull_min (subset_balancedHull 𝕜) ⟨balancedHull.balanced _, ?_⟩)
    (balanced_absConvexHull.balancedHull_subset_of_subset subset_absConvexHull)
  have heq : balancedHull 𝕜 ({x} : Set E) =
      (LinearMap.toSpanSingleton 𝕜 E x) '' Metric.closedBall (0 : 𝕜) 1 := by
    ext y
    simp [balancedHull_singleton, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact (convex_RCLike_iff_convex_real.mpr (convex_closedBall (0 : 𝕜) 1)).linear_image _

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- In a topological vector space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the absolutely
convex hull of the closure is contained in the closure of the absolutely convex hull. -/
theorem absConvexHull_closure_subset_closure_absConvexHull (s : Set E) :
    absConvexHull 𝕜 (closure s) ⊆ closure (absConvexHull 𝕜 s) :=
  absConvexHull_min (closure_mono subset_absConvexHull) absConvex_absConvexHull.closure

/-- The closed absolutely convex hull equals the closed convex hull of the balanced hull. -/
theorem closedAbsConvexHull_eq_closedConvexHull_balancedHull (s : Set E) :
    closedAbsConvexHull 𝕜 s = closedConvexHull 𝕜 (balancedHull 𝕜 s) := by
  rw [closedAbsConvexHull_eq_closure_absConvexHull, absConvexHull_eq_convexHull_balancedHull,
    closedConvexHull_eq_closure_convexHull]

/-- The closed absolutely convex hull equals the closed convex hull of the closed balanced
hull. -/
theorem closedAbsConvexHull_eq_closedConvexHull_closedBalancedHull (s : Set E) :
    closedAbsConvexHull 𝕜 s = closedConvexHull 𝕜 (closedBalancedHull 𝕜 s) := by
  rw [closedBalancedHull_eq_closure_balancedHull, closedConvexHull_closure_eq_closedConvexHull,
    closedAbsConvexHull_eq_closedConvexHull_balancedHull]

/-- The closed absolutely convex hull equals the closure of the convex hull of the balanced
hull. -/
theorem closedAbsConvexHull_eq_closure_convexHull_balancedHull (s : Set E) :
    closedAbsConvexHull 𝕜 s = closure (convexHull 𝕜 (balancedHull 𝕜 s)) := by
  rw [closedAbsConvexHull_eq_closure_absConvexHull, absConvexHull_eq_convexHull_balancedHull]

end RCLikeClosedHullRelations

section RCLikeCriteria

variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- An absolutely convex set containing `0` is closed under finite $\ell^1$-combinations
$\sum_{i \in t} w_i z_i$ with $\sum_{i \in t} \|w_i\| \le 1$. -/
theorem AbsConvex.sum_mem_of_zero_mem_of_sum_norm_le_one {ι : Type*} {s : Set E}
    (hs : AbsConvex 𝕜 s) (h0 : (0 : E) ∈ s) {t : Finset ι} {w : ι → 𝕜} {z : ι → E}
    (hw : ∑ i ∈ t, ‖w i‖ ≤ 1) (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ s := by
  classical
  set S : ℝ := ∑ i ∈ t, ‖w i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg (w i)
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · have hw0 : ∀ i ∈ t, w i = 0 := fun i hi ↦
      norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ norm_nonneg (w j)).mp
        hS0.symm i hi)
    have hsum : ∑ i ∈ t, w i • z i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi]
    rw [hsum]
    exact h0
  · let p : ι → ℝ := fun i ↦ ‖w i‖ / S
    let u : ι → E := fun i ↦ if w i = 0 then 0 else ((‖w i‖ : 𝕜)⁻¹ * w i) • z i
    have hp_nonneg : ∀ i ∈ t, 0 ≤ p i := fun i _ ↦ div_nonneg (norm_nonneg (w i)) hS_nonneg
    have hp_sum : ∑ i ∈ t, p i = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self hSpos.ne'
    have hu_mem : ∀ i ∈ t, u i ∈ s := fun i hi ↦ by
      dsimp only [u]
      split_ifs with hwi
      · exact h0
      · refine hs.1.smul_mem ?_ (hz i hi)
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg (w i)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwi)]
    have hv_mem : ∑ i ∈ t, p i • u i ∈ s :=
      (convex_RCLike_iff_convex_real.mp hs.2).sum_mem hp_nonneg hp_sum hu_mem
    have hscale : (S : 𝕜) • (∑ i ∈ t, p i • u i) = ∑ i ∈ t, w i • z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [p, u]
      split_ifs with hwi
      · simp [hwi]
      · rw [← algebraMap_smul 𝕜 (‖w i‖ / S), RCLike.algebraMap_eq_ofReal,
          smul_smul, smul_smul]
        congr 1
        have hS_ne : (S : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hSpos.ne'
        have hn_ne : (‖w i‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwi)
        rw [RCLike.ofReal_div]
        field_simp [hS_ne, hn_ne]
    rw [← hscale]
    refine hs.1.smul_mem ?_ hv_mem
    rw [RCLike.norm_ofReal, abs_of_nonneg hS_nonneg]
    exact hw

/-- An absolutely convex set is closed under nonempty finite $\ell^1$-combinations
$\sum_{i \in t} w_i z_i$ with $\sum_{i \in t} \|w_i\| \le 1$. -/
theorem AbsConvex.sum_mem_of_sum_norm_le_one {ι : Type*} {s : Set E}
    (hs : AbsConvex 𝕜 s) {t : Finset ι} (ht : t.Nonempty) {w : ι → 𝕜} {z : ι → E}
    (hw : ∑ i ∈ t, ‖w i‖ ≤ 1) (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ s :=
  let ⟨i₀, hi₀⟩ := ht
  hs.sum_mem_of_zero_mem_of_sum_norm_le_one (hs.zero_mem ⟨z i₀, hz i₀ hi₀⟩) hw hz

/-- Two-element criterion for absolute convexity over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:
a set `s` is absolutely convex if and only if $a x + b y \in s$ whenever $x, y \in s$ and
$\|a\| + \|b\| \le 1$. -/
theorem absConvex_iff_forall_norm_add_le_one {s : Set E} :
    AbsConvex 𝕜 s ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : 𝕜⦄, ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ s := by
  constructor
  · intro hs x hx y hy a b hab
    let w : Fin 2 → 𝕜 := ![a, b]
    let z : Fin 2 → E := ![x, y]
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i • z i ∈ s :=
      hs.sum_mem_of_sum_norm_le_one Finset.univ_nonempty
        (by simpa [Fin.sum_univ_two, w] using hab)
        (fun i _ ↦ by fin_cases i <;> simp [z, hx, hy])
    simpa [Fin.sum_univ_two, w, z] using hsum
  · intro h
    refine ⟨?_, convex_RCLike_iff_convex_real.mpr ?_⟩
    · rw [balanced_iff_smul_mem]
      intro a ha x hx
      have h' := h hx hx (a := a) (b := 0) (by simpa using ha)
      simpa using h'
    · intro x hx y hy a b ha hb hab
      have hnorm : ‖(a : 𝕜)‖ + ‖(b : 𝕜)‖ ≤ 1 := by
        rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb, hab]
      have h' := h hx hy hnorm
      simpa only [← RCLike.algebraMap_eq_ofReal, algebraMap_smul] using h'

/-- A set equals its own absolutely convex hull if and only if it is closed under pairwise
combinations $a x + b y$ with $\|a\| + \|b\| \le 1$. -/
theorem absConvexHull_eq_self_iff_forall_norm_add_le_one {s : Set E} :
    absConvexHull 𝕜 s = s ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : 𝕜⦄, ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ s :=
  absConvexHull_eq_self.trans absConvex_iff_forall_norm_add_le_one

/-- A set is absolutely convex if and only if it is closed under nonempty finite
$\ell^1$-combinations of its elements. -/
theorem absConvex_iff_forall_finset_sum_norm_le_one {s : Set E} :
    AbsConvex 𝕜 s ↔
      ∀ (t : Finset E) (w : E → 𝕜),
        t.Nonempty → (t : Set E) ⊆ s → (∑ y ∈ t, ‖w y‖) ≤ 1 → ∑ y ∈ t, w y • y ∈ s := by
  constructor
  · intro hs t w ht hts hw
    exact hs.sum_mem_of_sum_norm_le_one ht hw fun y hy ↦ hts hy
  · intro h
    rw [absConvex_iff_forall_norm_add_le_one]
    classical
    intro x hx y hy a b hab
    by_cases hxy : x = y
    · subst hxy
      have h1 := h {x} (fun _ ↦ a + b) (Finset.singleton_nonempty x)
        (by simpa using hx) (by simpa using (norm_add_le a b).trans hab)
      simpa [add_smul] using h1
    · have hyx : y ≠ x := Ne.symm hxy
      have h2 := h {x, y} (fun z ↦ if z = x then a else b) (Finset.insert_nonempty x {y})
        (by simp [Set.insert_subset_iff, hx, hy])
        (by simp [Finset.sum_pair hxy, hyx, hab])
      simpa [Finset.sum_pair hxy, hyx] using h2

/-- Any nonempty finite $\ell^1$-combination of elements of `s` with $\sum \|w_i\| \le 1$ lies in
`absConvexHull 𝕜 s`. -/
theorem mem_absConvexHull_of_sum_norm_le_one {ι : Type*} {s : Set E} {t : Finset ι}
    (ht : t.Nonempty) {w : ι → 𝕜} {z : ι → E} (hw : ∑ i ∈ t, ‖w i‖ ≤ 1)
    (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ absConvexHull 𝕜 s :=
  absConvex_absConvexHull.sum_mem_of_sum_norm_le_one ht hw fun i hi ↦
    subset_absConvexHull (hz i hi)

/-- Explicit description of the absolutely convex hull of `s` as the set of nonempty finite
$\ell^1$-combinations of elements of `s`. -/
theorem mem_absConvexHull_iff_exists_finset_sum {s : Set E} {x : E} :
    x ∈ absConvexHull 𝕜 s ↔
      ∃ (t : Finset E) (w : E → 𝕜),
        t.Nonempty ∧ (t : Set E) ⊆ s ∧ (∑ y ∈ t, ‖w y‖) ≤ 1 ∧ ∑ y ∈ t, w y • y = x := by
  classical
  constructor
  · intro hx
    let S : Set E :=
      {z | ∃ (t : Finset E) (w : E → 𝕜),
        t.Nonempty ∧ (t : Set E) ⊆ s ∧ (∑ y ∈ t, ‖w y‖) ≤ 1 ∧ ∑ y ∈ t, w y • y = z}
    have hsS : s ⊆ S := fun y hy ↦
      ⟨{y}, fun _ ↦ 1, Finset.singleton_nonempty y, by simpa using hy, by simp, by simp⟩
    have hS_abs : AbsConvex 𝕜 S := by
      rw [absConvex_iff_forall_norm_add_le_one]
      rintro x₁ ⟨t₁, w₁, ht₁, hts₁, hw₁, rfl⟩ x₂ ⟨t₂, w₂, ht₂, hts₂, hw₂, rfl⟩ a b hab
      refine ⟨t₁ ∪ t₂, fun y ↦ (if y ∈ t₁ then a * w₁ y else 0) + (if y ∈ t₂ then b * w₂ y else 0),
        ht₁.mono Finset.subset_union_left, ?_, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact union_subset hts₁ hts₂
      · calc
          ∑ y ∈ t₁ ∪ t₂,
              ‖(if y ∈ t₁ then a * w₁ y else 0) + (if y ∈ t₂ then b * w₂ y else 0)‖
            ≤ ∑ y ∈ t₁ ∪ t₂,
                (‖if y ∈ t₁ then a * w₁ y else 0‖ + ‖if y ∈ t₂ then b * w₂ y else 0‖) :=
              Finset.sum_le_sum fun y _ ↦ norm_add_le _ _
          _ = (∑ y ∈ t₁ ∪ t₂, if y ∈ t₁ then ‖a‖ * ‖w₁ y‖ else 0) +
                (∑ y ∈ t₁ ∪ t₂, if y ∈ t₂ then ‖b‖ * ‖w₂ y‖ else 0) := by
              rw [Finset.sum_add_distrib]
              congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_ <;> split_ifs <;>
                simp [norm_mul]
          _ = ‖a‖ * (∑ y ∈ t₁, ‖w₁ y‖) + ‖b‖ * (∑ y ∈ t₂, ‖w₂ y‖) := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left,
                Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right,
                ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ‖a‖ * 1 + ‖b‖ * 1 := by gcongr
          _ ≤ 1 := by simpa using hab
      · simp_rw [add_smul, Finset.sum_add_distrib]
        have h1 :
            ∑ y ∈ t₁ ∪ t₂, (if y ∈ t₁ then a * w₁ y else 0) • y = a • ∑ y ∈ t₁, w₁ y • y := by
          rw [Finset.smul_sum]
          calc
            ∑ y ∈ t₁ ∪ t₂, (if y ∈ t₁ then a * w₁ y else 0) • y
              = ∑ y ∈ t₁ ∪ t₂, if y ∈ t₁ then (a * w₁ y) • y else 0 := by
                  refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> simp
            _ = ∑ y ∈ t₁, (a * w₁ y) • y := by
                  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
            _ = ∑ y ∈ t₁, a • w₁ y • y := by simp_rw [mul_smul]
        have h2 :
            ∑ y ∈ t₁ ∪ t₂, (if y ∈ t₂ then b * w₂ y else 0) • y = b • ∑ y ∈ t₂, w₂ y • y := by
          rw [Finset.smul_sum]
          calc
            ∑ y ∈ t₁ ∪ t₂, (if y ∈ t₂ then b * w₂ y else 0) • y
              = ∑ y ∈ t₁ ∪ t₂, if y ∈ t₂ then (b * w₂ y) • y else 0 := by
                  refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> simp
            _ = ∑ y ∈ t₂, (b * w₂ y) • y := by
                  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
            _ = ∑ y ∈ t₂, b • w₂ y • y := by simp_rw [mul_smul]
        rw [h1, h2]
    exact absConvexHull_min hsS hS_abs hx
  · rintro ⟨t, w, ht, hts, hw, rfl⟩
    exact mem_absConvexHull_of_sum_norm_le_one ht hw fun y hy ↦ hts hy

/-- For a nonempty set `s`, `absConvexHull 𝕜 s` consists of all (possibly empty) finite
$\ell^1$-combinations of elements of `s`. -/
theorem mem_absConvexHull_iff_exists_finset_sum_of_nonempty {s : Set E} (hs : s.Nonempty) {x : E} :
    x ∈ absConvexHull 𝕜 s ↔
      ∃ (t : Finset E) (w : E → 𝕜),
        (t : Set E) ⊆ s ∧ (∑ y ∈ t, ‖w y‖) ≤ 1 ∧ ∑ y ∈ t, w y • y = x := by
  rw [mem_absConvexHull_iff_exists_finset_sum]
  constructor
  · rintro ⟨t, w, _, hts, hw, hx⟩
    exact ⟨t, w, hts, hw, hx⟩
  · rintro ⟨t, w, hts, hw, rfl⟩
    rcases t.eq_empty_or_nonempty with rfl | ht
    · obtain ⟨y₀, hy₀⟩ := hs
      exact ⟨{y₀}, fun _ ↦ 0, Finset.singleton_nonempty y₀, by simpa using hy₀, by simp, by simp⟩
    · exact ⟨t, w, ht, hts, hw, rfl⟩

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, `absConvexHull 𝕜 s` equals the real convex
hull of the $\mathbb{K}$-balanced hull of `s`. -/
theorem absConvexHull_eq_convexHull_real_balancedHull (s : Set E) :
    absConvexHull 𝕜 s = convexHull ℝ (balancedHull 𝕜 s) := by
  rw [absConvexHull_eq_convexHull_balancedHull, convexHull_RCLike_eq_real]

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the closed absolutely convex hull equals the
closure of the real convex hull of the $\mathbb{K}$-balanced hull. -/
theorem closedAbsConvexHull_eq_closure_convexHull_real_balancedHull
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] (s : Set E) :
    closedAbsConvexHull 𝕜 s = closure (convexHull ℝ (balancedHull 𝕜 s)) := by
  rw [closedAbsConvexHull_eq_closure_convexHull_balancedHull, convexHull_RCLike_eq_real]

end RCLikeCriteria

end AbsConvexAPI

/-! ### Absorbing (radial) sets and locally convex neighborhood bases -/

section AbsorbentAndLocallyConvex

variable {𝕜 E F : Type*}

section AbsorbentCriteria

variable [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Over a nontrivially normed field, a subset `s` is absorbing (radial) if and only if for every
$x \in E$ there exists $\varepsilon > 0$ such that $a \cdot x \in s$ for all scalars $a$ with
$\|a\| \le \varepsilon$. -/
theorem absorbent_iff_exists_pos_smul_mem {s : Set E} :
    Absorbent 𝕜 s ↔ ∀ x : E, ∃ ε : ℝ, 0 < ε ∧ ∀ a : 𝕜, ‖a‖ ≤ ε → a • x ∈ s := by
  constructor
  · intro hs x
    have h0 : (0 : E) ∈ s := hs.zero_mem
    obtain ⟨r, hr_pos, hr⟩ := (hs x).exists_pos
    refine ⟨r⁻¹, inv_pos.mpr hr_pos, fun a ha ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using h0
    · have hinv : r ≤ ‖a⁻¹‖ := by
        rw [norm_inv]
        exact (le_inv_comm₀ (norm_pos_iff.mpr ha0) hr_pos).mp ha
      have hxmem : x ∈ a⁻¹ • s := hr a⁻¹ hinv (mem_singleton x)
      rwa [mem_inv_smul_set_iff₀ ha0] at hxmem
  · intro h x
    obtain ⟨ε, hε_pos, hε⟩ := h x
    refine Absorbs.of_norm ⟨ε⁻¹, fun c hc ↦ singleton_subset_iff.mpr ?_⟩
    have hc_pos : 0 < ‖c‖ := (inv_pos.mpr hε_pos).trans_le hc
    have hc0 : c ≠ 0 := norm_pos_iff.mp hc_pos
    have hcinv : ‖c⁻¹‖ ≤ ε := by
      rw [norm_inv]
      exact (inv_le_comm₀ hε_pos hc_pos).mp hc
    exact (mem_smul_set_iff_inv_smul_mem₀ hc0 s x).mpr (hε c⁻¹ hcinv)

/-- The balanced core of an absorbing set is absorbing. -/
theorem Absorbent.balancedCore {s : Set E} (hs : Absorbent 𝕜 s) :
    Absorbent 𝕜 (_root_.balancedCore 𝕜 s) := by
  rw [absorbent_iff_exists_pos_smul_mem] at hs ⊢
  have h0 : (0 : E) ∈ s := by
    obtain ⟨ε, hε, h⟩ := hs 0
    simpa using h 0 (by simpa using hε.le)
  intro x
  obtain ⟨ε, hε, hx⟩ := hs x
  refine ⟨ε, hε, fun c hc ↦ ?_⟩
  have hsub : ({c • x} : Set E) ⊆ _root_.balancedCore 𝕜 s := by
    refine subset_balancedCore h0 fun a ha ↦ ?_
    rintro _ ⟨_, rfl, rfl⟩
    dsimp only
    rw [smul_smul]
    exact hx (a * c) (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg c) ha).trans hc)
  exact hsub (mem_singleton _)

/-- The balanced hull of an absorbing set is absorbing. -/
theorem Absorbent.balancedHull {s : Set E} (hs : Absorbent 𝕜 s) :
    Absorbent 𝕜 (_root_.balancedHull 𝕜 s) :=
  hs.mono (subset_balancedHull 𝕜)

/-- The convex hull of an absorbing set is absorbing. -/
theorem Absorbent.convexHull [PartialOrder 𝕜] {s : Set E} (hs : Absorbent 𝕜 s) :
    Absorbent 𝕜 (_root_.convexHull 𝕜 s) :=
  hs.mono (subset_convexHull 𝕜 s)

/-- The absolutely convex hull of an absorbing set is absorbing. -/
theorem Absorbent.absConvexHull [PartialOrder 𝕜] {s : Set E} (hs : Absorbent 𝕜 s) :
    Absorbent 𝕜 (_root_.absConvexHull 𝕜 s) :=
  hs.mono subset_absConvexHull

/-- The intersection of two absorbing sets is absorbing. -/
theorem Absorbent.inter {s t : Set E} (hs : Absorbent 𝕜 s) (ht : Absorbent 𝕜 t) :
    Absorbent 𝕜 (s ∩ t) := fun x ↦
  (hs x).inter (ht x)

/-- Scaling an absorbing set by a nonzero scalar preserves absorption. -/
theorem Absorbent.smul_of_ne_zero {s : Set E} (hs : Absorbent 𝕜 s) {c : 𝕜} (hc : c ≠ 0) :
    Absorbent 𝕜 (c • s) := by
  rw [absorbent_iff_exists_pos_smul_mem] at hs ⊢
  intro x
  obtain ⟨ε, hε, hx⟩ := hs (c⁻¹ • x)
  refine ⟨ε, hε, fun a ha ↦ ⟨a • (c⁻¹ • x), hx a ha, ?_⟩⟩
  dsimp only
  rw [smul_comm c a, smul_inv_smul₀ hc]

/-- The preimage of an absorbing set under a linear map is absorbing. -/
theorem Absorbent.linear_preimage (f : E →ₗ[𝕜] F) {t : Set F} (ht : Absorbent 𝕜 t) :
    Absorbent 𝕜 (f ⁻¹' t) := by
  rw [absorbent_iff_exists_pos_smul_mem] at ht ⊢
  intro x
  obtain ⟨ε, hε, hx⟩ := ht (f x)
  refine ⟨ε, hε, fun a ha ↦ ?_⟩
  simpa [map_smul] using hx a ha

/-- The image of an absorbing set under a surjective linear map is absorbing. -/
theorem Absorbent.linear_image_of_surjective {f : E →ₗ[𝕜] F} (hf : Function.Surjective f)
    {s : Set E} (hs : Absorbent 𝕜 s) : Absorbent 𝕜 (f '' s) := by
  rw [absorbent_iff_exists_pos_smul_mem] at hs ⊢
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨ε, hε, hx⟩ := hs x
  exact ⟨ε, hε, fun a ha ↦ ⟨a • x, hx a ha, map_smul f a x⟩⟩

end AbsorbentCriteria

section LocallyConvexRealBridge

variable (𝕜 E) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E]

/-- A locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is also locally convex
over $\mathbb{R}$. -/
theorem LocallyConvexSpace.to_real [LocallyConvexSpace 𝕜 E] : LocallyConvexSpace ℝ E :=
  (locallyConvexSpace_iff_exists_convex_subset ℝ E).mpr fun x U hU ↦
    let ⟨S, hS, hSc, hSU⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset 𝕜 E).mp inferInstance x U hU
    ⟨S, hS, convex_RCLike_iff_convex_real.mp hSc, hSU⟩

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, local convexity over $\mathbb{K}$ is
equivalent to local convexity over $\mathbb{R}$. -/
theorem locallyConvexSpace_RCLike_iff_real :
    LocallyConvexSpace 𝕜 E ↔ LocallyConvexSpace ℝ E :=
  ⟨fun _ ↦ LocallyConvexSpace.to_real 𝕜 E, fun _ ↦ LocallyConvexSpace.of_real⟩

end LocallyConvexRealBridge

section LocallyConvexZeroBases

variable (𝕜 E) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- In a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, absorbing
absolutely convex neighborhoods of `0` form a neighborhood basis at `0`. -/
theorem nhds_hasBasis_absConvex_absorbent [LocallyConvexSpace 𝕜 E] :
    (𝓝 (0 : E)).HasBasis (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s) id :=
  (nhds_hasBasis_absConvex 𝕜 E).to_hasBasis
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2, absorbent_nhds_zero hs.1⟩, Subset.rfl⟩)
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.1⟩, Subset.rfl⟩)

variable [IsTopologicalAddGroup E]

/-- In a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, closed absorbing
absolutely convex neighborhoods of `0` form a neighborhood basis at `0`. -/
theorem nhds_hasBasis_absConvex_closed_absorbent [LocallyConvexSpace 𝕜 E] :
    (𝓝 (0 : E)).HasBasis
      (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ IsClosed s ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s) id :=
  (nhds_hasBasis_absConvex_closed 𝕜 E).to_hasBasis
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.1, hs.2.2, absorbent_nhds_zero hs.1⟩, Subset.rfl⟩)
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.1, hs.2.2.1⟩, Subset.rfl⟩)

/-- In a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, open absorbing
absolutely convex sets containing `0` form a neighborhood basis at `0`. -/
theorem nhds_hasBasis_absConvex_open_absorbent [LocallyConvexSpace 𝕜 E] :
    (𝓝 (0 : E)).HasBasis
      (fun s : Set E ↦ (0 : E) ∈ s ∧ IsOpen s ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s) id :=
  (nhds_hasBasis_absConvex_open 𝕜 E).to_hasBasis
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.1, hs.2.2, absorbent_nhds_zero (hs.2.1.mem_nhds hs.1)⟩,
      Subset.rfl⟩)
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.1, hs.2.2.1⟩, Subset.rfl⟩)

private lemma hasBasis_vadd_of_nhds_zero {p : Set E → Prop}
    (hb : (𝓝 (0 : E)).HasBasis p id) (x : E) :
    (𝓝 x).HasBasis p (fun s ↦ x +ᵥ s) := by
  rw [← map_add_left_nhds_zero x]
  convert hb.map (x + ·) using 1
  ext s y
  simp only [mem_vadd_set, vadd_eq_add, mem_image, id_eq]

/-- In a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every point `x`
has a neighborhood basis consisting of `x`-translates of absolutely convex neighborhoods of `0`. -/
theorem nhds_hasBasis_vadd_absConvex [LocallyConvexSpace 𝕜 E] (x : E) :
    (𝓝 x).HasBasis (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 s) (fun s ↦ x +ᵥ s) :=
  hasBasis_vadd_of_nhds_zero E (nhds_hasBasis_absConvex 𝕜 E) x

/-- In a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every point `x`
has a neighborhood basis consisting of `x`-translates of absorbing absolutely convex neighborhoods
of `0`. -/
theorem nhds_hasBasis_vadd_absConvex_absorbent [LocallyConvexSpace 𝕜 E] (x : E) :
    (𝓝 x).HasBasis
      (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s) (fun s ↦ x +ᵥ s) :=
  hasBasis_vadd_of_nhds_zero E (nhds_hasBasis_absConvex_absorbent 𝕜 E) x

/-- In a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every point `x`
has a neighborhood basis consisting of `x`-translates of closed absorbing absolutely convex
neighborhoods of `0`. -/
theorem nhds_hasBasis_vadd_absConvex_closed [LocallyConvexSpace 𝕜 E] (x : E) :
    (𝓝 x).HasBasis
      (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ IsClosed s ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s)
      (fun s ↦ x +ᵥ s) :=
  hasBasis_vadd_of_nhds_zero E (nhds_hasBasis_absConvex_closed_absorbent 𝕜 E) x

/-- In a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every point `x`
has a neighborhood basis consisting of `x`-translates of open absorbing absolutely convex
neighborhoods of `0`. -/
theorem nhds_hasBasis_vadd_absConvex_open [LocallyConvexSpace 𝕜 E] (x : E) :
    (𝓝 x).HasBasis
      (fun s : Set E ↦ (0 : E) ∈ s ∧ IsOpen s ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s)
      (fun s ↦ x +ᵥ s) :=
  hasBasis_vadd_of_nhds_zero E (nhds_hasBasis_absConvex_open_absorbent 𝕜 E) x

end LocallyConvexZeroBases

/-- Equivalent characterizations of local convexity for a topological vector space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$: via $\mathbb{K}$-convexity, $\mathbb{R}$-convexity,
convex neighborhoods at `0`, absorbing absolutely convex (closed / open) neighborhoods at `0`,
translated absolutely convex neighborhoods at every point, and seminorm generation
(`PolynormableSpace`). -/
theorem locallyConvexSpace_tfae (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] :
    List.TFAE [
      LocallyConvexSpace 𝕜 E,
      LocallyConvexSpace ℝ E,
      (𝓝 (0 : E)).HasBasis (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ Convex ℝ s) id,
      (𝓝 (0 : E)).HasBasis
        (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s) id,
      (𝓝 (0 : E)).HasBasis
        (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ IsClosed s ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s) id,
      (𝓝 (0 : E)).HasBasis
        (fun s : Set E ↦ (0 : E) ∈ s ∧ IsOpen s ∧ AbsConvex 𝕜 s ∧ Absorbent 𝕜 s) id,
      ∀ x : E, (𝓝 x).HasBasis (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 s) (fun s ↦ x +ᵥ s),
      PolynormableSpace 𝕜 E
    ] := by
  tfae_have 1 → 2 := fun _ ↦ LocallyConvexSpace.to_real 𝕜 E
  tfae_have 2 → 3 := fun _ ↦ (locallyConvexSpace_iff_zero ℝ E).mp inferInstance
  tfae_have 3 → 1 := fun h ↦
    have : LocallyConvexSpace ℝ E := (locallyConvexSpace_iff_zero ℝ E).mpr h
    LocallyConvexSpace.of_real
  tfae_have 1 → 4 := fun _ ↦ nhds_hasBasis_absConvex_absorbent 𝕜 E
  tfae_have 4 → 1 := fun h ↦
    LocallyConvexSpace.ofBasisZero 𝕜 E id _ h fun _ hs ↦ hs.2.1.2
  tfae_have 1 → 5 := fun _ ↦ nhds_hasBasis_absConvex_closed_absorbent 𝕜 E
  tfae_have 5 → 1 := fun h ↦
    LocallyConvexSpace.ofBasisZero 𝕜 E id _ h fun _ hs ↦ hs.2.2.1.2
  tfae_have 1 → 6 := fun _ ↦ nhds_hasBasis_absConvex_open_absorbent 𝕜 E
  tfae_have 6 → 1 := fun h ↦
    LocallyConvexSpace.ofBasisZero 𝕜 E id _ h fun _ hs ↦ hs.2.2.1.2
  tfae_have 1 → 7 := fun _ ↦ nhds_hasBasis_vadd_absConvex 𝕜 E
  tfae_have 7 → 1 := fun h ↦
    LocallyConvexSpace.ofBases 𝕜 E (fun x s ↦ x +ᵥ s) (fun _ s ↦ s ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 s)
      h fun x _ hs ↦ hs.2.2.vadd x
  tfae_have 1 → 8 := fun _ ↦ by
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    exact LocallyConvexSpace.toPolynormableSpace
  tfae_have 8 → 2 := fun _ ↦ (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  tfae_finish

end AbsorbentAndLocallyConvex

/-! ### Hyperbola counterexamples and concrete examples -/

section CounterexamplesAndWitnesses

/-- The real hyperbola $\{(x, y) \in \mathbb{R}^2 \mid xy = 1\}$. -/
def hyperbolaSet : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}

/-- The real hyperbola $\{xy = 1\}$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_hyperbolaSet : IsClosed hyperbolaSet :=
  isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

/-- The closure of `hyperbolaSet` is `hyperbolaSet` itself. -/
@[simp]
theorem closure_hyperbolaSet : closure hyperbolaSet = hyperbolaSet :=
  isClosed_hyperbolaSet.closure_eq

/-- The balanced (circled) hull of the real hyperbola $\{xy = 1\}$ is
$\{(x, y) \in \mathbb{R}^2 \mid 0 < xy \le 1\} \cup \{(0, 0)\}$. -/
theorem balancedHull_hyperbolaSet :
    balancedHull ℝ hyperbolaSet =
      {p : ℝ × ℝ | (0 < p.1 * p.2 ∧ p.1 * p.2 ≤ 1) ∨ p = (0, 0)} := by
  ext ⟨x, y⟩
  simp only [mem_balancedHull_iff, mem_smul_set, hyperbolaSet, mem_ofPred_eq, Real.norm_eq_abs]
  constructor
  · rintro ⟨r, hr, ⟨u, v⟩, huv, hxy⟩
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inr (by simp)
    · have hprod : (r * u) * (r * v) = r ^ 2 := by
        calc
          (r * u) * (r * v) = r ^ 2 * (u * v) := by ring
          _ = r ^ 2 := by rw [huv, mul_one]
      rw [hprod]
      refine Or.inl ⟨sq_pos_of_ne_zero hr0, ?_⟩
      have hr2 : |r| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr 2
      simpa [sq_abs] using hr2
  · rintro (⟨hpos, hle⟩ | h0)
    · let r : ℝ := Real.sqrt (x * y)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr hle
      refine ⟨r, by rw [abs_of_pos hr_pos]; exact hr_le, (x / r, y / r), ?_, ?_⟩
      · change (x / r) * (y / r) = 1
        have hsq : r ^ 2 = x * y := Real.sq_sqrt hpos.le
        field_simp [hr_pos.ne']
        exact hsq.symm
      · rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, Prod.mk.injEq]
        exact ⟨mul_div_cancel₀ x hr_pos.ne', mul_div_cancel₀ y hr_pos.ne'⟩
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      exact ⟨0, by simp, (1, 1), by norm_num, by simp [Prod.zero_eq_mk]⟩

private lemma mem_closure_balancedHull_hyperbolaSet_zero_left {y : ℝ} :
    ((0 : ℝ), y) ∈ closure (balancedHull ℝ hyperbolaSet) := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact subset_closure (by rw [balancedHull_hyperbolaSet]; exact Or.inr rfl)
  · let seq : ℕ → ℝ × ℝ := fun n ↦ (y / ((y ^ 2 + 1) * ((n : ℝ) + 1)), y)
    have hmem : ∀ n : ℕ, seq n ∈ balancedHull ℝ hyperbolaSet := fun n ↦ by
      rw [balancedHull_hyperbolaSet]
      have hden : 0 < (y ^ 2 + 1) * ((n : ℝ) + 1) := by positivity
      have heq : y / ((y ^ 2 + 1) * ((n : ℝ) + 1)) * y =
          y ^ 2 / ((y ^ 2 + 1) * ((n : ℝ) + 1)) := by ring
      refine Or.inl ⟨?_, ?_⟩
      · change 0 < y / ((y ^ 2 + 1) * ((n : ℝ) + 1)) * y
        rw [heq]
        exact div_pos (sq_pos_of_ne_zero hy) hden
      · change y / ((y ^ 2 + 1) * ((n : ℝ) + 1)) * y ≤ 1
        rw [heq, div_le_one hden]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [sq_nonneg y]
    have htend : Tendsto seq atTop (𝓝 (0, y)) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have h1 := (tendsto_const_nhds (x := y / (y ^ 2 + 1))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      change y / (y ^ 2 + 1) * (1 / ((n : ℝ) + 1)) = y / ((y ^ 2 + 1) * ((n : ℝ) + 1))
      rw [div_mul_div_comm, mul_one]
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- The closure of the balanced hull of the real hyperbola $\{xy = 1\}$ is
$\{(x, y) \in \mathbb{R}^2 \mid 0 \le xy \le 1\}$. -/
theorem closure_balancedHull_hyperbolaSet :
    closure (balancedHull ℝ hyperbolaSet) = {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ 1} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ ?_
    · rw [balancedHull_hyperbolaSet]
      rintro ⟨x, y⟩ (⟨hpos, hle⟩ | h0)
      · exact ⟨hpos.le, hle⟩
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
        norm_num
    · exact (isClosed_le continuous_const (continuous_fst.mul continuous_snd)).inter
        (isClosed_le (continuous_fst.mul continuous_snd) continuous_const)
  · rintro ⟨x, y⟩ ⟨h0, h1⟩
    rcases h0.eq_or_lt with hxy0 | hpos
    · rcases mul_eq_zero.mp hxy0.symm with rfl | rfl
      · exact mem_closure_balancedHull_hyperbolaSet_zero_left
      · have hswap : Prod.swap '' balancedHull ℝ hyperbolaSet ⊆ balancedHull ℝ hyperbolaSet := by
          rintro ⟨a, b⟩ ⟨⟨u, v⟩, huv, hab⟩
          rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          rw [balancedHull_hyperbolaSet] at huv ⊢
          rcases huv with ⟨hp, hl⟩ | h0
          · exact Or.inl ⟨by rwa [mul_comm], by rwa [mul_comm]⟩
          · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
            exact Or.inr rfl
        have hmem : Prod.swap ((0 : ℝ), x) ∈ closure (balancedHull ℝ hyperbolaSet) :=
          (closure_mono hswap) <|
            (image_closure_subset_closure_image continuous_swap)
              ⟨((0 : ℝ), x), mem_closure_balancedHull_hyperbolaSet_zero_left, rfl⟩
        exact hmem
    · exact subset_closure (by rw [balancedHull_hyperbolaSet]; exact Or.inl ⟨hpos, h1⟩)

/-- The closed balanced hull of `hyperbolaSet` equals `{p | 0 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ 1}`. -/
theorem closedBalancedHull_hyperbolaSet :
    closedBalancedHull ℝ hyperbolaSet = {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ 1} := by
  rw [closedBalancedHull_eq_closure_balancedHull, closure_balancedHull_hyperbolaSet]

/-- Taking the closure and taking the balanced (circled) hull do not commute: for the closed
hyperbola $A = \{xy = 1\} \subset \mathbb{R}^2$, $\mathrm{ch}(\overline{A}) \neq
\overline{\mathrm{ch}(A)}$. -/
theorem balancedHull_closure_ne_closure_balancedHull_hyperbolaSet :
    balancedHull ℝ (closure hyperbolaSet) ≠ closure (balancedHull ℝ hyperbolaSet) := by
  intro h
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ closure (balancedHull ℝ hyperbolaSet) := by
    rw [closure_balancedHull_hyperbolaSet]
    norm_num
  rw [← h, closure_hyperbolaSet, balancedHull_hyperbolaSet] at hmem
  rcases hmem with ⟨hpos, _⟩ | h0
  · norm_num at hpos
  · exact one_ne_zero (congr_arg Prod.fst h0)

/-- The complex hyperbola $\{(z, w) \in \mathbb{C}^2 \mid zw = 1\}$. -/
def complexHyperbolaSet : Set (ℂ × ℂ) := {p | p.1 * p.2 = 1}

/-- The complex hyperbola $\{zw = 1\}$ is closed in $\mathbb{C}^2$. -/
theorem isClosed_complexHyperbolaSet : IsClosed complexHyperbolaSet :=
  isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

/-- The balanced (circled) hull of the complex hyperbola $\{zw = 1\}$ is
$\{(z, w) \in \mathbb{C}^2 \mid 0 < \|zw\| \le 1\} \cup \{(0, 0)\}$. -/
theorem balancedHull_complexHyperbolaSet :
    balancedHull ℂ complexHyperbolaSet =
      {p : ℂ × ℂ | (0 < ‖p.1 * p.2‖ ∧ ‖p.1 * p.2‖ ≤ 1) ∨ p = (0, 0)} := by
  ext ⟨z, w⟩
  simp only [mem_balancedHull_iff, mem_smul_set, complexHyperbolaSet, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, ⟨u, v⟩, huv, hzw⟩
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, Prod.mk.injEq] at hzw
    rcases hzw with ⟨rfl, rfl⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inr (by simp)
    · have hprod : (r * u) * (r * v) = r * r := by
        calc
          (r * u) * (r * v) = r * r * (u * v) := by ring
          _ = r * r := by rw [huv, mul_one]
      rw [hprod, norm_mul]
      refine Or.inl ⟨mul_pos (norm_pos_iff.mpr hr0) (norm_pos_iff.mpr hr0), ?_⟩
      exact (mul_le_of_le_one_left (norm_nonneg r) hr).trans hr
  · rintro (⟨hpos, hle⟩ | h0)
    · have hzw0 : z * w ≠ 0 := norm_pos_iff.mp hpos
      let r : ℂ := Complex.exp (Complex.log (z * w) / 2)
      have hrr : r ^ 2 = z * w := by
        dsimp only [r]
        rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hzw0]
      have hr_ne : r ≠ 0 := Complex.exp_ne_zero _
      have hr_norm : ‖r‖ ≤ 1 := by
        have hsq : ‖r‖ ^ 2 ≤ 1 ^ 2 := by
          rw [sq, ← norm_mul, ← sq, hrr]
          simpa using hle
        nlinarith [norm_nonneg r]
      refine ⟨r, hr_norm, (z / r, w / r), ?_, ?_⟩
      · change (z / r) * (w / r) = 1
        field_simp [hr_ne]
        exact hrr.symm
      · rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, Prod.mk.injEq]
        exact ⟨mul_div_cancel₀ z hr_ne, mul_div_cancel₀ w hr_ne⟩
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      exact ⟨0, by simp, (1, 1), by norm_num, by simp [Prod.zero_eq_mk]⟩

private lemma mem_closure_balancedHull_complexHyperbolaSet_zero_left {w : ℂ} :
    ((0 : ℂ), w) ∈ closure (balancedHull ℂ complexHyperbolaSet) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact subset_closure (by rw [balancedHull_complexHyperbolaSet]; exact Or.inr rfl)
  · let seq : ℕ → ℂ × ℂ := fun n ↦ (w⁻¹ / ((n : ℂ) + 1), w)
    have hmem : ∀ n : ℕ, seq n ∈ balancedHull ℂ complexHyperbolaSet := fun n ↦ by
      rw [balancedHull_complexHyperbolaSet]
      refine Or.inl ?_
      change 0 < ‖w⁻¹ / ((n : ℂ) + 1) * w‖ ∧ ‖w⁻¹ / ((n : ℂ) + 1) * w‖ ≤ 1
      have hprod : w⁻¹ / ((n : ℂ) + 1) * w = (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ := by
        have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        push_cast
        field_simp [hw, hn]
      rw [hprod, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨inv_pos.mpr (by positivity),
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have htend : Tendsto seq atTop (𝓝 (0, w)) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have hc : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hmul : Tendsto (fun n : ℕ ↦ w⁻¹ * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := w⁻¹)).mul hc
      refine hmul.congr fun n ↦ ?_
      push_cast
      ring
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- The closure of the balanced hull of the complex hyperbola $\{zw = 1\}$ is
$\{(z, w) \in \mathbb{C}^2 \mid \|zw\| \le 1\}$. -/
theorem closure_balancedHull_complexHyperbolaSet :
    closure (balancedHull ℂ complexHyperbolaSet) = {p : ℂ × ℂ | ‖p.1 * p.2‖ ≤ 1} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ ?_
    · rw [balancedHull_complexHyperbolaSet]
      rintro ⟨z, w⟩ (⟨_, hle⟩ | h0)
      · exact hle
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
        simp
    · exact isClosed_le (continuous_fst.mul continuous_snd).norm continuous_const
  · rintro ⟨z, w⟩ hle
    rcases (norm_nonneg (z * w)).eq_or_lt with h0 | hpos
    · have hzw0 : z * w = 0 := norm_eq_zero.mp h0.symm
      rcases mul_eq_zero.mp hzw0 with rfl | rfl
      · exact mem_closure_balancedHull_complexHyperbolaSet_zero_left
      · have hswap :
            Prod.swap '' balancedHull ℂ complexHyperbolaSet ⊆
              balancedHull ℂ complexHyperbolaSet := by
          rintro ⟨a, b⟩ ⟨⟨u, v⟩, huv, hab⟩
          rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          rw [balancedHull_complexHyperbolaSet] at huv ⊢
          rcases huv with ⟨hp, hl⟩ | h0
          · exact Or.inl ⟨by rwa [mul_comm], by rwa [mul_comm]⟩
          · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
            exact Or.inr rfl
        have hmem : Prod.swap ((0 : ℂ), z) ∈ closure (balancedHull ℂ complexHyperbolaSet) :=
          (closure_mono hswap) <|
            (image_closure_subset_closure_image continuous_swap)
              ⟨((0 : ℂ), z), mem_closure_balancedHull_complexHyperbolaSet_zero_left, rfl⟩
        exact hmem
    · exact subset_closure (by rw [balancedHull_complexHyperbolaSet]; exact Or.inl ⟨hpos, hle⟩)

/-- Complex non-commutativity witness: for the closed complex hyperbola
$A = \{zw = 1\} \subset \mathbb{C}^2$, $\mathrm{ch}(\overline{A}) \neq
\overline{\mathrm{ch}(A)}$. -/
theorem balancedHull_closure_ne_closure_balancedHull_complexHyperbolaSet :
    balancedHull ℂ (closure complexHyperbolaSet) ≠
      closure (balancedHull ℂ complexHyperbolaSet) := by
  intro h
  have hmem : ((1 : ℂ), (0 : ℂ)) ∈ closure (balancedHull ℂ complexHyperbolaSet) := by
    rw [closure_balancedHull_complexHyperbolaSet]
    simp
  rw [← h, isClosed_complexHyperbolaSet.closure_eq, balancedHull_complexHyperbolaSet] at hmem
  rcases hmem with ⟨hpos, _⟩ | h0
  · simp at hpos
  · exact one_ne_zero (congr_arg Prod.fst h0)

/-- Non-vacuity witness: `EuclideanSpace ℂ (Fin 2)` is a complex locally convex space. -/
theorem locallyConvexSpace_complex_euclideanSpace_two :
    LocallyConvexSpace ℂ (EuclideanSpace ℂ (Fin 2)) :=
  LocallyConvexSpace.of_real

/-- Non-vacuity witness: the closed unit ball in `EuclideanSpace ℂ (Fin 2)` is closed, absorbing,
and absolutely convex over $\mathbb{C}$. -/
theorem absConvex_closedBall_complex_euclideanSpace :
    IsClosed (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1) ∧
      AbsConvex ℂ (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1) ∧
      Absorbent ℂ (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  refine ⟨Metric.isClosed_closedBall, ⟨?_, ?_⟩, ?_⟩
  · rw [balanced_iff_smul_mem]
    intro a ha x hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg x) ha).trans hx
  · exact convex_RCLike_iff_convex_real.mpr (convex_closedBall 0 1)
  · exact absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 zero_lt_one)

/-- Non-vacuity witness: the infinite-dimensional complex sequence space $\mathbb{C}^{\mathbb{N}}$
with the product topology is a complex locally convex (and polynormable) topological vector
space. -/
theorem locallyConvexSpace_complex_seqSpace :
    LocallyConvexSpace ℂ (ℕ → ℂ) ∧ PolynormableSpace ℂ (ℕ → ℂ) := by
  have hlc : LocallyConvexSpace ℂ (ℕ → ℂ) := LocallyConvexSpace.of_real
  exact ⟨hlc, ((locallyConvexSpace_tfae ℂ (ℕ → ℂ)).out 1 8).mp hlc⟩

end CounterexamplesAndWitnesses
