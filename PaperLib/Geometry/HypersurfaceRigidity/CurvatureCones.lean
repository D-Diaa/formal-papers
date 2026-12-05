module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Curvature Cones, Symmetric Curvature Operators, and Gårding Admissibility

Euclidean cone geometry and symmetric curvature operator theory on principal-curvature tuples in
`EuclideanSpace ℝ (Fin m)`: the ordered cone `orderedTupleSet`, positive orthant `positiveOrthant`,
normalized mean curvature `normalizedMeanCurvatureFun`, elementary symmetric curvatures
`higherOrderCurvature` (`Hᵣ`) and positively `1`-homogeneous roots `higherOrderCurvatureRoot`
(`Hᵣ^{1/r}`), the Lorentz cone `lorentzCone` (`Γ₂`), Gårding components `gardingPositiveComponent`,
and the admissible curvature class `IsAdmissibleCurvatureFun` (`IsAdmissibleCurvatureTypeI` and
`IsAdmissibleCurvatureTypeII`, requiring openness of `Γ`, continuity on `closure Γ`, vanishing on
`frontier Γ`, and strict coordinate ellipticity on `Γ`), with admissibility of `H`, `H₁`, `H₂^{1/2}`
and sharpness counterexamples.

## Main declarations

* `HypersurfaceRigidity.orderedTupleSet`, `HypersurfaceRigidity.positiveOrthant`,
  `HypersurfaceRigidity.convex_orderedTupleSet`, `HypersurfaceRigidity.convex_positiveOrthant`,
  `HypersurfaceRigidity.zero_mem_frontier_positiveOrthant`.
* `HypersurfaceRigidity.normalizedMeanCurvatureFun`, `HypersurfaceRigidity.higherOrderCurvature`,
  `HypersurfaceRigidity.higherOrderCurvatureRoot`,
  `HypersurfaceRigidity.higherOrderCurvature_two_eq`,
  `HypersurfaceRigidity.concaveOn_higherOrderCurvatureRoot_one`,
  `HypersurfaceRigidity.concaveOn_higherOrderCurvatureRoot_self`.
* `HypersurfaceRigidity.lorentzCone`, `HypersurfaceRigidity.mem_lorentzCone_iff_norm_lt_sum`,
  `HypersurfaceRigidity.convex_lorentzCone`, `HypersurfaceRigidity.gardingPositiveComponent`,
  `HypersurfaceRigidity.concaveOn_higherOrderCurvatureRoot_two`,
  `HypersurfaceRigidity.lorentzCone_eq_gardingPositiveComponent`.
* `HypersurfaceRigidity.IsAdmissibleCurvatureTypeI`,
  `HypersurfaceRigidity.IsAdmissibleCurvatureTypeII`,
  `HypersurfaceRigidity.IsAdmissibleCurvatureFun`,
  `HypersurfaceRigidity.higherOrderCurvature_perm`,
  `HypersurfaceRigidity.higherOrderCurvatureRoot_perm`,
  `HypersurfaceRigidity.isAdmissibleCurvatureFun_normalizedMeanCurvatureFun`,
  `HypersurfaceRigidity.isAdmissibleCurvatureFun_higherOrderCurvatureRoot_one`,
  `HypersurfaceRigidity.isAdmissibleCurvatureFun_higherOrderCurvatureRoot_two`,
  `HypersurfaceRigidity.not_isAdmissibleCurvatureFun_zero`,
  `HypersurfaceRigidity.not_isAdmissibleCurvatureFun_const`,
  `HypersurfaceRigidity.higherOrderCurvatureRoot_two_not_differentiableAt_zero`,
  `HypersurfaceRigidity.not_isAdmissibleCurvatureTypeII_jump_on_positiveOrthant`,
  `HypersurfaceRigidity.not_isAdmissibleCurvatureTypeII_asymmetric_linear`.
-/

public section

namespace HypersurfaceRigidity

private lemma continuous_sum_coord (m : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, x i) :=
  (ContDiff.sum (n := (1 : ℕ)) fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).continuous

/-! ### Ordered Principal-Curvature Cone and Positive Orthant -/

/-- The closed convex cone of nondecreasing real $m$-tuples $\{x : x_1 \le \dots \le x_m\}$. -/
def orderedTupleSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {x | Monotone x}

@[simp, grind =] theorem mem_orderedTupleSet_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ orderedTupleSet m ↔ Monotone x := by rfl

/-- The cone `orderedTupleSet m` of nondecreasing tuples is closed. -/
theorem isClosed_orderedTupleSet (m : ℕ) : IsClosed (orderedTupleSet m) := by
  have heq : orderedTupleSet m =
      ⋂ (i : Fin m) (j : Fin m), {x : EuclideanSpace ℝ (Fin m) | i ≤ j → x i ≤ x j} := by
    ext x; simp [orderedTupleSet, Monotone]
  rw [heq]; refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  by_cases hij : i ≤ j
  · simpa [hij] using isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  · simp [hij]

/-- The ordered tuple cone `orderedTupleSet m` is convex. -/
theorem convex_orderedTupleSet (m : ℕ) : Convex ℝ (orderedTupleSet m) :=
  fun _ hx _ hy _ _ ha hb _ _ _ hij ↦
    add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hb)

/-- The all-ones tuple belongs to `orderedTupleSet m`. -/
theorem ones_mem_orderedTupleSet (m : ℕ) :
    WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) ∈ orderedTupleSet m := fun _ _ _ ↦ le_rfl

/-- For $m \ge 2$, $(1, 0, \dots, 0)$ does not belong to `orderedTupleSet m`. -/
theorem one_zero_notMem_orderedTupleSet {m : ℕ} (hm : 2 ≤ m) :
    EuclideanSpace.single (⟨0, by omega⟩ : Fin m) (1 : ℝ) ∉ orderedTupleSet m := fun h ↦ by
  have hle := h (show (⟨0, by omega⟩ : Fin m) ≤ ⟨1, hm⟩ by simp [Fin.le_def])
  simp only [PiLp.single_apply, Fin.ext_iff, Nat.one_ne_zero, ↓reduceIte] at hle; linarith

/-- The open positive orthant $\mathbb{R}_+^m = \{x \in \mathbb{R}^m : \forall i, x_i > 0\}$. -/
def positiveOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, 0 < x i}

@[simp, grind =] theorem mem_positiveOrthant_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ positiveOrthant m ↔ ∀ i : Fin m, 0 < x i := by rfl

/-- Coordinatewise decidability of membership in `positiveOrthant m`. -/
noncomputable instance instDecidableMemPositiveOrthant (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Decidable (x ∈ positiveOrthant m) :=
  decidable_of_iff (∀ i : Fin m, 0 < x i) mem_positiveOrthant_iff.symm

/-- The positive orthant $\mathbb{R}_+^m$ is open. -/
theorem isOpen_positiveOrthant (m : ℕ) : IsOpen (positiveOrthant m) := by
  have heq : positiveOrthant m = ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | 0 < x i} := by
    ext x; simp [positiveOrthant]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- The positive orthant $\mathbb{R}_+^m$ is convex. -/
theorem convex_positiveOrthant (m : ℕ) : Convex ℝ (positiveOrthant m) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'; simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- The all-ones tuple belongs to $\mathbb{R}_+^m$. -/
theorem ones_mem_positiveOrthant (m : ℕ) :
    WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) ∈ positiveOrthant m := fun _ ↦ zero_lt_one

/-- For $m \ge 1$, the origin does not belong to $\mathbb{R}_+^m$. -/
theorem zero_notMem_positiveOrthant {m : ℕ} (hm : 1 ≤ m) :
    (0 : EuclideanSpace ℝ (Fin m)) ∉ positiveOrthant m := fun h ↦ by simpa using h ⟨0, hm⟩

private lemma exists_mem_positiveOrthant_norm_lt (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ positiveOrthant m, ‖y‖ < δ := by
  set oneVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  have ht : 0 < δ / (‖oneVec‖ + 1) := div_pos hδ (by positivity)
  refine ⟨(δ / (‖oneVec‖ + 1)) • oneVec, fun _ ↦ by simpa [oneVec] using ht, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact (mul_lt_mul_of_pos_left (lt_add_one _) ht).trans_eq
    (div_mul_cancel₀ δ (by positivity : ‖oneVec‖ + 1 ≠ 0))

/-- The origin belongs to the closure of $\mathbb{R}_+^m$. -/
theorem zero_mem_closure_positiveOrthant (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ closure (positiveOrthant m) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hy, hnorm⟩ := exists_mem_positiveOrthant_norm_lt m hε
  exact ⟨y, hy, by simpa [dist_zero_left] using hnorm⟩

/-- For $m \ge 1$, the origin lies on the topological frontier of $\mathbb{R}_+^m$. -/
theorem zero_mem_frontier_positiveOrthant {m : ℕ} (hm : 1 ≤ m) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ frontier (positiveOrthant m) :=
  ⟨zero_mem_closure_positiveOrthant m, fun h ↦ zero_notMem_positiveOrthant hm (interior_subset h)⟩

/-! ### Normalized Mean Curvature Function -/

/-- The normalized mean curvature operator $H(x) = \frac{1}{m} \sum_{i=1}^m x_i$. -/
noncomputable def normalizedMeanCurvatureFun (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin m, x i) / (m : ℝ)

/-- Definitional formula for `normalizedMeanCurvatureFun`. -/
theorem normalizedMeanCurvatureFun_def (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    normalizedMeanCurvatureFun m x = (∑ i : Fin m, x i) / (m : ℝ) := by rfl

@[simp, grind =] theorem normalizedMeanCurvatureFun_zero (m : ℕ) :
    normalizedMeanCurvatureFun m 0 = 0 := by simp [normalizedMeanCurvatureFun]

@[simp] theorem normalizedMeanCurvatureFun_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    normalizedMeanCurvatureFun m (WithLp.toLp 2 (fun _ : Fin m ↦ c)) = c := by
  simp [normalizedMeanCurvatureFun, Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]

/-- Linear scaling of normalized mean curvature: $H(c x) = c H(x)$. -/
theorem normalizedMeanCurvatureFun_smul (m : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    normalizedMeanCurvatureFun m (c • x) = c * normalizedMeanCurvatureFun m x := by
  simp only [normalizedMeanCurvatureFun_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_div_assoc]

/-- On $\mathbb{R}_+^m$, normalized mean curvature is strictly positive whenever $m \ge 1$. -/
theorem normalizedMeanCurvatureFun_pos_of_mem_positiveOrthant {m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ positiveOrthant m) :
    0 < normalizedMeanCurvatureFun m x :=
  div_pos (Finset.sum_pos (fun i _ ↦ hx i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩) (Nat.cast_pos.mpr hm)

/-- Normalized mean curvature is concave (linear) on every convex set. -/
theorem concaveOn_normalizedMeanCurvatureFun (m : ℕ) {s : Set (EuclideanSpace ℝ (Fin m))}
    (hs : Convex ℝ s) : ConcaveOn ℝ s (normalizedMeanCurvatureFun m) := by
  refine ⟨hs, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [normalizedMeanCurvatureFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]; exact le_of_eq (by ring)

/-- Normalized mean curvature is smooth of every order $k$. -/
theorem contDiff_normalizedMeanCurvatureFun (m : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (normalizedMeanCurvatureFun m) :=
  (ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div_const (m : ℝ)

/-! ### Higher-Order Elementary Symmetric Curvatures $H_r$ and Roots $H_r^{1/r}$ -/

/-- The $r$-th elementary symmetric curvature operator $H_r(x)$. -/
noncomputable def higherOrderCurvature (m r : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Multiset.esymm (Finset.univ.val.map fun i : Fin m ↦ x i) r

/-- Expansion of $H_r(x)$ as the sum of products over $r$-element subsets of `Fin m`. -/
theorem higherOrderCurvature_eq_sum_powersetCard (m r : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvature m r x =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ i ∈ s, x i := by
  simpa [higherOrderCurvature] using Finset.esymm_map_val (fun i : Fin m ↦ x i) Finset.univ r

@[simp, grind =] theorem higherOrderCurvature_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvature m 0 x = 1 := by simp [higherOrderCurvature]

@[simp, grind =] theorem higherOrderCurvature_one (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvature m 1 x = ∑ i : Fin m, x i := by
  rw [higherOrderCurvature_eq_sum_powersetCard, Finset.powersetCard_one]; simp

/-- The top-degree elementary symmetric curvature $H_m(x)$ equals $\prod_{i=1}^m x_i$. -/
theorem higherOrderCurvature_self (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvature m m x = ∏ i : Fin m, x i := by
  rw [higherOrderCurvature_eq_sum_powersetCard, show (Finset.univ : Finset (Fin m)).powersetCard m =
    {Finset.univ} by simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m)),
    Finset.sum_singleton]

/-- Homogeneity of degree $r$: $H_r(c x) = c^r H_r(x)$. -/
theorem higherOrderCurvature_smul (m r : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvature m r (c • x) = c ^ r * higherOrderCurvature m r x := by
  rw [higherOrderCurvature_eq_sum_powersetCard, higherOrderCurvature_eq_sum_powersetCard,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by
    simp [Finset.prod_mul_distrib, (Finset.mem_powersetCard.mp hs).2]

/-- On $\mathbb{R}_+^m$, $H_r(x) > 0$ whenever $r \le m$. -/
theorem higherOrderCurvature_pos_of_mem_positiveOrthant {m r : ℕ} (hr : r ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ positiveOrthant m) :
    0 < higherOrderCurvature m r x := by
  rw [higherOrderCurvature_eq_sum_powersetCard]
  exact Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun i _ ↦ hx i)
    (Finset.powersetCard_nonempty.mpr (by simpa using hr))

/-- Evaluation of $H_r$ on $(c, \dots, c)$ gives $\binom{m}{r} c^r$. -/
theorem higherOrderCurvature_const (m r : ℕ) (c : ℝ) :
    higherOrderCurvature m r (WithLp.toLp 2 (fun _ : Fin m ↦ c)) = (m.choose r : ℝ) * c ^ r := by
  rw [higherOrderCurvature_eq_sum_powersetCard, Finset.sum_congr rfl fun _ hs ↦ show
    (∏ i ∈ _, (WithLp.toLp 2 (fun _ : Fin m ↦ c)) i) = c ^ r by
      simp [(Finset.mem_powersetCard.mp hs).2]]
  simp [nsmul_eq_mul]

private lemma two_mul_sum_powersetCard_two {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    2 * ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, f i = (∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset ι).card < 2)]
  | insert a s ha ih =>
    rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image]
    · have h1 : ∑ t ∈ s.powersetCard 1, ∏ i ∈ insert a t, f i = f a * ∑ i ∈ s, f i := by
        rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [show a ≠ i from fun h ↦ ha (h ▸ hi)]
      rw [h1, mul_add, ih, Finset.sum_insert ha, Finset.sum_insert ha]; ring
    · intro t₁ ht₁ t₂ ht₂ h
      have ha₁ : a ∉ t₁ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 hmem)
      have ha₂ : a ∉ t₂ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 hmem)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (·.erase a) h
    · rw [Finset.disjoint_left]; intro _ hu₁ hu₂; rcases Finset.mem_image.mp hu₂ with ⟨t, _, rfl⟩
      exact ha ((Finset.mem_powersetCard.mp hu₁).1 (Finset.mem_insert_self a t))

/-- Newton quadratic identity $2 H_2(x) = (\sum_{i=1}^m x_i)^2 - \|x\|^2$. -/
theorem higherOrderCurvature_two_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    2 * higherOrderCurvature m 2 x = (∑ i : Fin m, x i) ^ 2 - ‖x‖ ^ 2 := by
  rw [higherOrderCurvature_eq_sum_powersetCard, two_mul_sum_powersetCard_two,
    EuclideanSpace.norm_sq_eq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Every elementary symmetric curvature $H_r$ is smooth of arbitrary order $k$. -/
theorem contDiff_higherOrderCurvature (m r : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (higherOrderCurvature m r) := by
  rw [show higherOrderCurvature m r =
      fun x ↦ ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ i ∈ s, x i from
    funext (higherOrderCurvature_eq_sum_powersetCard m r)]
  exact ContDiff.sum fun _ _ ↦ contDiff_prod fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Permutation invariance of the elementary symmetric curvature $H_r$. -/
theorem higherOrderCurvature_perm (m r : ℕ) (σ : Equiv.Perm (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvature m r (WithLp.toLp 2 (x.ofLp ∘ σ)) = higherOrderCurvature m r x := by
  have hmap : Finset.univ.val.map (x.ofLp ∘ σ) =
      Finset.univ.val.map x.ofLp := by
    rw [← Multiset.map_map, show Finset.univ.val.map σ = Finset.univ.val from
      congrArg Finset.val (Finset.map_univ_equiv σ)]
  simpa [higherOrderCurvature, Function.comp_def] using congrArg (fun s ↦ Multiset.esymm s r) hmap

/-- The $r$-th root $H_r(x)^{1/r}$ of the degree-$r$ elementary symmetric curvature. -/
noncomputable def higherOrderCurvatureRoot (m r : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (higherOrderCurvature m r x) ^ ((1 : ℝ) / (r : ℝ))

/-- Definitional formula for `higherOrderCurvatureRoot`. -/
theorem higherOrderCurvatureRoot_def (m r : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvatureRoot m r x = (higherOrderCurvature m r x) ^ ((1 : ℝ) / (r : ℝ)) := by rfl

/-- Permutation invariance of the root curvature operator $H_r^{1/r}$. -/
theorem higherOrderCurvatureRoot_perm (m r : ℕ) (σ : Equiv.Perm (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvatureRoot m r (WithLp.toLp 2 (x.ofLp ∘ σ)) =
      higherOrderCurvatureRoot m r x := by
  rw [higherOrderCurvatureRoot_def, higherOrderCurvatureRoot_def, higherOrderCurvature_perm]

/-- Raising $H_r(x)^{1/r}$ to the $r$-th power yields $H_r(x)$ for $r \ge 1$ and $H_r(x) \ge 0$. -/
theorem higherOrderCurvatureRoot_pow {m r : ℕ} (hr1 : 1 ≤ r) {x : EuclideanSpace ℝ (Fin m)}
    (hx : 0 ≤ higherOrderCurvature m r x) :
    (higherOrderCurvatureRoot m r x) ^ r = higherOrderCurvature m r x := by
  rw [higherOrderCurvatureRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul hx,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- Positive $1$-homogeneity: $H_r(c x)^{1/r} = c \, H_r(x)^{1/r}$ for $r \ge 1, c \ge 0,
H_r(x) \ge 0$. -/
theorem higherOrderCurvatureRoot_smul {m r : ℕ} (hr1 : 1 ≤ r) {c : ℝ} (hc : 0 ≤ c)
    {x : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ higherOrderCurvature m r x) :
    higherOrderCurvatureRoot m r (c • x) = c * higherOrderCurvatureRoot m r x := by
  rw [higherOrderCurvatureRoot_def, higherOrderCurvature_smul, Real.mul_rpow (pow_nonneg hc r) hx,
    ← Real.rpow_natCast c r, ← Real.rpow_mul hc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
    ← higherOrderCurvatureRoot_def]

/-- Positive $1$-homogeneity of $H_r^{1/r}$ on $\mathbb{R}_+^m$ for $1 \le r \le m$, $c \ge 0$. -/
theorem higherOrderCurvatureRoot_smul_of_mem_positiveOrthant {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ positiveOrthant m) :
    higherOrderCurvatureRoot m r (c • x) = c * higherOrderCurvatureRoot m r x :=
  higherOrderCurvatureRoot_smul hr1 hc (higherOrderCurvature_pos_of_mem_positiveOrthant hrm hx).le

/-- On $\mathbb{R}_+^m$, $H_r(x)^{1/r} > 0$ for $1 \le r \le m$. -/
theorem higherOrderCurvatureRoot_pos_of_mem_positiveOrthant {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ positiveOrthant m) :
    0 < higherOrderCurvatureRoot m r x := by
  have hH := higherOrderCurvature_pos_of_mem_positiveOrthant hrm hx
  have hpow : 0 < (higherOrderCurvatureRoot m r x) ^ r := by
    rwa [higherOrderCurvatureRoot_pow hr1 hH.le]
  refine lt_of_le_of_ne (Real.rpow_nonneg hH.le _) fun h0 ↦ ?_
  rw [← h0, zero_pow (by omega : r ≠ 0)] at hpow; exact lt_irrefl 0 hpow

@[simp, grind =] theorem higherOrderCurvatureRoot_one (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvatureRoot m 1 x = ∑ i : Fin m, x i := by simp [higherOrderCurvatureRoot]

/-- Identification $H_2(x)^{1/2} = \sqrt{H_2(x)}$ for every $x \in \mathbb{R}^m$. -/
theorem higherOrderCurvatureRoot_two_eq_sqrt (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    higherOrderCurvatureRoot m 2 x = Real.sqrt (higherOrderCurvature m 2 x) := by
  rw [higherOrderCurvatureRoot_def, Real.sqrt_eq_rpow]; norm_num

/-- Global continuity of $H_2^{1/2}$ on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_higherOrderCurvatureRoot_two (m : ℕ) :
    Continuous (higherOrderCurvatureRoot m 2) := by
  rw [show higherOrderCurvatureRoot m 2 = Real.sqrt ∘ higherOrderCurvature m 2 from
    funext (higherOrderCurvatureRoot_two_eq_sqrt m)]
  exact Real.continuous_sqrt.comp (contDiff_higherOrderCurvature m 2 (k := (0 : ℕ))).continuous

/-- $H_1^{1/1}$ is concave (linear) on every convex subset of `EuclideanSpace ℝ (Fin m)`. -/
theorem concaveOn_higherOrderCurvatureRoot_one (m : ℕ) {s : Set (EuclideanSpace ℝ (Fin m))}
    (hs : Convex ℝ s) : ConcaveOn ℝ s (higherOrderCurvatureRoot m 1) := by
  refine ⟨hs, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [higherOrderCurvatureRoot_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]; exact le_rfl

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Geometric mean $H_m(x)^{1/m} = (\prod_{i=1}^m x_i)^{1/m}$ is concave on $\mathbb{R}_+^m$ for
$m \ge 1$. -/
theorem concaveOn_higherOrderCurvatureRoot_self {m : ℕ} (hm : 1 ≤ m) :
    ConcaveOn ℝ (positiveOrthant m) (higherOrderCurvatureRoot m m) := by
  refine ⟨convex_positiveOrthant m, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set z : EuclideanSpace ℝ (Fin m) := a • x + b • y
  have hz : z ∈ positiveOrthant m := convex_positiveOrthant m hx hy ha hb hab
  have hpz : 0 < ∏ i : Fin m, z i := Finset.prod_pos fun i _ ↦ hz i
  have hPz : 0 < (∏ i : Fin m, z i) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hpz _
  have hratio : ∀ u ∈ positiveOrthant m,
      (∏ i : Fin m, u i) ^ ((1 : ℝ) / (m : ℝ)) / (∏ i : Fin m, z i) ^ ((1 : ℝ) / (m : ℝ)) ≤
        ∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * (u i / z i) := fun u hu ↦ by
    rw [← Real.div_rpow (Finset.prod_pos fun i _ ↦ hu i).le hpz.le, ← Finset.prod_div_distrib,
      finset_prod_rpow_eq _ _ _ fun i _ ↦ div_nonneg (hu i).le (hz i).le]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ _ (fun i ↦ u i / z i)
      (fun _ _ ↦ by positivity) (by simp [hm_ne]) fun i _ ↦ div_nonneg (hu i).le (hz i).le
  have hcomb : a * ((∏ i : Fin m, x i) ^ ((1 : ℝ) / (m : ℝ)) /
        (∏ i : Fin m, z i) ^ ((1 : ℝ) / (m : ℝ))) +
      b * ((∏ i : Fin m, y i) ^ ((1 : ℝ) / (m : ℝ)) /
        (∏ i : Fin m, z i) ^ ((1 : ℝ) / (m : ℝ))) ≤ 1 := by
    calc _ ≤ a * (∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * (x i / z i)) +
            b * (∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * (y i / z i)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hratio x hx) ha)
            (mul_le_mul_of_nonneg_left (hratio y hy) hb)
      _ = ∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) * ((a * x i + b * y i) / z i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ _i : Fin m, ((1 : ℝ) / (m : ℝ)) * 1 := Finset.sum_congr rfl fun i _ ↦ by
          rw [show a * x i + b * y i = z i from rfl, div_self (hz i).ne']
      _ = 1 := by simp [hm_ne]
  have hsc := mul_le_mul_of_nonneg_right hcomb hPz.le
  rw [one_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hPz.ne', mul_assoc,
    div_mul_cancel₀ _ hPz.ne'] at hsc
  simpa only [higherOrderCurvatureRoot_def, higherOrderCurvature_self, smul_eq_mul] using hsc

/-! ### The Lorentz Cone $\Gamma_2$ and Concavity of $H_2^{1/2}$ -/

/-- Open positive Lorentz cone $\Gamma_2 = \{x \in \mathbb{R}^m : \sum_i x_i > 0, H_2(x) > 0\}$. -/
def lorentzCone (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | 0 < ∑ i : Fin m, x i ∧ 0 < higherOrderCurvature m 2 x}

@[simp, grind =] theorem mem_lorentzCone_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ lorentzCone m ↔ 0 < ∑ i : Fin m, x i ∧ 0 < higherOrderCurvature m 2 x := by rfl

/-- The Lorentz cone $\Gamma_2$ is open. -/
theorem isOpen_lorentzCone (m : ℕ) : IsOpen (lorentzCone m) :=
  (isOpen_lt continuous_const (continuous_sum_coord m)).inter
    (isOpen_lt continuous_const (contDiff_higherOrderCurvature m 2 (k := (0 : ℕ))).continuous)

/-- Euclidean norm characterization: $x \in \Gamma_2 \iff \|x\| < \sum_{i=1}^m x_i$. -/
theorem mem_lorentzCone_iff_norm_lt_sum {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ lorentzCone m ↔ ‖x‖ < ∑ i : Fin m, x i := by
  refine ⟨fun ⟨hsum, hH2⟩ ↦ ?_, fun hlt ↦ ⟨lt_of_le_of_lt (norm_nonneg x) hlt,
    by nlinarith [higherOrderCurvature_two_eq m x, norm_nonneg x]⟩⟩
  nlinarith [higherOrderCurvature_two_eq m x, norm_nonneg x]

/-- For $m \ge 2$, $\mathbb{R}_+^m \subseteq \Gamma_2$. -/
theorem positiveOrthant_subset_lorentzCone {m : ℕ} (hm : 2 ≤ m) :
    positiveOrthant m ⊆ lorentzCone m := fun _ hx ↦
  ⟨Finset.sum_pos (fun i _ ↦ hx i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩,
    higherOrderCurvature_pos_of_mem_positiveOrthant hm hx⟩

/-- The zero tuple does not belong to $\Gamma_2$. -/
theorem zero_notMem_lorentzCone (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∉ lorentzCone m := fun h ↦ by simpa using h.1

/-- The Lorentz cone $\Gamma_2$ is convex. -/
theorem convex_lorentzCone (m : ℕ) : Convex ℝ (lorentzCone m) := by
  intro x hx y hy a b ha hb hab; rw [mem_lorentzCone_iff_norm_lt_sum] at hx hy ⊢
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [show ∑ i : Fin m, (a • x + b • y) i = a * (∑ i, x i) + b * (∑ i, y i) by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'; linarith
  · exact lt_of_le_of_lt htri
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha') (mul_le_mul_of_nonneg_left hy.le hb))

/-- Boundary degeneracy of $H_2^{1/2}$ on $\partial\Gamma_2$. -/
theorem higherOrderCurvatureRoot_two_eq_zero_of_frontier {m : ℕ}
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ frontier (lorentzCone m)) :
    higherOrderCurvatureRoot m 2 z = 0 := by
  rw [(isOpen_lorentzCone m).frontier_eq] at hz
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin m) |
      0 ≤ ∑ i : Fin m, x i ∧ 0 ≤ higherOrderCurvature m 2 x} :=
    (isClosed_le continuous_const (continuous_sum_coord m)).inter
      (isClosed_le continuous_const (contDiff_higherOrderCurvature m 2 (k := (0 : ℕ))).continuous)
  have hsub : lorentzCone m ⊆ {x : EuclideanSpace ℝ (Fin m) |
      0 ≤ ∑ i : Fin m, x i ∧ 0 ≤ higherOrderCurvature m 2 x} := fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  obtain ⟨hsum_nonneg, hH2_nonneg⟩ := closure_minimal hsub hclosed hz.1
  have hH2_zero : higherOrderCurvature m 2 z = 0 := by
    refine le_antisymm ?_ hH2_nonneg; by_contra hlt
    have hsum_zero : ∑ i : Fin m, z i = 0 :=
      le_antisymm (not_lt.mp fun hsum_pos ↦ hz.2 ⟨hsum_pos, not_le.mp hlt⟩) hsum_nonneg
    have h2 := higherOrderCurvature_two_eq m z
    rw [hsum_zero, zero_pow two_ne_zero] at h2; nlinarith [sq_nonneg ‖z‖]
  rw [higherOrderCurvatureRoot_two_eq_sqrt, hH2_zero, Real.sqrt_zero]

/-- $H_2^{1/2}$ is concave on the Lorentz cone $\Gamma_2$. -/
theorem concaveOn_higherOrderCurvatureRoot_two (m : ℕ) :
    ConcaveOn ℝ (lorentzCone m) (higherOrderCurvatureRoot m 2) := by
  refine ⟨convex_lorentzCone m, fun x hx y hy s t hs ht _ ↦ ?_⟩
  simp only [higherOrderCurvatureRoot_two_eq_sqrt, smul_eq_mul]
  set A := ∑ i : Fin m, x i; set B := ‖x‖; set C := ∑ i : Fin m, y i; set D := ‖y‖
  have hBA := mem_lorentzCone_iff_norm_lt_sum.mp hx
  have hDC := mem_lorentzCone_iff_norm_lt_sum.mp hy
  have hHx := hx.2.le; have hHy := hy.2.le
  have h2x := higherOrderCurvature_two_eq m x; have h2y := higherOrderCurvature_two_eq m y
  have hAC_BD : 0 ≤ A * C - B * D := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hlorentz : (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) ≤ (A * C - B * D) ^ 2 := by
    nlinarith [sq_nonneg (A * D - B * C),
      show (A * C - B * D) ^ 2 - (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) = (A * D - B * C) ^ 2 by ring]
  have hsqrt_le : 2 * Real.sqrt (higherOrderCurvature m 2 x * higherOrderCurvature m 2 y) ≤
      A * C - inner ℝ x y := by
    have hmul : (2 * Real.sqrt (higherOrderCurvature m 2 x * higherOrderCurvature m 2 y)) ^ 2 =
        (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hHx hHy), ← h2x, ← h2y]; ring
    have hle1 : 2 * Real.sqrt (higherOrderCurvature m 2 x * higherOrderCurvature m 2 y) ≤
        A * C - B * D := by
      nlinarith [Real.sqrt_nonneg (higherOrderCurvature m 2 x * higherOrderCurvature m 2 y)]
    linarith [real_inner_le_norm x y]
  have hcomb_eq : 2 * higherOrderCurvature m 2 (s • x + t • y) =
      s ^ 2 * (A ^ 2 - B ^ 2) + t ^ 2 * (C ^ 2 - D ^ 2) + 2 * s * t * (A * C - inner ℝ x y) := by
    have hsum : ∑ i : Fin m, (s • x + t • y) i = s * A + t * C := by
      simp [A, C, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hnorm : ‖s • x + t • y‖ ^ 2 = s ^ 2 * B ^ 2 + 2 * s * t * inner ℝ x y + t ^ 2 * D ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
        inner_smul_left, inner_smul_right]; simp only [conj_trivial, B, D]; ring
    rw [higherOrderCurvature_two_eq, hsum, hnorm]; ring
  refine Real.le_sqrt_of_sq_le ?_
  have hLHS : 2 * (s * Real.sqrt (higherOrderCurvature m 2 x) +
        t * Real.sqrt (higherOrderCurvature m 2 y)) ^ 2 =
      s ^ 2 * (2 * higherOrderCurvature m 2 x) + t ^ 2 * (2 * higherOrderCurvature m 2 y) +
        2 * s * t * (2 * Real.sqrt (higherOrderCurvature m 2 x * higherOrderCurvature m 2 y)) := by
    rw [Real.sqrt_mul hHx]; nlinarith [Real.sq_sqrt hHx, Real.sq_sqrt hHy]
  nlinarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 2 * s * t)]

/-! ### Gårding Positive Component and Admissible Curvature Operators -/

/-- Gårding positive component $\Gamma$ of $\{x \in \mathbb{R}^m : f(x) > 0\}$ through
$(1, \dots, 1)$. -/
noncomputable def gardingPositiveComponent (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  connectedComponentIn {x | 0 < f x} (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)))

/-- Definitional formula for `gardingPositiveComponent`. -/
theorem gardingPositiveComponent_def (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    gardingPositiveComponent m f =
      connectedComponentIn {x | 0 < f x} (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))) := by rfl

/-- Any function positive on $\mathbb{R}_+^m$ contains $\mathbb{R}_+^m$ in its Gårding component. -/
theorem positiveOrthant_subset_gardingPositiveComponent {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ x ∈ positiveOrthant m, 0 < f x) :
    positiveOrthant m ⊆ gardingPositiveComponent m f :=
  (convex_positiveOrthant m).isPreconnected.subset_connectedComponentIn
    (ones_mem_positiveOrthant m) hf

/-- For $m \ge 2$, $\Gamma_2$ coincides with the Gårding positive component of $H_2^{1/2}$. -/
theorem lorentzCone_eq_gardingPositiveComponent {m : ℕ} (hm : 2 ≤ m) :
    lorentzCone m = gardingPositiveComponent m (higherOrderCurvatureRoot m 2) := by
  have hpos_eq : {x : EuclideanSpace ℝ (Fin m) | 0 < higherOrderCurvatureRoot m 2 x} =
      {x : EuclideanSpace ℝ (Fin m) | 0 < higherOrderCurvature m 2 x} := by
    ext x; simp [higherOrderCurvatureRoot_two_eq_sqrt]
  rw [gardingPositiveComponent_def, hpos_eq]
  set oneVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  have hone : oneVec ∈ lorentzCone m :=
    positiveOrthant_subset_lorentzCone hm (ones_mem_positiveOrthant m)
  apply Set.Subset.antisymm
  · exact (convex_lorentzCone m).isPreconnected.subset_connectedComponentIn hone fun _ hx ↦ hx.2
  · intro x hx
    have hxH2 : 0 < higherOrderCurvature m 2 x := connectedComponentIn_subset _ _ hx
    refine ⟨?_, hxH2⟩; by_contra hnotpos
    have hsum_lt : ∑ i : Fin m, x i < 0 := lt_of_le_of_ne (not_lt.mp hnotpos) fun h0 ↦ by
      have h2 := higherOrderCurvature_two_eq m x
      rw [h0, zero_pow two_ne_zero] at h2; nlinarith [sq_nonneg ‖x‖]
    have hpre : IsPreconnected ((fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, y i) ''
        connectedComponentIn {y | 0 < higherOrderCurvature m 2 y} oneVec) :=
      isPreconnected_connectedComponentIn.image _ (continuous_sum_coord m).continuousOn
    rcases hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨oneVec, mem_connectedComponentIn hone.2, rfl⟩
        ⟨hsum_lt.le, hone.1.le⟩ with ⟨z, hz, hz0⟩
    have hzH2 : 0 < higherOrderCurvature m 2 z := connectedComponentIn_subset _ _ hz
    have h2z := higherOrderCurvature_two_eq m z
    rw [show ∑ i : Fin m, z i = 0 from hz0, zero_pow two_ne_zero] at h2z; nlinarith [sq_nonneg ‖z‖]

/-- Type-I admissible curvature operator: normalized mean curvature $H$ in dimension $m \ge 1$. -/
def IsAdmissibleCurvatureTypeI (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  1 ≤ m ∧ f = normalizedMeanCurvatureFun m

@[simp, grind =] theorem isAdmissibleCurvatureTypeI_iff {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsAdmissibleCurvatureTypeI m f ↔ 1 ≤ m ∧ f = normalizedMeanCurvatureFun m := by rfl

/-- Type-II (Caffarelli–Nirenberg–Spruck / Gårding) admissible curvature operator in dimension
$m \ge 1$: symmetric under coordinate permutations, positive on $\mathbb{R}_+^m$, with an open
Gårding component $\Gamma$ on which $f$ is $C^2$, concave, and strictly coordinate-elliptic,
continuous on $\overline{\Gamma}$, and vanishing on $\partial\Gamma$. -/
def IsAdmissibleCurvatureTypeII (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  1 ≤ m ∧
    (∀ (σ : Equiv.Perm (Fin m)) (x : EuclideanSpace ℝ (Fin m)),
      f (WithLp.toLp 2 (x.ofLp ∘ σ)) = f x) ∧
    (∀ x ∈ positiveOrthant m, 0 < f x) ∧
    IsOpen (gardingPositiveComponent m f) ∧
    ContDiffOn ℝ 2 f (gardingPositiveComponent m f) ∧
    ConcaveOn ℝ (gardingPositiveComponent m f) f ∧
    ContinuousOn f (closure (gardingPositiveComponent m f)) ∧
    (∀ z ∈ frontier (gardingPositiveComponent m f), f z = 0) ∧
    (∀ x ∈ gardingPositiveComponent m f, ∀ i : Fin m,
      0 < fderiv ℝ f x (EuclideanSpace.single i 1))

@[simp, grind =] theorem isAdmissibleCurvatureTypeII_iff {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsAdmissibleCurvatureTypeII m f ↔
      1 ≤ m ∧
        (∀ (σ : Equiv.Perm (Fin m)) (x : EuclideanSpace ℝ (Fin m)),
          f (WithLp.toLp 2 (x.ofLp ∘ σ)) = f x) ∧
        (∀ x ∈ positiveOrthant m, 0 < f x) ∧ IsOpen (gardingPositiveComponent m f) ∧
        ContDiffOn ℝ 2 f (gardingPositiveComponent m f) ∧
        ConcaveOn ℝ (gardingPositiveComponent m f) f ∧
        ContinuousOn f (closure (gardingPositiveComponent m f)) ∧
        (∀ z ∈ frontier (gardingPositiveComponent m f), f z = 0) ∧
        (∀ x ∈ gardingPositiveComponent m f, ∀ i : Fin m,
          0 < fderiv ℝ f x (EuclideanSpace.single i 1)) := by rfl

/-- Admissible curvature operator class (either Type I or Type II). -/
def IsAdmissibleCurvatureFun (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  IsAdmissibleCurvatureTypeI m f ∨ IsAdmissibleCurvatureTypeII m f

@[simp, grind =] theorem isAdmissibleCurvatureFun_iff {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsAdmissibleCurvatureFun m f ↔
      IsAdmissibleCurvatureTypeI m f ∨ IsAdmissibleCurvatureTypeII m f := by rfl

/-- Every admissible curvature operator requires $m \ge 1$. -/
theorem IsAdmissibleCurvatureFun.one_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsAdmissibleCurvatureFun m f) : 1 ≤ m := by
  rcases hf with h1 | h2; exacts [h1.1, h2.1]

/-- Every admissible curvature operator is invariant under coordinate permutations. -/
theorem IsAdmissibleCurvatureFun.perm {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsAdmissibleCurvatureFun m f) (σ : Equiv.Perm (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    f (WithLp.toLp 2 (x.ofLp ∘ σ)) = f x := by
  rcases hf with ⟨_, rfl⟩ | h2
  · simp only [normalizedMeanCurvatureFun_def]
    exact congrArg (· / (m : ℝ)) (Equiv.sum_comp σ fun i ↦ x i)
  · exact h2.2.1 σ x

/-- Normalized mean curvature is an admissible curvature operator for every $m \ge 1$. -/
theorem isAdmissibleCurvatureFun_normalizedMeanCurvatureFun {m : ℕ} (hm : 1 ≤ m) :
    IsAdmissibleCurvatureFun m (normalizedMeanCurvatureFun m) := Or.inl ⟨hm, rfl⟩

/-- $H_1^{1/1}(x) = \sum_{i=1}^m x_i$ is Type-II admissible (hence admissible) for $m \ge 1$. -/
theorem isAdmissibleCurvatureFun_higherOrderCurvatureRoot_one {m : ℕ} (hm : 1 ≤ m) :
    IsAdmissibleCurvatureFun m (higherOrderCurvatureRoot m 1) := by
  rw [isAdmissibleCurvatureFun_iff]; right; rw [isAdmissibleCurvatureTypeII_iff]
  have hfun : higherOrderCurvatureRoot m 1 = fun x ↦ ∑ i : Fin m, x i :=
    funext (higherOrderCurvatureRoot_one m)
  have hH_open : IsOpen {x : EuclideanSpace ℝ (Fin m) | 0 < ∑ i : Fin m, x i} :=
    isOpen_lt continuous_const (continuous_sum_coord m)
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin m) | 0 < ∑ i : Fin m, x i} := by
    intro x hx y hy a b ha hb hab; change 0 < ∑ i : Fin m, (a • x + b • y) i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  have hone : WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) ∈
      {x : EuclideanSpace ℝ (Fin m) | 0 < ∑ i : Fin m, x i} := by
    change 0 < ∑ _i : Fin m, (1 : ℝ); simp [Nat.cast_pos.mpr hm]
  have hcomp : gardingPositiveComponent m (higherOrderCurvatureRoot m 1) =
      {x : EuclideanSpace ℝ (Fin m) | 0 < ∑ i : Fin m, x i} := by
    rw [gardingPositiveComponent_def, hfun]; exact hconv.isPreconnected.connectedComponentIn hone
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin m),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, y j)
        (∑ j : Fin m, EuclideanSpace.proj (𝕜 := ℝ) j) x := fun _ ↦
    HasFDerivAt.fun_sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  refine ⟨hm, higherOrderCurvatureRoot_perm m 1, fun _ hx ↦ ?_, by rwa [hcomp], ?_,
    by rw [hcomp]; exact concaveOn_higherOrderCurvatureRoot_one m hconv,
    by rw [hfun]; exact (continuous_sum_coord m).continuousOn, fun z hz ↦ ?_, fun x _ i ↦ ?_⟩
  · rw [higherOrderCurvatureRoot_one]
    exact Finset.sum_pos (fun i _ ↦ hx i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  · rw [hfun]; exact (ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffOn
  · rw [hcomp, hH_open.frontier_eq] at hz
    have hsub : {x : EuclideanSpace ℝ (Fin m) | 0 < ∑ i : Fin m, x i} ⊆
        {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∑ i : Fin m, x i} :=
      fun _ (hx : 0 < ∑ i : Fin m, _) ↦ le_of_lt hx
    have hge := closure_minimal hsub (isClosed_le continuous_const (continuous_sum_coord m)) hz.1
    rw [higherOrderCurvatureRoot_one]; exact le_antisymm (not_lt.mp hz.2) hge
  · rw [hfun, (hderiv x).fderiv]; simp [PiLp.single_apply]

/-- $H_2^{1/2}$ is Type-II admissible (hence admissible) for every $m \ge 2$. -/
theorem isAdmissibleCurvatureFun_higherOrderCurvatureRoot_two {m : ℕ} (hm : 2 ≤ m) :
    IsAdmissibleCurvatureFun m (higherOrderCurvatureRoot m 2) := by
  rw [isAdmissibleCurvatureFun_iff]; right
  rw [isAdmissibleCurvatureTypeII_iff, ← lorentzCone_eq_gardingPositiveComponent hm]
  have hcomp_fn : higherOrderCurvatureRoot m 2 =
      (fun t : ℝ ↦ t ^ ((1 : ℝ) / (2 : ℝ))) ∘ higherOrderCurvature m 2 := by
    ext y; simp [higherOrderCurvatureRoot_def]
  have hH2_fderiv : ∀ x : EuclideanSpace ℝ (Fin m),
      HasFDerivAt (higherOrderCurvature m 2)
        ((∑ j : Fin m, x j) • (∑ j : Fin m, EuclideanSpace.proj (𝕜 := ℝ) j) -
          ∑ j : Fin m, x j • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
    intro x
    have hfun : higherOrderCurvature m 2 = fun y : EuclideanSpace ℝ (Fin m) ↦
        ((1 : ℝ) / 2) * ((∑ j : Fin m, y j) ^ 2 - ∑ j : Fin m, (y j) ^ 2) := by
      ext y; have h2 := higherOrderCurvature_two_eq m y; rw [EuclideanSpace.norm_sq_eq] at h2
      have hsq : ∑ j : Fin m, ‖y j‖ ^ 2 = ∑ j : Fin m, (y j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      linarith
    rw [hfun]
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, y j)
        (∑ j : Fin m, EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hsq2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, (y j) ^ 2)
        (∑ j : Fin m, (2 • x j ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).pow 2
    convert ((hsum.pow 2).sub hsq2).const_mul ((1 : ℝ) / 2) using 1; ext v
    simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_assoc, ← Finset.mul_sum]; ring
  refine ⟨by omega, higherOrderCurvatureRoot_perm m 2,
    fun _ hx ↦ higherOrderCurvatureRoot_pos_of_mem_positiveOrthant (by omega) hm hx,
    isOpen_lorentzCone m, ?_, concaveOn_higherOrderCurvatureRoot_two m,
    (continuous_higherOrderCurvatureRoot_two m).continuousOn,
    fun _ hz ↦ higherOrderCurvatureRoot_two_eq_zero_of_frontier hz, fun x hx i ↦ ?_⟩
  · intro x hx; rw [hcomp_fn]
    exact ((Real.contDiffAt_rpow_const_of_ne hx.2.ne').comp x
      (contDiff_higherOrderCurvature m 2).contDiffAt).contDiffWithinAt
  · have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / (2 : ℝ)))
        (((1 : ℝ) / 2) * (higherOrderCurvature m 2 x) ^ (((1 : ℝ) / 2) - 1))
        (higherOrderCurvature m 2 x) := Real.hasDerivAt_rpow_const (Or.inl hx.2.ne')
    have htot := hrpow.comp_hasFDerivAt x (hH2_fderiv x)
    rw [show (fun t : ℝ ↦ t ^ ((1 : ℝ) / (2 : ℝ))) ∘ higherOrderCurvature m 2 =
        higherOrderCurvatureRoot m 2 from hcomp_fn.symm] at htot
    rw [htot.fderiv]
    have hval : (((1 : ℝ) / 2 * higherOrderCurvature m 2 x ^ ((1 : ℝ) / 2 - 1)) •
        ((∑ j : Fin m, x j) • (∑ j : Fin m, EuclideanSpace.proj (𝕜 := ℝ) j) -
          ∑ j : Fin m, x j • EuclideanSpace.proj (𝕜 := ℝ) j))
        (EuclideanSpace.single i (1 : ℝ)) =
        ((1 : ℝ) / 2 * higherOrderCurvature m 2 x ^ ((1 : ℝ) / 2 - 1)) *
          ((∑ j : Fin m, x j) - x i) := by simp [PiLp.single_apply]
    rw [hval]
    have hxi_lt : x i < ∑ j : Fin m, x j := by
      have h2 := higherOrderCurvature_two_eq m x
      have hnorm_sq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
          (f := fun j : Fin m ↦ ‖x j‖ ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [hx.1, hx.2]
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx.2 _)) (by linarith)

/-! ### Non-Admissibility and Regularity / Boundary Sharpness Witnesses -/

/-- The zero operator is not an admissible curvature operator in any dimension $m$. -/
theorem not_isAdmissibleCurvatureFun_zero (m : ℕ) :
    ¬ IsAdmissibleCurvatureFun m (fun _ ↦ 0) := by
  rintro (⟨hm, h1⟩ | ⟨_, _, hpos, _⟩)
  · have h := congrFun h1 (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)))
    rw [normalizedMeanCurvatureFun_const hm] at h; exact zero_ne_one h
  · exact lt_irrefl 0 (hpos _ (ones_mem_positiveOrthant m))

/-- No constant function is an admissible curvature operator in any dimension $m$. -/
theorem not_isAdmissibleCurvatureFun_const (m : ℕ) (c : ℝ) :
    ¬ IsAdmissibleCurvatureFun m (fun _ ↦ c) := by
  rintro (⟨hm, h1⟩ | ⟨hm, _, hpos, _, _, _, _, _, hell⟩)
  · have h0 := congrFun h1 (0 : EuclideanSpace ℝ (Fin m))
    have h1' := congrFun h1 (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)))
    rw [normalizedMeanCurvatureFun_zero] at h0
    rw [normalizedMeanCurvatureFun_const hm] at h1'; linarith
  · have hone_mem : WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) ∈
        gardingPositiveComponent m (fun _ ↦ c) :=
      mem_connectedComponentIn (hpos _ (ones_mem_positiveOrthant m))
    have h := hell _ hone_mem ⟨0, hm⟩
    rw [fderiv_const_apply] at h; exact lt_irrefl 0 h

/-- Along $(t, t) \in \{x_1 \le x_2\}$, $H_2^{1/2}(t, t) = |t|$ is not differentiable at $t = 0$. -/
theorem higherOrderCurvatureRoot_two_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ higherOrderCurvatureRoot 2 2 (WithLp.toLp 2 ![t, t])) 0 := by
  have hfun : (fun t : ℝ ↦ higherOrderCurvatureRoot 2 2 (WithLp.toLp 2 ![t, t])) =
      (abs : ℝ → ℝ) := by
    ext t; rw [higherOrderCurvatureRoot_two_eq_sqrt, higherOrderCurvature_self, Fin.prod_univ_two]
    change Real.sqrt (t * t) = |t|; rw [← sq, Real.sqrt_sq_eq_abs]
  rw [hfun]; exact not_differentiableAt_abs_zero

/-- Boundary-continuity sharpness witness: for $m \ge 1$,
$x \mapsto \mathbf{1}_{\mathbb{R}_+^m}(x)(1 + \sum_i x_i)$ fails `IsAdmissibleCurvatureTypeII`
because of its boundary jump at $0 \in \partial\mathbb{R}_+^m$. -/
theorem not_isAdmissibleCurvatureTypeII_jump_on_positiveOrthant {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsAdmissibleCurvatureTypeII m
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        if x ∈ positiveOrthant m then 1 + ∑ i, x i else 0) := by
  intro h
  set f : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun x ↦ if x ∈ positiveOrthant m then 1 + ∑ i, x i else 0
  have hpos_set : {x : EuclideanSpace ℝ (Fin m) | 0 < f x} = positiveOrthant m := by
    ext x; by_cases hx : x ∈ positiveOrthant m
    · simp only [Set.mem_ofPred_eq, f, hx, ↓reduceIte, iff_true]
      linarith [show 0 ≤ ∑ i : Fin m, x i from Finset.sum_nonneg fun i _ ↦ (hx i).le]
    · simp only [Set.mem_ofPred_eq, f, hx, ↓reduceIte, lt_self_iff_false]
  have hcomp : gardingPositiveComponent m f = positiveOrthant m := by
    rw [gardingPositiveComponent_def, hpos_set]
    exact (convex_positiveOrthant m).isPreconnected.connectedComponentIn
      (ones_mem_positiveOrthant m)
  have hcont : ContinuousOn f (closure (positiveOrthant m)) := by
    simpa only [hcomp] using h.2.2.2.2.2.2.1
  have h0_cl := (zero_mem_frontier_positiveOrthant hm).1
  have h0_not := zero_notMem_positiveOrthant hm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 h0_cl) 1 zero_lt_one
  obtain ⟨y, hy_pos, hy_norm⟩ := exists_mem_positiveOrthant_norm_lt m hδ
  have hlt := hball (subset_closure hy_pos) (by simpa [dist_zero_right] using hy_norm)
  simp only [f, hy_pos, h0_not, ↓reduceIte, Real.dist_eq, sub_zero] at hlt
  have hsum : 0 ≤ ∑ i : Fin m, y i := Finset.sum_nonneg fun i _ ↦ (hy_pos i).le
  linarith [le_abs_self (1 + ∑ i : Fin m, y i)]

/-- Permutation-symmetry sharpness witness: for $m \ge 2$, the asymmetric linear form
$x \mapsto x_0 + 2 x_1$ fails `IsAdmissibleCurvatureTypeII` (and hence
`IsAdmissibleCurvatureFun`). -/
theorem not_isAdmissibleCurvatureTypeII_asymmetric_linear {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsAdmissibleCurvatureTypeII m
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x ⟨0, by omega⟩ + 2 * x ⟨1, hm⟩) := by
  intro h
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁]
  have heq := h.2.1 (Equiv.swap i₀ i₁) (EuclideanSpace.single i₀ (1 : ℝ))
  simp [i₀, i₁, hne] at heq

end HypersurfaceRigidity
