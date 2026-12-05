module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.Geometry.Metric.ComparisonAngle.Basic
public import PaperLib.Topology.MetricSpace.Doubling
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Small Rough Angles, Angular Total Boundedness, and Metric Doubling

This module develops the small rough angle condition ($\mathrm{SRA}(\alpha)$), $(k, \alpha)$-
$\mathrm{SRA}$-freeness, and angular total boundedness ($\mathrm{ATB}(\varepsilon)$) on
pseudometric and metric spaces.

## Main declarations

- `Metric.IsSra`, `Metric.IsSraOn`, `Metric.IsSraFree`, `Metric.isSra_zero_iff_isUltrametricDist`:
  $\mathrm{SRA}(\alpha)$ spaces/subsets, $(k, \alpha)$-$\mathrm{SRA}$-freeness, and ultrametric
  equivalence at $\alpha = 0$.
- `Metric.comparisonAngle_add_add_eq_pi`, `Metric.neg_le_comparisonCos_of_sra_ineq`,
  `Metric.comparisonAngle_le_pi_sub_arccos_of_sra_ineq`, `Metric.IsSra.comparisonAngle_lt`:
  triangle angle-sum $\pi$ and sharp $\pi - \arccos(\alpha)$ bounds for $\mathrm{SRA}(\alpha)$.
- `Metric.IsATBAtWith`, `Metric.IsATBAt`, `Metric.IsLocallyATB`, `Metric.IsATBWith`,
  `Metric.IsATB`, `Metric.isATBAtWith_iff_finset`, `Metric.isATBWith_iff_finset`: pointwise, local,
  and global $\mathrm{ATB}(\varepsilon)$ APIs.
- `Metric.isSraFree_ball_of_forall_isATBAtWith`, `Metric.isSraFree_ball_half_of_forall_isATBAtWith`,
  `Metric.isSraFree_of_isATBWith`, `Metric.exists_isSraFree_of_isATB`: $\mathrm{ATB} \implies
  \mathrm{SRA}$-free via 2-color 3-uniform Ramsey.
- `Metric.sraDoublingBins`, `Metric.sraDoublingConst`, `Metric.isDoublingWith_of_isSraFree`,
  `Metric.isDoubling_of_isSraFree`, `Metric.exists_isDoublingWith_of_isSraFree`:
  $\mathrm{SRA}$-free $\implies$ metric doubling via multicolor 2-uniform Ramsey.
- Positive and negative models on ultrametric spaces, `ℝ`, and `ℕ →ᵇ ℝ`.
-/

public section

open Set Finset
open scoped BoundedContinuousFunction

namespace Metric

/-! ### 1. Small Rough Angles and SRA-Free Spaces -/

section SraDefs

/-- A pseudometric space `X` satisfies `SRA(α)` if for all `x y z : X`,
$d(x, y) \le \max\{d(x, z) + \alpha \, d(z, y),\; \alpha \, d(x, z) + d(z, y)\}$. -/
def IsSra (α : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y z : X, dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y)

lemma isSra_def (α : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsSra α X = ∀ x y z : X, dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y) :=
  by rfl

/-- A subset `S : Set X` satisfies `SRA(α)` if for all `x, y, z ∈ S`,
$d(x, y) \le \max\{d(x, z) + \alpha \, d(z, y),\; \alpha \, d(x, z) + d(z, y)\}$. -/
def IsSraOn {X : Type*} [PseudoMetricSpace X] (α : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y)

lemma isSraOn_def {X : Type*} [PseudoMetricSpace X] (α : ℝ) (S : Set X) :
    IsSraOn α S = ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y) := by rfl

/-- A pseudometric space `X` is free of `k`-point `SRA(α)`-subspaces if no `k`-element finite
subset of `X` satisfies `Metric.IsSraOn α`. -/
def IsSraFree (k : ℕ) (α : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ Y : Finset X, Y.card = k → ¬ IsSraOn α (Y : Set X)

lemma isSraFree_def (k : ℕ) (α : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsSraFree k α X = ∀ Y : Finset X, Y.card = k → ¬ IsSraOn α (Y : Set X) := by rfl

variable {X : Type*} [PseudoMetricSpace X]

@[simp, grind =]
lemma isSra_iff {α : ℝ} : IsSra α X ↔ ∀ x y z : X,
    dist x y ≤ dist x z + α * dist z y ∨ dist x y ≤ α * dist x z + dist z y := by
  simp only [isSra_def, le_max_iff]

@[simp, grind =]
lemma isSraOn_iff {α : ℝ} {S : Set X} : IsSraOn α S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    dist x y ≤ dist x z + α * dist z y ∨ dist x y ≤ α * dist x z + dist z y := by
  simp only [isSraOn_def, le_max_iff]

@[simp, grind =]
lemma isSraFree_iff {k : ℕ} {α : ℝ} : IsSraFree k α X ↔ ∀ Y : Finset X, Y.card = k →
    ∃ x ∈ Y, ∃ y ∈ Y, ∃ z ∈ Y,
      dist x z + α * dist z y < dist x y ∧ α * dist x z + dist z y < dist x y := by
  simp only [isSraFree_def, isSraOn_iff, not_forall, not_or, not_le, Finset.mem_coe, exists_prop]

/-- Characterization of `Metric.IsSraFree k α X` via the maximum form of the `SRA(α)` bound. -/
theorem isSraFree_iff_exists_triple {k : ℕ} {α : ℝ} :
    IsSraFree k α X ↔ ∀ Y : Finset X, Y.card = k → ∃ x ∈ Y, ∃ y ∈ Y, ∃ z ∈ Y,
      max (dist x z + α * dist z y) (α * dist x z + dist z y) < dist x y := by
  simp only [isSraFree_iff, max_lt_iff]

/-- A subset `S : Set X` satisfies `Metric.IsSra α S` iff `Metric.IsSraOn α S`. -/
theorem isSra_subtype_iff {α : ℝ} {S : Set X} : IsSra α S ↔ IsSraOn α S := by
  simp only [isSra_iff, isSraOn_iff, Subtype.forall, Subtype.dist_eq]

/-- `Set.univ` satisfies `Metric.IsSraOn α` iff `X` satisfies `Metric.IsSra α X`. -/
theorem isSraOn_univ_iff {α : ℝ} : IsSraOn α (Set.univ : Set X) ↔ IsSra α X := by
  simp only [isSraOn_iff, isSra_iff, mem_univ, forall_true_left]

/-- Set-cardinality characterization of `Metric.IsSraFree k α X`. -/
theorem isSraFree_iff_set_ncard {k : ℕ} {α : ℝ} :
    IsSraFree k α X ↔ ∀ Y : Set X, Y.Finite → Y.ncard = k → ¬ IsSra α Y :=
  ⟨fun h _ hYfin hYcard hYsra ↦ h hYfin.toFinset
      (by rwa [← Set.ncard_coe_finset, hYfin.coe_toFinset])
      (by rw [hYfin.coe_toFinset]; exact isSra_subtype_iff.mp hYsra),
    fun h Y hYcard hYsra ↦ h (Y : Set X) Y.finite_toSet (by rwa [Set.ncard_coe_finset])
      (isSra_subtype_iff.mpr hYsra)⟩

/-- Every subset of an `SRA(α)` space satisfies `Metric.IsSraOn α`. -/
theorem IsSra.isSraOn {α : ℝ} (h : IsSra α X) (S : Set X) : IsSraOn α S := fun x _ y _ z _ ↦ h x y z

/-- Downward subset monotonicity of `Metric.IsSraOn`. -/
theorem IsSraOn.mono_set {α : ℝ} {S T : Set X} (h : IsSraOn α T) (hST : S ⊆ T) : IsSraOn α S :=
  fun x hx y hy z hz ↦ h x (hST hx) y (hST hy) z (hST hz)

/-- Upward monotonicity of `Metric.IsSra` in `α`. -/
theorem IsSra.mono {α β : ℝ} (h : IsSra α X) (hαβ : α ≤ β) : IsSra β X := fun x y z ↦
  (h x y z).trans (max_le_max (add_le_add_right (mul_le_mul_of_nonneg_right hαβ dist_nonneg) _)
    (add_le_add_left (mul_le_mul_of_nonneg_right hαβ dist_nonneg) _))

/-- Upward monotonicity of `Metric.IsSraOn` in `α`. -/
theorem IsSraOn.mono {α β : ℝ} {S : Set X} (h : IsSraOn α S) (hαβ : α ≤ β) : IsSraOn β S :=
  isSra_subtype_iff.mp ((isSra_subtype_iff.mpr h).mono hαβ)

/-- Every pseudometric space satisfies `Metric.IsSra α X` whenever `1 ≤ α`. -/
theorem isSra_of_one_le {α : ℝ} (hα : 1 ≤ α) : IsSra α X := fun x y z ↦
  le_max_of_le_left
    (by linarith [dist_triangle x z y, le_mul_of_one_le_left (dist_nonneg (x := z) (y := y)) hα])

/-- `Metric.IsSra 0 X` is equivalent to `IsUltrametricDist X`. -/
theorem isSra_zero_iff_isUltrametricDist : IsSra 0 X ↔ IsUltrametricDist X :=
  ⟨fun h ↦ ⟨fun x y z ↦ by simpa [zero_mul] using h x z y⟩,
    fun h x y z ↦ by simpa [zero_mul] using h.dist_triangle_max x z y⟩

/-- Every two-element set satisfies `Metric.IsSraOn α` whenever `0 ≤ α`. -/
lemma isSraOn_pair {α : ℝ} (hα : 0 ≤ α) (a b : X) : IsSraOn α ({a, b} : Set X) := by
  rw [isSraOn_iff]; intro x hx y hy z hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  all_goals simp only [dist_self, mul_zero, zero_add, add_zero, dist_comm]
  all_goals first | exact Or.inl le_rfl | exact Or.inr le_rfl | exact Or.inl (by positivity)

/-- Pullback of `Metric.IsSra` along a positive metric scaling (`0 < c`). -/
theorem IsSra.of_dist_eq_mul {Y : Type*} [PseudoMetricSpace Y] {α c : ℝ} (hc : 0 < c)
    {f : X → Y} (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (hY : IsSra α Y) : IsSra α X := by
  rw [isSra_iff] at hY ⊢; intro x y z
  rcases hY (f x) (f y) (f z) with h | h <;> rw [hf, hf, hf] at h <;> [left; right] <;> nlinarith

/-- Pullback of `Metric.IsSra` along an isometry. -/
theorem IsSra.of_isometry {Y : Type*} [PseudoMetricSpace Y] {α : ℝ} {f : X → Y}
    (hf : Isometry f) (hY : IsSra α Y) : IsSra α X :=
  hY.of_dist_eq_mul one_pos (f := f) fun x y ↦ by simp [hf.dist_eq]

/-- Invariance of `Metric.IsSra` under isometric equivalences. -/
theorem _root_.IsometryEquiv.isSra_iff {Y : Type*} [PseudoMetricSpace Y] {α : ℝ}
    (e : X ≃ᵢ Y) : IsSra α X ↔ IsSra α Y :=
  ⟨fun h ↦ h.of_isometry e.symm.isometry, fun h ↦ h.of_isometry e.isometry⟩

/-- Upward monotonicity of `Metric.IsSraFree` in `k`. -/
theorem IsSraFree.mono_card {k l : ℕ} {α : ℝ} (h : IsSraFree k α X) (hkl : k ≤ l) :
    IsSraFree l α X := fun _ hYcard hYsra ↦
  let ⟨T, hTY, hTcard⟩ := Finset.exists_subset_card_eq (hkl.trans_eq hYcard.symm)
  h T hTcard (hYsra.mono_set (Finset.coe_subset.mpr hTY))

/-- Downward monotonicity of `Metric.IsSraFree` in `α`. -/
theorem IsSraFree.anti_param {k : ℕ} {α β : ℝ} (h : IsSraFree k α X) (hβα : β ≤ α) :
    IsSraFree k β X := fun Y hYcard hYsra ↦ h Y hYcard (hYsra.mono hβα)

/-- Pullback of `Metric.IsSraFree` along an injective positive scaling (`0 < c`). -/
theorem IsSraFree.of_dist_eq_mul {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} {α c : ℝ}
    (hc : 0 < c) {f : X → Y} (hf_inj : Function.Injective f)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (hY : IsSraFree k α Y) :
    IsSraFree k α X := fun S hScard hSsra ↦ by
  refine hY (S.map ⟨f, hf_inj⟩) (by simp [hScard]) ?_
  rw [isSraOn_iff] at hSsra ⊢; intro a ha b hb d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hd)
  rcases hSsra x hx y hy z hz with h | h <;> dsimp <;> rw [hf, hf, hf] <;> [left; right] <;>
    nlinarith

/-- Subspace heredity of `Metric.IsSraFree`. -/
theorem IsSraFree.subtype {k : ℕ} {α : ℝ} (h : IsSraFree k α X) (S : Set X) : IsSraFree k α S :=
  h.of_dist_eq_mul one_pos Subtype.val_injective fun _ _ ↦ by simp [Subtype.dist_eq]

/-- Pullback of `Metric.IsSraFree` along an isometry from a metric space. -/
theorem IsSraFree.of_isometry {X' Y : Type*} [MetricSpace X'] [PseudoMetricSpace Y] {k : ℕ}
    {α : ℝ} {f : X' → Y} (hf : Isometry f) (hY : IsSraFree k α Y) : IsSraFree k α X' :=
  hY.of_dist_eq_mul one_pos hf.injective fun x y ↦ by simp [hf.dist_eq]

/-- Invariance of `Metric.IsSraFree` under isometric equivalences. -/
theorem _root_.IsometryEquiv.isSraFree_iff {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} {α : ℝ}
    (e : X ≃ᵢ Y) : IsSraFree k α X ↔ IsSraFree k α Y :=
  ⟨fun h ↦ h.of_dist_eq_mul one_pos e.symm.injective (fun x y ↦ by simp [e.symm.dist_eq]),
    fun h ↦ h.of_dist_eq_mul one_pos e.injective (fun x y ↦ by simp [e.dist_eq])⟩

/-- No pseudometric space is `(0, α)`-`SRA`-free. -/
theorem not_isSraFree_zero (α : ℝ) : ¬ IsSraFree 0 α X := fun h ↦ h ∅ card_empty (by simp)

/-- No nontrivial pseudometric space is `(2, α)`-`SRA`-free for `0 ≤ α`. -/
theorem not_isSraFree_two_of_nontrivial [Nontrivial X] {α : ℝ} (hα : 0 ≤ α) :
    ¬ IsSraFree 2 α X := by
  classical
  intro h; obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact h {a, b} (card_pair hab) (by simpa using isSraOn_pair hα a b)

end SraDefs

/-! ### 2. Comparison-Angle Sum and SRA Angle Bounds -/

section ComparisonAngleBounds

variable {X : Type*} [PseudoMetricSpace X]

private lemma heron_nonneg {a b c : ℝ} (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    0 ≤ 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by
  rw [show 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 =
    (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) by ring]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma sin_comparisonAngle_eq_sqrt_heron {p x y : X} (hpx : 0 < dist p x)
    (hpy : 0 < dist p y) :
    Real.sin (comparisonAngle p x y) =
      Real.sqrt (4 * dist p x ^ 2 * dist p y ^ 2 -
        (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) ^ 2) / (2 * dist p x * dist p y) := by
  have hΔ := heron_nonneg (a := dist p x) (b := dist p y) (c := dist x y)
    (by linarith [dist_triangle p y x, dist_comm y x])
    (by linarith [dist_triangle p x y]) (by linarith [dist_triangle x p y, dist_comm x p])
  rw [comparisonAngle_def, Real.sin_arccos, comparisonCos_def,
    show 1 - ((dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y)) ^ 2 =
      (4 * dist p x ^ 2 * dist p y ^ 2 - (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) ^ 2) /
        (2 * dist p x * dist p y) ^ 2 by field_simp; ring,
    Real.sqrt_div hΔ, Real.sqrt_sq (by positivity)]

/-- The sum of the three Euclidean comparison angles of a nondegenerate triple equals $\pi$. -/
theorem comparisonAngle_add_add_eq_pi {x y z : X} (hxy : 0 < dist x y) (hyz : 0 < dist y z)
    (hzx : 0 < dist z x) :
    comparisonAngle x y z + comparisonAngle y x z + comparisonAngle z x y = Real.pi := by
  set A := comparisonAngle x y z; set B := comparisonAngle y x z; set C := comparisonAngle z x y
  set a := dist y z; set b := dist x z; set c := dist x y
  have ha : 0 < a := hyz; have hb : 0 < b := by simpa only [b, dist_comm] using hzx
  have hcosA : Real.cos A = (c ^ 2 + b ^ 2 - a ^ 2) / (2 * c * b) := by
    rw [cos_comparisonAngle, comparisonCos_def]
  have hcosB : Real.cos B = (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) := by
    rw [cos_comparisonAngle, comparisonCos_def, dist_comm y x]
  have hcosC : Real.cos C = (b ^ 2 + a ^ 2 - c ^ 2) / (2 * b * a) := by
    rw [cos_comparisonAngle, comparisonCos_def, dist_comm z x, dist_comm z y]
  have htri1 : a ≤ b + c := by linarith [dist_triangle y x z, dist_comm y x]
  have htri2 : b ≤ a + c := by linarith [dist_triangle x y z]
  have htri3 : c ≤ a + b := by linarith [dist_triangle x z y, dist_comm z y]
  have hcos_sum : 0 ≤ Real.cos A + Real.cos B := by
    rw [hcosA, hcosB, show (c ^ 2 + b ^ 2 - a ^ 2) / (2 * c * b) +
        (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) =
        (a + b) * (c + a - b) * (c + b - a) / (2 * a * b * c) by field_simp; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by positivity)
  have hAB_le : A + B ≤ Real.pi := by
    have hle : A ≤ Real.pi - B := (Real.strictAntiOn_cos.le_iff_ge
      ⟨by linarith [comparisonAngle_le_pi y x z], by linarith [comparisonAngle_nonneg y x z]⟩
      (comparisonAngle_mem_Icc x y z)).1 (by rw [Real.cos_pi_sub]; linarith)
    linarith
  set Δ := 4 * b ^ 2 * c ^ 2 - (c ^ 2 + b ^ 2 - a ^ 2) ^ 2
  have hΔ : 0 ≤ Δ := by
    simpa only [Δ, show 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 = Δ by dsimp [Δ]; ring]
      using heron_nonneg (a := b) (b := c) (c := a) (by linarith) (by linarith) (by linarith)
  have hsinA : Real.sin A = Real.sqrt Δ / (2 * c * b) := by
    simpa only [A, a, b, c, show 4 * c ^ 2 * b ^ 2 - (c ^ 2 + b ^ 2 - a ^ 2) ^ 2 = Δ by
      dsimp [Δ]; ring] using sin_comparisonAngle_eq_sqrt_heron hxy hb
  have hsinB : Real.sin B = Real.sqrt Δ / (2 * c * a) := by
    have h := sin_comparisonAngle_eq_sqrt_heron (by rw [dist_comm]; exact hxy) ha
    rw [dist_comm y x] at h
    simpa only [B, a, b, c, show 4 * c ^ 2 * a ^ 2 - (c ^ 2 + a ^ 2 - b ^ 2) ^ 2 = Δ by
      dsimp [Δ]; ring] using h
  have hcosAB : Real.cos (A + B) = Real.cos (Real.pi - C) := by
    have hmul : Real.sin A * Real.sin B = Δ / (4 * a * b * c ^ 2) := by
      rw [hsinA, hsinB, div_mul_div_comm, Real.mul_self_sqrt hΔ]; ring
    rw [Real.cos_add, Real.cos_pi_sub, hcosA, hcosB, hcosC, hmul]; dsimp [Δ]; field_simp; ring
  linarith [Real.injOn_cos
    ⟨add_nonneg (comparisonAngle_nonneg x y z) (comparisonAngle_nonneg y x z), hAB_le⟩
    ⟨by linarith [comparisonAngle_le_pi z x y], by linarith [comparisonAngle_nonneg z x y]⟩
    hcosAB]

/-- In a metric space, the three comparison angles of three distinct points sum to $\pi$. -/
theorem comparisonAngle_add_add_eq_pi_of_ne {M : Type*} [MetricSpace M] {x y z : M}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    comparisonAngle x y z + comparisonAngle y x z + comparisonAngle z x y = Real.pi :=
  comparisonAngle_add_add_eq_pi (dist_pos.mpr hxy) (dist_pos.mpr hyz) (dist_pos.mpr hzx)

/-- Lower bound on `Metric.comparisonCos` from the `SRA(α)` inequality (`0 ≤ α ≤ 1`). -/
theorem neg_le_comparisonCos_of_sra_ineq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y z : X}
    (hxz : 0 < dist z x) (hyz : 0 < dist z y)
    (hsra : dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y)) :
    -α ≤ comparisonCos z x y := by
  rw [comparisonCos_def, le_div_iff₀ (by positivity)]
  rw [dist_comm x z] at hsra; have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
  rcases le_max_iff.mp hsra with h | h <;> have := pow_le_pow_left₀ dist_nonneg h 2
  · nlinarith [sq_nonneg (dist z y)]
  · nlinarith [sq_nonneg (dist z x)]

/-- Strict lower bound on `Metric.comparisonCos` from the `SRA(α)` inequality (`0 ≤ α < 1`). -/
theorem neg_lt_comparisonCos_of_sra_ineq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {x y z : X}
    (hxz : 0 < dist z x) (hyz : 0 < dist z y)
    (hsra : dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y)) :
    -α < comparisonCos z x y := by
  rw [comparisonCos_def, lt_div_iff₀ (by positivity)]
  rw [dist_comm x z] at hsra; have h1α : 0 < 1 - α ^ 2 := by nlinarith
  rcases le_max_iff.mp hsra with h | h <;> have := pow_le_pow_left₀ dist_nonneg h 2
  · nlinarith [sq_pos_of_pos hyz]
  · nlinarith [sq_pos_of_pos hxz]

/-- Upper bound $\tilde{\angle}_0(x z y) \le \pi - \arccos(\alpha)$ from `SRA(α)` (`0 ≤ α ≤ 1`). -/
theorem comparisonAngle_le_pi_sub_arccos_of_sra_ineq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {x y z : X} (hxz : 0 < dist z x) (hyz : 0 < dist z y)
    (hsra : dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y)) :
    comparisonAngle z x y ≤ Real.pi - Real.arccos α := by
  rw [comparisonAngle_def, ← Real.arccos_neg]
  exact Real.arccos_le_arccos (neg_le_comparisonCos_of_sra_ineq hα₀ hα₁ hxz hyz hsra)

/-- Strict upper bound $\tilde{\angle}_0(x z y) < \pi - \arccos(\alpha)$ from `SRA(α)`. -/
theorem comparisonAngle_lt_pi_sub_arccos_of_sra_ineq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x y z : X} (hxz : 0 < dist z x) (hyz : 0 < dist z y)
    (hsra : dist x y ≤ max (dist x z + α * dist z y) (α * dist x z + dist z y)) :
    comparisonAngle z x y < Real.pi - Real.arccos α := by
  rw [comparisonAngle_def, ← Real.arccos_neg]
  exact Real.arccos_lt_arccos (by linarith)
    (neg_lt_comparisonCos_of_sra_ineq hα₀ hα₁ hxz hyz hsra) (comparisonCos_le_one z x y)

/-- In an `SRA(α)` metric space (`0 ≤ α ≤ 1`), comparison angles are $\le \pi - \arccos(\alpha)$. -/
theorem IsSra.comparisonAngle_le {M : Type*} [MetricSpace M] {α : ℝ} (h : IsSra α M)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y z : M} (hxz : x ≠ z) (hyz : y ≠ z) :
    comparisonAngle z x y ≤ Real.pi - Real.arccos α :=
  comparisonAngle_le_pi_sub_arccos_of_sra_ineq hα₀ hα₁ (dist_pos.mpr hxz.symm)
    (dist_pos.mpr hyz.symm) (h x y z)

/-- In an `SRA(α)` metric space (`0 ≤ α < 1`), comparison angles are $< \pi - \arccos(\alpha)$. -/
theorem IsSra.comparisonAngle_lt {M : Type*} [MetricSpace M] {α : ℝ} (h : IsSra α M)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {x y z : M} (hxz : x ≠ z) (hyz : y ≠ z) :
    comparisonAngle z x y < Real.pi - Real.arccos α :=
  comparisonAngle_lt_pi_sub_arccos_of_sra_ineq hα₀ hα₁ (dist_pos.mpr hxz.symm)
    (dist_pos.mpr hyz.symm) (h x y z)

end ComparisonAngleBounds

/-! ### 3. Angular Total Boundedness (ATB) -/

section AtbDefs

/-- Pointwise quantitative `ATB(ε)` at `p : X` with constants `L : ℕ` and `R : ℝ`. -/
def IsATBAtWith {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (L : ℕ) (R : ℝ) (p : X) : Prop :=
  ∀ y : Fin L → X, (∀ i, y i ∈ ball p R \ {p}) →
    ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε

lemma isATBAtWith_def {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (L : ℕ) (R : ℝ) (p : X) :
    IsATBAtWith ε L R p = ∀ y : Fin L → X, (∀ i, y i ∈ ball p R \ {p}) →
      ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε := by rfl

/-- Pointwise qualitative `ATB(ε)` at `p : X`. -/
def IsATBAt {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (p : X) : Prop :=
  ∃ (L : ℕ) (R : ℝ), 0 < R ∧ IsATBAtWith ε L R p

lemma isATBAt_def {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (p : X) :
    IsATBAt ε p = ∃ (L : ℕ) (R : ℝ), 0 < R ∧ IsATBAtWith ε L R p := by rfl

/-- Locally `ATB(ε)` pseudometric space. -/
def IsLocallyATB (ε : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x : X, ∃ (L : ℕ) (R : ℝ), 0 < R ∧ ∀ p ∈ ball x R, IsATBAtWith ε L R p

lemma isLocallyATB_def (ε : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsLocallyATB ε X =
      ∀ x : X, ∃ (L : ℕ) (R : ℝ), 0 < R ∧ ∀ p ∈ ball x R, IsATBAtWith ε L R p := by rfl

/-- Global quantitative `ATB(ε)` (`R = ∞`) with constant `L : ℕ`. -/
def IsATBWith (ε : ℝ) (L : ℕ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (p : X) (y : Fin L → X), (∀ i, y i ≠ p) →
    ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε

lemma isATBWith_def (ε : ℝ) (L : ℕ) (X : Type*) [PseudoMetricSpace X] :
    IsATBWith ε L X = ∀ (p : X) (y : Fin L → X), (∀ i, y i ≠ p) →
      ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε := by rfl

/-- Global qualitative `ATB(ε)` pseudometric space. -/
def IsATB (ε : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop := ∃ L : ℕ, IsATBWith ε L X

lemma isATB_def (ε : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsATB ε X = ∃ L : ℕ, IsATBWith ε L X := by rfl

variable {X : Type*} [PseudoMetricSpace X]

@[simp, grind =]
lemma isATBAtWith_iff {ε : ℝ} {L : ℕ} {R : ℝ} {p : X} :
    IsATBAtWith ε L R p ↔ ∀ y : Fin L → X, (∀ i, dist (y i) p < R ∧ y i ≠ p) →
      ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε := by
  simp only [isATBAtWith_def, mem_sdiff, mem_ball, mem_singleton_iff]

lemma isATBAt_iff {ε : ℝ} {p : X} :
    IsATBAt ε p ↔ ∃ (L : ℕ) (R : ℝ), 0 < R ∧ IsATBAtWith ε L R p := Iff.rfl

lemma isLocallyATB_iff {ε : ℝ} : IsLocallyATB ε X ↔
    ∀ x : X, ∃ (L : ℕ) (R : ℝ), 0 < R ∧ ∀ p ∈ ball x R, IsATBAtWith ε L R p := Iff.rfl

@[simp, grind =]
lemma isATBWith_iff {ε : ℝ} {L : ℕ} : IsATBWith ε L X ↔ ∀ (p : X) (y : Fin L → X),
    (∀ i, y i ≠ p) → ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε := Iff.rfl

lemma isATB_iff {ε : ℝ} : IsATB ε X ↔ ∃ L : ℕ, IsATBWith ε L X := Iff.rfl

/-- Monotonicity of `Metric.IsATBAtWith` in `ε`, `L`, and antitonicity in `R`. -/
theorem IsATBAtWith.mono {ε ε' R R' : ℝ} {L L' : ℕ} {p : X} (h : IsATBAtWith ε L R p)
    (hε : ε ≤ ε') (hL : L ≤ L') (hR : R' ≤ R) : IsATBAtWith ε' L' R' p := fun y hy ↦
  let ⟨i, j, hij, hang⟩ := h (fun i ↦ y (Fin.castLE hL i)) fun i ↦
    ⟨ball_subset_ball hR (hy (Fin.castLE hL i)).1, (hy (Fin.castLE hL i)).2⟩
  ⟨Fin.castLE hL i, Fin.castLE hL j, fun h' ↦ hij (Fin.castLE_injective hL h'), hang.trans_le hε⟩

/-- Pullback of `Metric.IsATBAtWith` along an injective isometry. -/
theorem IsATBAtWith.of_isometry {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    {ε R : ℝ} {L : ℕ} {f : M → Y} (hf : Isometry f) (hf_inj : Function.Injective f) {p : M}
    (h : IsATBAtWith ε L R (f p)) : IsATBAtWith ε L R p := fun y hy ↦
  let ⟨i, j, hij, hang⟩ := h (f ∘ y) fun i ↦
    ⟨by rw [mem_ball, Function.comp_apply, hf.dist_eq]; exact (hy i).1,
      fun heq ↦ (hy i).2 (hf_inj heq)⟩
  ⟨i, j, hij, by simpa only [Function.comp_apply, hf.comparisonAngle_eq] using hang⟩

/-- Subspace heredity of `Metric.IsATBAtWith`. -/
theorem IsATBAtWith.subtype {ε R : ℝ} {L : ℕ} {S : Set X} {p : S}
    (h : IsATBAtWith ε L R (p : X)) : IsATBAtWith ε L R p :=
  h.of_isometry isometry_subtype_coe Subtype.val_injective

/-- Every point in a locally `ATB(ε)` space satisfies `Metric.IsATBAt ε`. -/
theorem IsLocallyATB.isATBAt {ε : ℝ} (h : IsLocallyATB ε X) (p : X) : IsATBAt ε p :=
  let ⟨L, R, hR, hATB⟩ := h p; ⟨L, R, hR, hATB p (mem_ball_self hR)⟩

/-- Subspace heredity of `Metric.IsLocallyATB`. -/
theorem IsLocallyATB.subtype {ε : ℝ} (h : IsLocallyATB ε X) (S : Set X) : IsLocallyATB ε S :=
  fun x ↦ let ⟨L, R, hR, hATB⟩ := h (x : X); ⟨L, R, hR, fun p hp ↦ (hATB (p : X) hp).subtype⟩

/-- Monotonicity of `Metric.IsATBWith` in `ε` and `L`. -/
theorem IsATBWith.mono {ε ε' : ℝ} {L L' : ℕ} (h : IsATBWith ε L X) (hε : ε ≤ ε') (hL : L ≤ L') :
    IsATBWith ε' L' X := fun p y hy ↦
  let ⟨i, j, hij, hang⟩ := h p (fun i ↦ y (Fin.castLE hL i)) (fun i ↦ hy (Fin.castLE hL i))
  ⟨Fin.castLE hL i, Fin.castLE hL j, fun h' ↦ hij (Fin.castLE_injective hL h'), hang.trans_le hε⟩

/-- Global `Metric.IsATBWith` implies pointwise `Metric.IsATBAtWith` at every point and radius. -/
theorem IsATBWith.isATBAtWith {ε : ℝ} {L : ℕ} (h : IsATBWith ε L X) (R : ℝ) (p : X) :
    IsATBAtWith ε L R p := fun y hy ↦ h p y (fun i ↦ (hy i).2)

/-- `Metric.IsATBWith ε L X` implies `Metric.IsATB ε X`. -/
theorem IsATBWith.isATB {ε : ℝ} {L : ℕ} (h : IsATBWith ε L X) : IsATB ε X := ⟨L, h⟩

/-- Pullback of `Metric.IsATBWith` along an injective isometry. -/
theorem IsATBWith.of_isometry {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    {ε : ℝ} {L : ℕ} {f : M → Y} (hf : Isometry f) (hf_inj : Function.Injective f)
    (h : IsATBWith ε L Y) : IsATBWith ε L M := fun p y hy ↦
  let ⟨i, j, hij, hang⟩ := h (f p) (f ∘ y) (fun i heq ↦ hy i (hf_inj heq))
  ⟨i, j, hij, by simpa only [Function.comp_apply, hf.comparisonAngle_eq] using hang⟩

/-- Subspace heredity of `Metric.IsATBWith`. -/
theorem IsATBWith.subtype {ε : ℝ} {L : ℕ} (h : IsATBWith ε L X) (S : Set X) : IsATBWith ε L S :=
  h.of_isometry isometry_subtype_coe Subtype.val_injective

/-- Invariance of `Metric.IsATBWith` under isometric equivalences. -/
theorem _root_.IsometryEquiv.isATBWith_iff {Y : Type*} [PseudoMetricSpace Y] {ε : ℝ} {L : ℕ}
    (e : X ≃ᵢ Y) : IsATBWith ε L X ↔ IsATBWith ε L Y :=
  ⟨fun h ↦ h.of_isometry e.symm.isometry e.symm.injective,
    fun h ↦ h.of_isometry e.isometry e.injective⟩

/-- Monotonicity of `Metric.IsATB` in `ε`. -/
theorem IsATB.mono {ε ε' : ℝ} (h : IsATB ε X) (hε : ε ≤ ε') : IsATB ε' X :=
  let ⟨L, hL⟩ := h; ⟨L, hL.mono hε le_rfl⟩

/-- Every globally `ATB(ε)` space is locally `ATB(ε)`. -/
theorem IsATB.isLocallyATB {ε : ℝ} (h : IsATB ε X) : IsLocallyATB ε X :=
  let ⟨L, hL⟩ := h; fun _ ↦ ⟨L, 1, one_pos, fun p _ ↦ hL.isATBAtWith 1 p⟩

/-- Subspace heredity of `Metric.IsATB`. -/
theorem IsATB.subtype {ε : ℝ} (h : IsATB ε X) (S : Set X) : IsATB ε S :=
  let ⟨L, hL⟩ := h; ⟨L, hL.subtype S⟩

/-- Invariance of `Metric.IsATB` under isometric equivalences. -/
theorem _root_.IsometryEquiv.isATB_iff {Y : Type*} [PseudoMetricSpace Y] {ε : ℝ}
    (e : X ≃ᵢ Y) : IsATB ε X ↔ IsATB ε Y := exists_congr fun _ ↦ e.isATBWith_iff

private lemma atb_tuple_iff_finset {M : Type*} [MetricSpace M] {ε : ℝ} {L : ℕ} {p : M}
    {U : Set M} (hpU : p ∉ U) (hε : 0 < ε) :
    (∀ y : Fin L → M, (∀ i, y i ∈ U) →
      ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε) ↔
    (∀ S : Finset M, S.card = L → (S : Set M) ⊆ U →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ comparisonAngle p x y < ε) := by
  classical
  refine ⟨fun h S hScard hSsub ↦ ?_, fun h y hy ↦ ?_⟩
  · let e : Fin L ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    obtain ⟨i, j, hij, hang⟩ := h (fun i ↦ (e i : M)) (fun i ↦ hSsub (e i).2)
    exact ⟨e i, (e i).2, e j, (e j).2, fun heq ↦ hij (e.injective (Subtype.ext heq)), hang⟩
  · by_cases hinj : Function.Injective y
    · let S : Finset M := Finset.univ.image y
      have hScard : S.card = L := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      obtain ⟨u, hu, v, hv, huv, hang⟩ := h S hScard fun _ hz ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact hy i
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨i, j, fun hij ↦ huv (congrArg y hij), hang⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hyij, hij⟩ := hinj
      exact ⟨i, j, hij, by
        rw [hyij, comparisonAngle_self (fun h ↦ hpU (by rw [← h]; exact hy j))]; exact hε⟩

/-- Equivalence between tuple and `Finset` formulations of `Metric.IsATBAtWith` (`0 < ε`). -/
theorem isATBAtWith_iff_finset {M : Type*} [MetricSpace M] {ε R : ℝ} {L : ℕ} {p : M}
    (hε : 0 < ε) :
    IsATBAtWith ε L R p ↔ ∀ S : Finset M, S.card = L → (S : Set M) ⊆ ball p R \ {p} →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ comparisonAngle p x y < ε :=
  atb_tuple_iff_finset (fun h ↦ h.2 rfl) hε

/-- Equivalence between tuple and `Finset` formulations of `Metric.IsATBWith` (`0 < ε`). -/
theorem isATBWith_iff_finset {M : Type*} [MetricSpace M] {ε : ℝ} {L : ℕ} (hε : 0 < ε) :
    IsATBWith ε L M ↔ ∀ (p : M) (S : Finset M), S.card = L → p ∉ S →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ comparisonAngle p x y < ε :=
  forall_congr' fun p ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.subset_compl_singleton_iff,
      Finset.mem_coe] using
      atb_tuple_iff_finset (L := L) (p := p) (U := ({p} : Set M)ᶜ) (fun h ↦ h rfl) hε

end AtbDefs

/-! ### 4. From Angular Total Boundedness to SRA-Freeness -/

section AtbToSraFree

variable {X : Type*} [MetricSpace X]

private lemma pair_eq_cases {α : Type*} [DecidableEq α] {u v a b : α} (hab : a ≠ b)
    (heq : ({u, v} : Finset α) = {a, b}) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have ha : a ∈ ({u, v} : Finset α) := by rw [heq]; simp
  have hb : b ∈ ({u, v} : Finset α) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [(hab rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (hab rfl).elim]

private lemma card_triple_of_lt {α : Type*} [LinearOrder α] {a b d : α} (hab : a < b)
    (hbd : b < d) : ({a, b, d} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbd.ne]; simp [hab.ne, (hab.trans hbd).ne]

private lemma min_triple_of_lt {α : Type*} [LinearOrder α] {a b d : α} (hab : a < b)
    (hbd : b < d) (hne : ({a, b, d} : Finset α).Nonempty) :
    ({a, b, d} : Finset α).min' hne = a :=
  le_antisymm (Finset.min'_le _ a (by simp)) (Finset.le_min' _ _ _ fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl; exacts [le_rfl, hab.le, (hab.trans hbd).le])

private lemma not_isSraOn_of_atb_ramsey {L : ℕ} {α ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hε : ε ≤ Real.arccos α / 2) {Y : Finset X}
    (hYcard : Y.card = Finset.hypergraphRamsey₂ 3 (L + 1) (L + 1))
    (hATB : ∀ p ∈ Y, ∀ y : Fin L → X, (∀ i, y i ∈ Y ∧ y i ≠ p) →
      ∃ i j : Fin L, i ≠ j ∧ comparisonAngle p (y i) (y j) < ε) :
    ¬ IsSraOn α (Y : Set X) := by
  classical
  intro hYsra
  set N := Finset.hypergraphRamsey₂ 3 (L + 1) (L + 1)
  let e : Fin N ≃ Y := (Fintype.equivFinOfCardEq (by simp [hYcard])).symm
  let c : {s : Finset (Fin N) // s.card = 3} → Fin 2 := fun s ↦
    let hne : s.1.Nonempty := Finset.card_pos.mp (by have := s.2; omega)
    let m := s.1.min' hne
    let h2 := Finset.card_eq_two.mp (show (s.1.erase m).card = 2 by
      have h1 := Finset.card_erase_add_one (Finset.min'_mem s.1 hne)
      change (s.1.erase m).card + 1 = s.1.card at h1; have := s.2; omega)
    if comparisonAngle (e m : X) (e h2.choose : X) (e h2.choose_spec.choose : X) < ε
    then 1 else 0
  have hc_triple : ∀ {a b d : Fin N} (hab : a < b) (hbd : b < d),
      c ⟨{a, b, d}, card_triple_of_lt hab hbd⟩ =
        if comparisonAngle (e a : X) (e b : X) (e d : X) < ε then 1 else 0 :=
    fun {a b d} hab hbd ↦ by
      dsimp only [c]
      have hne : ({a, b, d} : Finset (Fin N)).Nonempty := ⟨a, by simp⟩
      have hm := min_triple_of_lt hab hbd hne
      have herase : ({a, b, d} : Finset (Fin N)).erase (({a, b, d} : Finset (Fin N)).min' hne) =
          {b, d} := by rw [hm]; exact Finset.erase_insert (by simp [hab.ne, (hab.trans hbd).ne])
      set h2 := Finset.card_eq_two.mp (show (({a, b, d} : Finset (Fin N)).erase _).card = 2 by
        rw [herase, Finset.card_pair hbd.ne])
      have hang_eq : comparisonAngle (e (({a, b, d} : Finset (Fin N)).min' hne) : X)
          (e h2.choose : X) (e h2.choose_spec.choose : X) =
          comparisonAngle (e a : X) (e b : X) (e d : X) := by
        rw [congrArg (fun k ↦ (e k : X)) hm]
        rcases pair_eq_cases hbd.ne (h2.choose_spec.choose_spec.2.symm.trans herase) with
          ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rw [h2', h1]
        · rw [h2', h1, comparisonAngle_comm]
      rw [hang_eq]
  have hsub3 : ∀ {T : Finset (Fin N)} {a b d : Fin N}, a ∈ T → b ∈ T → d ∈ T → {a, b, d} ⊆ T :=
    fun ha hb hd ↦ Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
      ⟨hb, Finset.singleton_subset_iff.mpr hd⟩⟩
  rcases Finset.isHypergraphRamsey₂_iff.mp
      (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ 3 (L + 1) (L + 1)) c with
    ⟨T, hTcard, hTmono⟩ | ⟨T, hTcard, hTmono⟩
  · let g := T.orderEmbOfFin hTcard; let p : X := e (g 0); let y : Fin L → X := fun i ↦ e (g i.succ)
    obtain ⟨i, j, hij, hang⟩ := hATB p (e (g 0)).2 y fun i ↦
      ⟨(e (g i.succ)).2, fun heq ↦ Fin.succ_ne_zero i (g.injective (e.injective (Subtype.ext heq)))⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (by rwa [comparisonAngle_comm])
        (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have h0i := g.strictMono (Fin.succ_pos i)
    have hij' := g.strictMono (Fin.succ_lt_succ_iff.mpr hlt)
    have hcol := Finset.isUniformMono_iff.mp hTmono _ (card_triple_of_lt h0i hij')
      (hsub3 (Finset.orderEmbOfFin_mem T hTcard _) (Finset.orderEmbOfFin_mem T hTcard _)
        (Finset.orderEmbOfFin_mem T hTcard _))
    rw [hc_triple h0i hij'] at hcol
    change (if comparisonAngle p (y i) (y j) < ε then (1 : Fin 2) else 0) = 0 at hcol
    simp [hang] at hcol
  · let g := T.orderEmbOfFin hTcard
    let p : X := e (g (Fin.last L)); let y : Fin L → X := fun i ↦ e (g i.castSucc)
    have hy : ∀ i, y i ∈ Y ∧ y i ≠ p := fun i ↦ ⟨(e (g i.castSucc)).2, fun heq ↦
      (Fin.castSucc_lt_last i).ne (g.injective (e.injective (Subtype.ext heq)))⟩
    obtain ⟨i, j, hij, hang_p⟩ := hATB p (e (g (Fin.last L))).2 y hy
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (by rwa [comparisonAngle_comm])
        (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hij' := g.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hlt)
    have hjL := g.strictMono (Fin.castSucc_lt_last j)
    have hcol := Finset.isUniformMono_iff.mp hTmono _ (card_triple_of_lt hij' hjL)
      (hsub3 (Finset.orderEmbOfFin_mem T hTcard _) (Finset.orderEmbOfFin_mem T hTcard _)
        (Finset.orderEmbOfFin_mem T hTcard _))
    rw [hc_triple hij' hjL] at hcol
    have hang_i : comparisonAngle (y i) (y j) p < ε := by
      by_contra hnot
      change (if comparisonAngle (y i) (y j) p < ε then (1 : Fin 2) else 0) = 1 at hcol
      simp [hnot] at hcol
    have hyij_ne : y i ≠ y j := fun heq ↦
      hlt.ne (Fin.castSucc_injective L (g.injective (e.injective (Subtype.ext heq))))
    have hsum := comparisonAngle_add_add_eq_pi_of_ne hyij_ne (hy j).2 (hy i).2.symm
    have hsra_j := comparisonAngle_le_pi_sub_arccos_of_sra_ineq hα₀ hα₁ (dist_pos.mpr hyij_ne.symm)
      (dist_pos.mpr (hy j).2) (hYsra (y i) (hy i).1 p (e (g (Fin.last L))).2 (y j) (hy j).1)
    linarith

/-- Local $\mathrm{ATB} \implies \mathrm{SRA}$-free theorem: if every $p \in B_r(x)$ satisfies
$\mathrm{ATB}(\varepsilon)$ with constants $L$ and $2r$ ($0 \le \alpha \le 1$,
$\varepsilon \le \arccos(\alpha)/2$), then $B_r(x)$ is
$(R^{(3)}(L + 1, L + 1), \alpha)$-$\mathrm{SRA}$-free. -/
theorem isSraFree_ball_of_forall_isATBAtWith {L : ℕ} {α ε r : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hε : ε ≤ Real.arccos α / 2) (x : X)
    (hATB : ∀ p ∈ ball x r, IsATBAtWith ε L (2 * r) p) :
    IsSraFree (Finset.hypergraphRamsey₂ 3 (L + 1) (L + 1)) α (ball x r) := fun _ hYcard ↦ by
  refine not_isSraOn_of_atb_ramsey hα₀ hα₁ hε hYcard fun p _ y hy ↦ ?_
  have hy_ball : ∀ i, (y i : X) ∈ ball (p : X) (2 * r) \ {(p : X)} := fun i ↦
    ⟨by rw [mem_ball]; have h1 := mem_ball.mp (y i).2
        have h2 : dist x (p : X) < r := by rw [dist_comm]; exact mem_ball.mp p.2
        linarith [dist_triangle (y i : X) x (p : X)],
      fun heq ↦ (hy i).2 (Subtype.ext heq)⟩
  obtain ⟨i, j, hij, hang⟩ := hATB (p : X) p.2 (fun i ↦ (y i : X)) hy_ball
  exact ⟨i, j, hij, by simpa only [comparisonAngle_def, comparisonCos_def, Subtype.dist_eq]
    using hang⟩

/-- Uniform local $\mathrm{ATB} \implies \mathrm{SRA}$-free theorem on balls of radius $R / 2$. -/
theorem isSraFree_ball_half_of_forall_isATBAtWith {L : ℕ} {α ε R : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hε : ε ≤ Real.arccos α / 2) (hATB : ∀ p : X, IsATBAtWith ε L R p) (x : X) :
    IsSraFree (Finset.hypergraphRamsey₂ 3 (L + 1) (L + 1)) α (ball x (R / 2)) :=
  isSraFree_ball_of_forall_isATBAtWith hα₀ hα₁ hε x fun p _ ↦ by
    simpa only [mul_div_cancel₀ R (two_ne_zero : (2 : ℝ) ≠ 0)] using hATB p

/-- Global quantitative $\mathrm{ATB} \implies \mathrm{SRA}$-free theorem. -/
theorem isSraFree_of_isATBWith {L : ℕ} {α ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hε : ε ≤ Real.arccos α / 2) (hATB : IsATBWith ε L X) :
    IsSraFree (Finset.hypergraphRamsey₂ 3 (L + 1) (L + 1)) α X :=
  fun _ hYcard ↦ not_isSraOn_of_atb_ramsey hα₀ hα₁ hε hYcard fun p _ y hy ↦
    hATB p y (fun i ↦ (hy i).2)

/-- Global qualitative $\mathrm{ATB} \implies \mathrm{SRA}$-free theorem. -/
theorem exists_isSraFree_of_isATB {α ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hε : ε ≤ Real.arccos α / 2) (hATB : IsATB ε X) : ∃ k : ℕ, IsSraFree k α X :=
  let ⟨L, hL⟩ := hATB
  ⟨Finset.hypergraphRamsey₂ 3 (L + 1) (L + 1), isSraFree_of_isATBWith hα₀ hα₁ hε hL⟩

end AtbToSraFree

/-! ### 5. From SRA-Freeness to Metric Doubling -/

section SraFreeToDoubling

/-- Number of ratio-$(1 + \alpha)$ bins covering the distance interval $(r/2, 2r]$ of ratio $4$. -/
noncomputable def sraDoublingBins (α : ℝ) : ℕ := ⌈Real.log 4 / Real.log (1 + α)⌉₊

lemma sraDoublingBins_def (α : ℝ) :
    sraDoublingBins α = ⌈Real.log 4 / Real.log (1 + α)⌉₊ := by rfl

/-- For `0 < α`, at least one multiplicative ratio bin is required. -/
theorem one_le_sraDoublingBins {α : ℝ} (hα : 0 < α) : 1 ≤ sraDoublingBins α := by
  rw [sraDoublingBins_def, Nat.one_le_iff_ne_zero]
  exact (Nat.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num))
    (Real.log_pos (by linarith)))).ne'

/-- For `0 < α`, $4 \le (1 + \alpha)^{\mathrm{sraDoublingBins}(\alpha)}$. -/
theorem four_le_one_add_pow_sraDoublingBins {α : ℝ} (hα : 0 < α) :
    4 ≤ (1 + α) ^ sraDoublingBins α := by
  have hlog_le : Real.log 4 ≤ Real.log ((1 + α) ^ sraDoublingBins α) := by
    rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos (by linarith))).mp (Nat.le_ceil _)
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (by norm_num), Real.exp_log (pow_pos (by linarith) _)] at hexp

/-- Explicit closed-ball doubling constant for `(k, α)`-`SRA`-free pseudometric spaces. -/
noncomputable def sraDoublingConst (k : ℕ) (α : ℝ) : ℕ :=
  Finset.hypergraphRamsey 2 (fun _ : Fin (sraDoublingBins α) ↦ k) - 1

lemma sraDoublingConst_def (k : ℕ) (α : ℝ) :
    sraDoublingConst k α =
      Finset.hypergraphRamsey 2 (fun _ : Fin (sraDoublingBins α) ↦ k) - 1 := by rfl

private lemma isSraOn_of_dist_mem_Icc {X : Type*} [PseudoMetricSpace X] {α t : ℝ} (hα : 0 ≤ α)
    {S : Set X} (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → t ≤ dist u v ∧ dist u v ≤ (1 + α) * t) :
    IsSraOn α S := by
  rw [isSraOn_iff]; intro x hx y hy z hz
  by_cases hxy : x = y
  · subst hxy; left; rw [dist_self]; positivity
  by_cases hxz : x = z
  · subst hxz; right; rw [dist_self, mul_zero, zero_add]
  by_cases hyz : z = y
  · subst hyz; left; rw [dist_self, mul_zero, add_zero]
  left; nlinarith [(hS x hx y hy hxy).2, (hS x hx z hz hxz).1, (hS z hz y hy hyz).1]

private lemma exists_bin_of_mem_Ioc {α r d : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hlo : r / 2 < d) (hhi : d ≤ 2 * r) :
    ∃ j : Fin (sraDoublingBins α),
      (r / 2) * (1 + α) ^ (j : ℕ) < d ∧ d ≤ (r / 2) * (1 + α) ^ ((j : ℕ) + 1) := by
  classical
  have hcov : d ≤ (r / 2) * (1 + α) ^ sraDoublingBins α := by
    nlinarith [four_le_one_add_pow_sraDoublingBins hα]
  have hex : ∃ n : ℕ, d ≤ (r / 2) * (1 + α) ^ n := ⟨sraDoublingBins α, hcov⟩
  set n₀ := Nat.find hex
  have hn₀_spec : d ≤ (r / 2) * (1 + α) ^ n₀ := Nat.find_spec hex
  have hn₀_le : n₀ ≤ sraDoublingBins α := Nat.find_min' hex hcov
  have hn₀_pos : 0 < n₀ := by
    by_contra h0; have hz : n₀ = 0 := by omega
    rw [hz, pow_zero, mul_one] at hn₀_spec; linarith
  refine ⟨⟨n₀ - 1, by omega⟩, lt_of_not_ge (Nat.find_min hex (show n₀ - 1 < n₀ by omega)), ?_⟩
  simpa [Nat.sub_add_cancel hn₀_pos] using hn₀_spec

private lemma card_lt_hypergraphRamsey_of_separated {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (hSra : IsSraFree k α X) (x : X)
    {S : Finset X} (hSsub : (S : Set X) ⊆ closedBall x r)
    (hSsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r / 2 < dist u v) :
    S.card < Finset.hypergraphRamsey 2 (fun _ : Fin (sraDoublingBins α) ↦ k) := by
  classical
  set M := Finset.hypergraphRamsey 2 (fun _ : Fin (sraDoublingBins α) ↦ k)
  by_contra hge; push Not at hge
  obtain ⟨S₀, hS₀S, hS₀card⟩ := Finset.exists_subset_card_eq hge
  let e : Fin M ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀card])).symm
  have hdist_bounds : ∀ {a b : Fin M}, a ≠ b →
      r / 2 < dist (e a : X) (e b : X) ∧ dist (e a : X) (e b : X) ≤ 2 * r := fun {a b} hab ↦ by
    have haS := hS₀S (e a).2; have hbS := hS₀S (e b).2
    refine ⟨hSsep _ haS _ hbS (fun h ↦ hab (e.injective (Subtype.ext h))), ?_⟩
    linarith [dist_triangle (e a : X) x (e b : X), mem_closedBall.mp (hSsub haS),
      mem_closedBall.mp (hSsub hbS), dist_comm x (e b : X)]
  let bin : ∀ {a b : Fin M}, a ≠ b → Fin (sraDoublingBins α) := fun hab ↦
    (exists_bin_of_mem_Ioc hα hr (hdist_bounds hab).1 (hdist_bounds hab).2).choose
  let c : {f : Finset (Fin M) // f.card = 2} → Fin (sraDoublingBins α) := fun f ↦
    bin (Finset.card_eq_two.mp f.2).choose_spec.choose_spec.1
  obtain ⟨j, T, hTcard, hTmono⟩ := Finset.isHypergraphRamsey_iff.mp
    (Finset.isHypergraphRamsey_hypergraphRamsey 2 (fun _ : Fin (sraDoublingBins α) ↦ k)) c
  let emb : Fin M ↪ X := ⟨fun i ↦ (e i : X), fun a b hab ↦ e.injective (Subtype.ext hab)⟩
  refine hSra (T.map emb) (by simp [hTcard])
    (isSraOn_of_dist_mem_Icc hα.le (t := (r / 2) * (1 + α) ^ (j : ℕ)) fun u hu v hv huv ↦ ?_)
  obtain ⟨a, haT, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
  obtain ⟨b, hbT, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  have hab : a ≠ b := fun h ↦ huv (congrArg emb h)
  have hcol := Finset.isUniformMono_iff.mp hTmono {a, b} (Finset.card_pair hab)
    (Finset.insert_subset_iff.mpr ⟨haT, Finset.singleton_subset_iff.mpr hbT⟩)
  set h2 := Finset.card_eq_two.mp (Finset.card_pair hab)
  have hdist_eq : dist (e h2.choose : X) (e h2.choose_spec.choose : X) = dist (emb a) (emb b) := by
    rcases pair_eq_cases hab h2.choose_spec.choose_spec.2.symm with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · rw [h2', h1]; rfl
    · rw [h2', h1, dist_comm]; rfl
  have hspec := (exists_bin_of_mem_Ioc hα hr (hdist_bounds h2.choose_spec.choose_spec.1).1
    (hdist_bounds h2.choose_spec.choose_spec.1).2).choose_spec
  change (r / 2) * (1 + α) ^ (bin h2.choose_spec.choose_spec.1 : ℕ) < _ ∧ _ ≤
    (r / 2) * (1 + α) ^ ((bin h2.choose_spec.choose_spec.1 : ℕ) + 1) at hspec
  change bin h2.choose_spec.choose_spec.1 = j at hcol; rw [hcol, hdist_eq] at hspec
  exact ⟨hspec.1.le, by rw [pow_succ] at hspec; linarith [hspec.2]⟩

/-- Quantitative $\mathrm{SRA}$-free $\implies$ doubling theorem: every `(k, α)`-`SRA`-free
pseudometric space (`0 < α`) is metric doubling with constant `Metric.sraDoublingConst k α`. -/
theorem isDoublingWith_of_isSraFree {X : Type*} [PseudoMetricSpace X] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (h : IsSraFree k α X) : IsDoublingWith (sraDoublingConst k α) X := by
  classical
  intro x r hr
  set M := Finset.hypergraphRamsey 2 (fun _ : Fin (sraDoublingBins α) ↦ k)
  let P : ℕ → Prop := fun n ↦ ∃ S : Finset X, S.card = n ∧ (S : Set X) ⊆ closedBall x r ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r / 2 < dist u v
  have hP0 : P 0 := ⟨∅, card_empty, by simp, fun _ hu ↦ (notMem_empty _ hu).elim⟩
  let m := Nat.findGreatest P (M - 1)
  obtain ⟨S, hScard, hSsub, hSsep⟩ := Nat.findGreatest_spec (Nat.zero_le (M - 1)) hP0
  refine ⟨S, hScard.trans_le (Nat.findGreatest_le (M - 1)), fun z hz ↦ ?_⟩
  by_contra hnot; simp only [mem_iUnion, mem_closedBall, not_exists, not_le] at hnot
  have hzS : z ∉ S := fun hzS ↦ by linarith [hnot z hzS, dist_self z]
  have hS'card : (insert z S).card = m + 1 := by rw [Finset.card_insert_of_notMem hzS, hScard]
  have hS'sub : ((insert z S : Finset X) : Set X) ⊆ closedBall x r := fun _ hw ↦
    (Finset.mem_insert.mp (Finset.mem_coe.mp hw)).elim (· ▸ hz) (hSsub ·)
  have hS'sep : ∀ u ∈ insert z S, ∀ v ∈ insert z S, u ≠ v → r / 2 < dist u v :=
    fun u hu v hv huv ↦ by
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      exacts [(huv rfl).elim, hnot v hvS, by rw [dist_comm]; exact hnot u huS,
        hSsep u huS v hvS huv]
  have hlt := hS'card ▸ card_lt_hypergraphRamsey_of_separated hα hr h x hS'sub hS'sep
  have hle : m + 1 ≤ m := Nat.le_findGreatest (by omega) ⟨insert z S, hS'card, hS'sub, hS'sep⟩
  omega

/-- Every `(k, α)`-`SRA`-free pseudometric space (`0 < α`) is a doubling space. -/
theorem isDoubling_of_isSraFree {X : Type*} [PseudoMetricSpace X] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (h : IsSraFree k α X) : IsDoubling X :=
  (isDoublingWith_of_isSraFree hα h).isDoubling

/-- Uniform existential formulation: for all `k : ℕ` and `0 < α`, there exists `N : ℕ` such that
every `(k, α)`-`SRA`-free pseudometric space is metric doubling with constant `N`. -/
theorem exists_isDoublingWith_of_isSraFree.{u} (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, ∀ (X : Type u) [PseudoMetricSpace X], IsSraFree k α X → IsDoublingWith N X :=
  ⟨sraDoublingConst k α, fun _ _ h ↦ isDoublingWith_of_isSraFree hα h⟩

end SraFreeToDoubling

/-! ### 6. Nontrivial Positive and Negative Models -/

section Models

/-- Every ultrametric space satisfies `Metric.IsSra α` for every `0 ≤ α`. -/
theorem isSra_of_isUltrametricDist {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    {α : ℝ} (hα : 0 ≤ α) : IsSra α X :=
  (isSra_zero_iff_isUltrametricDist.mpr ‹IsUltrametricDist X›).mono hα

/-- No infinite ultrametric space is `(k, α)`-`SRA`-free for any `k : ℕ` and `0 ≤ α`. -/
theorem not_isSraFree_of_isUltrametricDist_of_infinite {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] [Infinite X] (k : ℕ) {α : ℝ} (hα : 0 ≤ α) : ¬ IsSraFree k α X := by
  intro hfree; obtain ⟨Y, hYcard⟩ := Infinite.exists_subset_card_eq X k
  exact hfree Y hYcard ((isSra_of_isUltrametricDist hα).isSraOn (Y : Set X))

/-- The real line `ℝ` is `(3, α)`-`SRA`-free for every `α < 1`. -/
theorem isSraFree_three_real {α : ℝ} (hα : α < 1) : IsSraFree 3 α ℝ := by
  rw [isSraFree_iff]; intro Y hYcard
  let g := Y.orderEmbOfFin hYcard
  have hg01 : g 0 < g 1 := g.strictMono (by decide)
  have hg12 : g 1 < g 2 := g.strictMono (by decide)
  refine ⟨g 0, Finset.orderEmbOfFin_mem Y hYcard 0, g 2, Finset.orderEmbOfFin_mem Y hYcard 2,
    g 1, Finset.orderEmbOfFin_mem Y hYcard 1, ?_, ?_⟩ <;>
  · rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith),
      abs_of_neg (by linarith), abs_of_neg (by linarith)]; nlinarith

/-- The real line `ℝ` does not satisfy `Metric.IsSra α ℝ` for any `α < 1`. -/
theorem not_isSra_real {α : ℝ} (hα : α < 1) : ¬ IsSra α ℝ := fun h ↦ by
  have hcard : ({0, 1, 2} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> norm_num
  exact isSraFree_three_real hα ({0, 1, 2} : Finset ℝ) hcard (h.isSraOn _)

/-- The real line `ℝ` satisfies global `Metric.IsATBWith ε 3 ℝ` for every `0 < ε`. -/
theorem isATBWith_three_real {ε : ℝ} (hε : 0 < ε) : IsATBWith ε 3 ℝ := fun p y hy ↦ by
  have hsame : ∀ {i j : Fin 3}, i ≠ j → ((y i < p ∧ y j < p) ∨ (p < y i ∧ p < y j)) →
      ∃ a b : Fin 3, a ≠ b ∧ comparisonAngle p (y a) (y b) < ε := fun {i j} hij hs ↦ by
    have hzero : comparisonAngle p (y i) (y j) = 0 := by
      rw [comparisonAngle_eq_zero_iff (hy i) (hy j), Real.dist_eq, Real.dist_eq, Real.dist_eq]
      rcases hs with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [abs_of_pos (by linarith : 0 < p - y i), abs_of_pos (by linarith : 0 < p - y j),
          show p - y i - (p - y j) = y j - y i by ring, abs_sub_comm]
      · rw [abs_of_neg (by linarith : p - y i < 0), abs_of_neg (by linarith : p - y j < 0),
          show -(p - y i) - -(p - y j) = y i - y j by ring]
    exact ⟨i, j, hij, by rwa [hzero]⟩
  rcases lt_or_gt_of_ne (hy 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hy 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hy 2) with h2 | h2
  all_goals first
    | exact hsame (by decide : (0 : Fin 3) ≠ 1) (Or.inl ⟨h0, h1⟩)
    | exact hsame (by decide : (0 : Fin 3) ≠ 2) (Or.inl ⟨h0, h2⟩)
    | exact hsame (by decide : (1 : Fin 3) ≠ 2) (Or.inl ⟨h1, h2⟩)
    | exact hsame (by decide : (0 : Fin 3) ≠ 1) (Or.inr ⟨h0, h1⟩)
    | exact hsame (by decide : (0 : Fin 3) ≠ 2) (Or.inr ⟨h0, h2⟩)
    | exact hsame (by decide : (1 : Fin 3) ≠ 2) (Or.inr ⟨h1, h2⟩)

/-- The real line `ℝ` is globally `ATB(ε)` for every `0 < ε`. -/
theorem isATB_real {ε : ℝ} (hε : 0 < ε) : IsATB ε ℝ := (isATBWith_three_real hε).isATB

private noncomputable def scaledBasisBCF (r : ℝ) (n : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k = n then r else 0) |r| fun a b ↦ by
    by_cases ha : a = n <;> by_cases hb : b = n <;> simp [ha, hb, Real.dist_eq]

private lemma dist_scaledBasisBCF_zero {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    dist (scaledBasisBCF r n) 0 = r := by
  refine le_antisymm ((BoundedContinuousFunction.dist_le hr).mpr fun k ↦ ?_) ?_
  · change dist (if k = n then r else 0) 0 ≤ r
    by_cases hk : k = n <;> simp [hk, abs_of_nonneg hr, hr]
  · simpa [scaledBasisBCF, Real.dist_eq, abs_of_nonneg hr] using
      BoundedContinuousFunction.dist_coe_le_dist (f := scaledBasisBCF r n) (g := 0) n

private lemma dist_scaledBasisBCF_eq {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} (hmn : m ≠ n) :
    dist (scaledBasisBCF r m) (scaledBasisBCF r n) = r := by
  refine le_antisymm ((BoundedContinuousFunction.dist_le hr).mpr fun k ↦ ?_) ?_
  · change dist (if k = m then r else 0) (if k = n then r else 0) ≤ r
    by_cases hm : k = m <;> by_cases hn : k = n <;>
      simp [hm, hn, hmn, hmn.symm, Real.dist_eq, abs_of_nonneg hr, hr]
  · simpa [scaledBasisBCF, hmn, Real.dist_eq, abs_of_nonneg hr] using
      BoundedContinuousFunction.dist_coe_le_dist (f := scaledBasisBCF r m)
        (g := scaledBasisBCF r n) m

/-- Concrete infinite nontrivial `SRA(0)` (ultrametric) subspace inside `ℕ →ᵇ ℝ`. -/
theorem exists_infinite_isSra_zero_subtype :
    ∃ S : Set (ℕ →ᵇ ℝ), S.Infinite ∧ IsSra 0 S ∧
      ∀ (k : ℕ) {α : ℝ}, 0 ≤ α → ¬ IsSraFree k α S := by
  let S : Set (ℕ →ᵇ ℝ) := Set.range (scaledBasisBCF 1)
  have hinf : S.Infinite := Set.infinite_range_of_injective fun m n hmn ↦ by
    by_contra hne; have h1 := dist_scaledBasisBCF_eq zero_le_one hne
    rw [hmn, dist_self] at h1; linarith
  have hultra : IsUltrametricDist S := ⟨fun ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ ⟨_, c, rfl⟩ ↦ by
    change dist (scaledBasisBCF 1 a) (scaledBasisBCF 1 c) ≤
      max (dist (scaledBasisBCF 1 a) (scaledBasisBCF 1 b))
        (dist (scaledBasisBCF 1 b) (scaledBasisBCF 1 c))
    by_cases hac : a = c
    · subst hac; simp [dist_self, le_max_iff]
    · rw [dist_scaledBasisBCF_eq zero_le_one hac]
      by_cases hab : a = b
      · subst hab; rw [dist_scaledBasisBCF_eq zero_le_one hac]; exact le_max_right _ _
      · rw [dist_scaledBasisBCF_eq zero_le_one hab]; exact le_max_left _ _⟩
  have : Infinite S := hinf.to_subtype
  exact ⟨S, hinf, isSra_zero_iff_isUltrametricDist.mpr hultra, fun k {α} hα ↦
    not_isSraFree_of_isUltrametricDist_of_infinite (X := S) k hα⟩

/-- `ℕ →ᵇ ℝ` is not `(k, α)`-`SRA`-free for any `k : ℕ` and `0 ≤ α`. -/
theorem not_isSraFree_boundedContinuousFunction_nat_real (k : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ¬ IsSraFree k α (ℕ →ᵇ ℝ) := fun hfree ↦
  let ⟨S, _, _, hnot⟩ := exists_infinite_isSra_zero_subtype; hnot k hα (hfree.subtype S)

/-- The origin in `ℕ →ᵇ ℝ` fails pointwise `Metric.IsATBAt ε` for every `ε ≤ π / 3`. -/
theorem not_isATBAt_zero_boundedContinuousFunction_nat_real {ε : ℝ} (hε : ε ≤ Real.pi / 3) :
    ¬ IsATBAt ε (0 : ℕ →ᵇ ℝ) := by
  rintro ⟨L, R, hR, hATB⟩
  have hr : 0 < R / 2 := half_pos hR
  let y : Fin L → (ℕ →ᵇ ℝ) := fun i ↦ scaledBasisBCF (R / 2) i.1
  obtain ⟨i, j, hij, hang⟩ := hATB y fun i ↦
    ⟨by rw [mem_ball, dist_scaledBasisBCF_zero hr.le]; linarith, fun h0 ↦ by
      have hd : dist (y i) 0 = R / 2 := dist_scaledBasisBCF_zero hr.le i.1
      rw [Set.mem_singleton_iff.mp h0, dist_self] at hd; linarith⟩
  have hcos : comparisonCos (0 : ℕ →ᵇ ℝ) (y i) (y j) = 1 / 2 := by
    rw [comparisonCos_def, dist_comm 0 (y i), dist_comm 0 (y j),
      dist_scaledBasisBCF_zero hr.le, dist_scaledBasisBCF_zero hr.le,
      dist_scaledBasisBCF_eq hr.le (Fin.val_ne_of_ne hij)]
    have hrne : R / 2 ≠ 0 := hr.ne'; field_simp; ring
  have hpi3 : comparisonAngle (0 : ℕ →ᵇ ℝ) (y i) (y j) = Real.pi / 3 := by
    rw [comparisonAngle_def, hcos, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  linarith

/-- `ℕ →ᵇ ℝ` is not locally `ATB(ε)` for any `ε ≤ π / 3`. -/
theorem not_isLocallyATB_boundedContinuousFunction_nat_real {ε : ℝ} (hε : ε ≤ Real.pi / 3) :
    ¬ IsLocallyATB ε (ℕ →ᵇ ℝ) :=
  fun h ↦ not_isATBAt_zero_boundedContinuousFunction_nat_real hε (h.isATBAt 0)

/-- `ℕ →ᵇ ℝ` is not globally `ATB(ε)` for any `ε ≤ π / 3`. -/
theorem not_isATB_boundedContinuousFunction_nat_real {ε : ℝ} (hε : ε ≤ Real.pi / 3) :
    ¬ IsATB ε (ℕ →ᵇ ℝ) :=
  fun h ↦ not_isLocallyATB_boundedContinuousFunction_nat_real hε h.isLocallyATB

end Models

end Metric

end
