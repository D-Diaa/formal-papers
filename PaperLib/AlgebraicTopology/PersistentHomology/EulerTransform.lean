module

public import PaperLib.ModelTheory.OMinimality.EulerCharacteristic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.ModelTheory.OMinimality.EulerFubini
import PaperLib.ModelTheory.OMinimality.EulerPermutation
import PaperLib.ModelTheory.OMinimality.RealClosedField
import Mathlib.NumberTheory.Real.Irrational

/-!
# Semialgebraic Euler Characteristic Transform and Radon–Fubini Injectivity

Euclidean semialgebraic sets and their o-minimal Euler characteristic on
`EuclideanSpace ℝ (Fin d)`, directional height sublevel filtrations, the Euler characteristic
transform over unit directions `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, Schapira's
pointwise Radon–Euler inversion identity, injectivity of the Euler characteristic transform on
bounded and compact Euclidean semialgebraic sets in positive ambient dimension, and sharpness
counterexamples when `d = 0`, when boundedness is dropped, or when semialgebraicity is dropped.

## Main declarations

- `AlgebraicTopology.IsEuclideanSemialgebraic`, `AlgebraicTopology.euclideanEulerChar`:
  semialgebraic subsets of `EuclideanSpace ℝ (Fin d)` and their canonical o-minimal Euler
  characteristic, with Boolean closure, affine half-space and Euclidean ball/sphere closure,
  finite additivity, inclusion-exclusion, and nondegenerate closed half-space vanishing.
- `AlgebraicTopology.heightSublevel`, `AlgebraicTopology.eulerCharTransform`: directional height
  sublevel sets `{x ∈ M | inner ℝ x v ≤ t}` and the Euler characteristic transform on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ`.
- `AlgebraicTopology.realSemialgebraicEulerChar_radonIncidence`: pointwise Radon–Euler inversion
  identity `χ({(x, u) | x ∈ S ∧ ⟨x - p₀, u⟩ ≤ 0}) = (-1)^d · 1_S(p₀)`.
- `AlgebraicTopology.eulerCharTransform_injective_of_isBounded`,
  `AlgebraicTopology.eulerCharTransform_eq_iff_of_isBounded`,
  `AlgebraicTopology.eulerCharTransform_injective_of_isCompact`,
  `AlgebraicTopology.eulerCharTransform_eq_iff_of_isCompact`: injectivity of the Euler
  characteristic transform on bounded and compact semialgebraic subsets of `ℝ^d` (`[NeZero d]`).
- `AlgebraicTopology.eulerCharTransform_univ`,
  `AlgebraicTopology.exists_eulerCharTransform_noninjective_dim_zero`,
  `AlgebraicTopology.exists_eulerCharTransform_noninjective_unbounded`,
  `AlgebraicTopology.exists_eulerCharTransform_noninjective_not_semialgebraic`: hypothesis-sharpness
  counterexamples for `d = 0`, unbounded semialgebraic sets, and bounded non-semialgebraic sets.

## Source correspondence

- Pierre Schapira, *Operations on constructible functions*, *Journal of Pure and Applied Algebra*
  72(1) (1991), 83–93; and Pierre Schapira, *Tomography of constructible functions*, in *Applied
  Algebra, Algebraic Algorithms and Error-Correcting Codes (AAECC-11)*, Lecture Notes in Computer
  Science, vol. 948, Springer (1995), 427–435.
- Katharine Turner, Sayan Mukherjee, and Doug M. Boyer, *Persistent homology transform for
  modeling shapes and surfaces*, *Information and Inference: A Journal of the IMA* 3(4) (2014),
  310–344.
- Robert Ghrist, Rachel Levanger, and Huy Mai, *Persistent homology and Euler integral transforms*,
  *Journal of Applied and Computational Topology* 2(1–2) (2018), 55–60.
- Justin Curry, Sayan Mukherjee, and Katharine Turner, *How many directions determine a shape and
  other sufficiency results for two topological transforms*, *Transactions of the American
  Mathematical Society, Series B* 9 (2022), 1006–1043.
- Specification outline (`\label{subsec:euler-char-transform}`):
  - `\label{def:euclidean-semialgebraic-euler}`: `IsEuclideanSemialgebraic`,
    `isEuclideanSemialgebraic_def`, `isEuclideanSemialgebraic_iff`,
    `isEuclideanSemialgebraic_iff_image_ofLp`, `isEuclideanSemialgebraic_empty`,
    `isEuclideanSemialgebraic_univ`, `isEuclideanSemialgebraic_singleton`,
    `IsEuclideanSemialgebraic.union`, `IsEuclideanSemialgebraic.inter`,
    `IsEuclideanSemialgebraic.compl`, `IsEuclideanSemialgebraic.diff`,
    `isEuclideanSemialgebraic_biUnion_finset`, `isEuclideanSemialgebraic_halfspace_le`,
    `isEuclideanSemialgebraic_halfspace_lt`, `isEuclideanSemialgebraic_hyperplane`,
    `isEuclideanSemialgebraic_closedBall`, `isEuclideanSemialgebraic_ball`,
    `isEuclideanSemialgebraic_sphere`, `euclideanEulerChar`, `euclideanEulerChar_def`,
    `euclideanEulerChar_of_not_isEuclideanSemialgebraic`, `euclideanEulerChar_empty`,
    `euclideanEulerChar_univ`, `euclideanEulerChar_singleton`,
    `IsEuclideanSemialgebraic.euclideanEulerChar_union_add_inter`,
    `IsEuclideanSemialgebraic.euclideanEulerChar_union_of_disjoint`,
    `IsEuclideanSemialgebraic.euclideanEulerChar_diff_of_subset`,
    `euclideanEulerChar_halfspace_eq_zero`.
  - `\label{def:euler-char-transform}`: `heightSublevel`, `heightSublevel_def`,
    `mem_heightSublevel_iff`, `heightSublevel_empty`, `heightSublevel_subset`,
    `heightSublevel_mono`, `heightSublevel_eq_self_of_forall_le`, `heightSublevel_zero_of_nonneg`,
    `heightSublevel_zero_of_neg`, `heightSublevel_smul_pos`,
    `IsEuclideanSemialgebraic.heightSublevel`, `eulerCharTransform`, `eulerCharTransform_def`,
    `eulerCharTransform_empty`, `eulerCharTransform_eq_euclideanEulerChar_of_forall_norm_le`,
    `eulerCharTransform_eq_zero_of_forall_norm_le`.
  - `\label{thm:euler-char-transform-injective}`: `realSemialgebraicEulerChar_radonIncidence`,
    `eulerCharTransform_injective_of_isBounded`, `eulerCharTransform_eq_iff_of_isBounded`,
    `eulerCharTransform_injective_of_isCompact`, `eulerCharTransform_eq_iff_of_isCompact`.
  - `\label{prop:euler-char-transform-sharpness}`: `eulerCharTransform_univ`,
    `exists_eulerCharTransform_noninjective_dim_zero`,
    `exists_eulerCharTransform_noninjective_unbounded`,
    `exists_eulerCharTransform_noninjective_not_semialgebraic`.
-/

@[expose] public section

namespace AlgebraicTopology

open FirstOrder.Language MvPolynomial Set TauCeti

section EuclideanSemialgebraic

/-- A subset `M ⊆ EuclideanSpace ℝ (Fin d)` is semialgebraic when its coordinate preimage
`WithLp.toLp 2 ⁻¹' M ⊆ Fin d → ℝ` satisfies `TauCeti.IsSemialgebraic`. -/
def IsEuclideanSemialgebraic {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' M)

lemma isEuclideanSemialgebraic_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) :
    IsEuclideanSemialgebraic M = TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' M) := rfl

/-- Coordinate preimage characterization of `IsEuclideanSemialgebraic`. -/
lemma isEuclideanSemialgebraic_iff {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanSemialgebraic M ↔ TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' M) := Iff.rfl

/-- Characterization of `IsEuclideanSemialgebraic` via `WithLp.ofLp '' M`. -/
theorem isEuclideanSemialgebraic_iff_image_ofLp {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanSemialgebraic M ↔ TauCeti.IsSemialgebraic (WithLp.ofLp '' M) := by
  have heq : WithLp.toLp 2 ⁻¹' M = WithLp.ofLp '' M := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [isEuclideanSemialgebraic_iff, heq]

/-- The empty subset of `EuclideanSpace ℝ (Fin d)` is semialgebraic. -/
@[simp]
theorem isEuclideanSemialgebraic_empty {d : ℕ} :
    IsEuclideanSemialgebraic (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  isSemialgebraic_empty

/-- The ambient space `Set.univ ⊆ EuclideanSpace ℝ (Fin d)` is semialgebraic. -/
@[simp]
theorem isEuclideanSemialgebraic_univ {d : ℕ} :
    IsEuclideanSemialgebraic (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  isSemialgebraic_univ

/-- Every singleton `{x} ⊆ EuclideanSpace ℝ (Fin d)` is semialgebraic. -/
@[simp]
theorem isEuclideanSemialgebraic_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsEuclideanSemialgebraic ({x} : Set (EuclideanSpace ℝ (Fin d))) := by
  have heq : WithLp.toLp 2 ⁻¹' ({x} : Set (EuclideanSpace ℝ (Fin d))) = {WithLp.ofLp x} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by simpa using congr_arg WithLp.ofLp h, fun h ↦ by simp [h]⟩
  exact isEuclideanSemialgebraic_iff.mpr (heq ▸ isSemialgebraic_singleton (WithLp.ofLp x))

/-- Binary union closure for `IsEuclideanSemialgebraic`. -/
theorem IsEuclideanSemialgebraic.union {d : ℕ} {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsEuclideanSemialgebraic M₁) (h₂ : IsEuclideanSemialgebraic M₂) :
    IsEuclideanSemialgebraic (M₁ ∪ M₂) :=
  IsSemialgebraic.union h₁ h₂

/-- Binary intersection closure for `IsEuclideanSemialgebraic`. -/
theorem IsEuclideanSemialgebraic.inter {d : ℕ} {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsEuclideanSemialgebraic M₁) (h₂ : IsEuclideanSemialgebraic M₂) :
    IsEuclideanSemialgebraic (M₁ ∩ M₂) :=
  IsSemialgebraic.inter h₁ h₂

/-- Complement closure for `IsEuclideanSemialgebraic`. -/
theorem IsEuclideanSemialgebraic.compl {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsEuclideanSemialgebraic M) :
    IsEuclideanSemialgebraic Mᶜ :=
  IsSemialgebraic.compl h

/-- Set-difference closure for `IsEuclideanSemialgebraic`. -/
theorem IsEuclideanSemialgebraic.diff {d : ℕ} {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsEuclideanSemialgebraic M₁) (h₂ : IsEuclideanSemialgebraic M₂) :
    IsEuclideanSemialgebraic (M₁ \ M₂) :=
  h₁.inter h₂.compl

/-- Finite `Finset`-indexed union closure for `IsEuclideanSemialgebraic`. -/
theorem isEuclideanSemialgebraic_biUnion_finset {ι : Type*} {d : ℕ} (I : Finset ι)
    {A : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hsemi : ∀ i ∈ I, IsEuclideanSemialgebraic (A i)) :
    IsEuclideanSemialgebraic (⋃ i ∈ I, A i) := by
  rw [isEuclideanSemialgebraic_iff, Set.preimage_iUnion₂]
  exact isSemialgebraic_biUnion_finset I hsemi

private lemma inner_euclidean_eq_sum {d : ℕ} (x u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x u = ∑ i : Fin d, u i * x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl

private lemma inner_toLp_eq_sum {d : ℕ} (x : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (WithLp.toLp 2 x) u = ∑ i : Fin d, u i * x i :=
  inner_euclidean_eq_sum (WithLp.toLp 2 x) u

/-- Every closed affine half-space `{x | inner ℝ x u ≤ c}` in `EuclideanSpace ℝ (Fin d)` is
semialgebraic. -/
theorem isEuclideanSemialgebraic_halfspace_le {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsEuclideanSemialgebraic {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u ≤ c} := by
  rw [isEuclideanSemialgebraic_iff]
  convert isSemialgebraic_eval_le (∑ i : Fin d, MvPolynomial.C (u i) * X i)
    (MvPolynomial.C c) using 1
  ext x; simp [inner_toLp_eq_sum]

/-- Every open affine half-space `{x | inner ℝ x u < c}` in `EuclideanSpace ℝ (Fin d)` is
semialgebraic. -/
theorem isEuclideanSemialgebraic_halfspace_lt {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsEuclideanSemialgebraic {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u < c} := by
  rw [isEuclideanSemialgebraic_iff]
  convert isSemialgebraic_eval_lt (∑ i : Fin d, MvPolynomial.C (u i) * X i)
    (MvPolynomial.C c) using 1
  ext x; simp [inner_toLp_eq_sum]

/-- Every affine hyperplane `{x | inner ℝ x u = c}` in `EuclideanSpace ℝ (Fin d)` is
semialgebraic. -/
theorem isEuclideanSemialgebraic_hyperplane {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsEuclideanSemialgebraic {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u = c} := by
  rw [isEuclideanSemialgebraic_iff]
  convert isSemialgebraic_eval_eq (∑ i : Fin d, MvPolynomial.C (u i) * X i)
    (MvPolynomial.C c) using 1
  ext x; simp [inner_toLp_eq_sum]

private lemma norm_sub_sq_toLp {d : ℕ} (x : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 x - c‖ ^ 2 = ∑ i : Fin d, (x i - c i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

/-- Every closed Euclidean ball `Metric.closedBall c r ⊆ EuclideanSpace ℝ (Fin d)` is
semialgebraic. -/
theorem isEuclideanSemialgebraic_closedBall {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsEuclideanSemialgebraic (Metric.closedBall c r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isEuclideanSemialgebraic_empty
  · rw [isEuclideanSemialgebraic_iff]
    convert isSemialgebraic_eval_le (∑ i : Fin d, (X i - MvPolynomial.C (c i)) ^ 2)
      (MvPolynomial.C (r ^ 2)) using 1
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq, map_sum,
      map_pow, map_sub, eval_X, eval_C]
    rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_sub_sq_toLp]

/-- Every open Euclidean ball `Metric.ball c r ⊆ EuclideanSpace ℝ (Fin d)` is semialgebraic. -/
theorem isEuclideanSemialgebraic_ball {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsEuclideanSemialgebraic (Metric.ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]
    exact isEuclideanSemialgebraic_empty
  · rw [isEuclideanSemialgebraic_iff]
    convert isSemialgebraic_eval_lt (∑ i : Fin d, (X i - MvPolynomial.C (c i)) ^ 2)
      (MvPolynomial.C (r ^ 2)) using 1
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq, map_sum,
      map_pow, map_sub, eval_X, eval_C]
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sub_sq_toLp]

/-- Every Euclidean sphere `Metric.sphere c r ⊆ EuclideanSpace ℝ (Fin d)` is semialgebraic. -/
theorem isEuclideanSemialgebraic_sphere {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsEuclideanSemialgebraic (Metric.sphere c r) := by
  rw [← Metric.closedBall_sdiff_ball]
  exact (isEuclideanSemialgebraic_closedBall c r).diff (isEuclideanSemialgebraic_ball c r)

end EuclideanSemialgebraic

section EuclideanEulerChar

/-- Canonical o-minimal Euler characteristic of a subset `M ⊆ EuclideanSpace ℝ (Fin d)`, defined
via `TauCeti.realSemialgebraicEulerChar` on `WithLp.toLp 2 ⁻¹' M` (and returning `0` when `M` is
not semialgebraic). -/
noncomputable def euclideanEulerChar {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) : ℤ :=
  TauCeti.realSemialgebraicEulerChar (WithLp.toLp 2 ⁻¹' M)

lemma euclideanEulerChar_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanEulerChar M = TauCeti.realSemialgebraicEulerChar (WithLp.toLp 2 ⁻¹' M) := rfl

/-- Outside semialgebraic sets, `euclideanEulerChar` takes the guard value `0`. -/
theorem euclideanEulerChar_of_not_isEuclideanSemialgebraic {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : ¬ IsEuclideanSemialgebraic M) :
    euclideanEulerChar M = 0 :=
  realSemialgebraicEulerChar_of_not_isSemialgebraic hM

@[simp, grind =]
theorem euclideanEulerChar_empty {d : ℕ} :
    euclideanEulerChar (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  realSemialgebraicEulerChar_empty d

@[simp, grind =]
theorem euclideanEulerChar_univ {d : ℕ} :
    euclideanEulerChar (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = (-1 : ℤ) ^ d :=
  realSemialgebraicEulerChar_univ d

@[simp, grind =]
theorem euclideanEulerChar_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanEulerChar ({x} : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  have heq : WithLp.toLp 2 ⁻¹' ({x} : Set (EuclideanSpace ℝ (Fin d))) = {WithLp.ofLp x} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by simpa using congr_arg WithLp.ofLp h, fun h ↦ by simp [h]⟩
  rw [euclideanEulerChar_def, heq, realSemialgebraicEulerChar_singleton]

/-- Inclusion-exclusion `χ(M₁ ∪ M₂) + χ(M₁ ∩ M₂) = χ(M₁) + χ(M₂)` for semialgebraic subsets of
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsEuclideanSemialgebraic.euclideanEulerChar_union_add_inter {d : ℕ}
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))} (h₁ : IsEuclideanSemialgebraic M₁)
    (h₂ : IsEuclideanSemialgebraic M₂) :
    euclideanEulerChar (M₁ ∪ M₂) + euclideanEulerChar (M₁ ∩ M₂) =
      euclideanEulerChar M₁ + euclideanEulerChar M₂ :=
  IsSemialgebraic.realSemialgebraicEulerChar_union_add_inter h₁ h₂

/-- Finite disjoint additivity `χ(M₁ ∪ M₂) = χ(M₁) + χ(M₂)` for disjoint semialgebraic subsets of
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsEuclideanSemialgebraic.euclideanEulerChar_union_of_disjoint {d : ℕ}
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))} (h₁ : IsEuclideanSemialgebraic M₁)
    (h₂ : IsEuclideanSemialgebraic M₂) (hdisj : Disjoint M₁ M₂) :
    euclideanEulerChar (M₁ ∪ M₂) = euclideanEulerChar M₁ + euclideanEulerChar M₂ :=
  IsSemialgebraic.realSemialgebraicEulerChar_union_of_disjoint h₁ h₂
    (hdisj.preimage (WithLp.toLp 2))

/-- Relative complement subtraction `χ(M₂ \ M₁) = χ(M₂) - χ(M₁)` for semialgebraic `M₁ ⊆ M₂`. -/
theorem IsEuclideanSemialgebraic.euclideanEulerChar_diff_of_subset {d : ℕ}
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))} (h₁ : IsEuclideanSemialgebraic M₁)
    (h₂ : IsEuclideanSemialgebraic M₂) (hsub : M₁ ⊆ M₂) :
    euclideanEulerChar (M₂ \ M₁) = euclideanEulerChar M₂ - euclideanEulerChar M₁ := by
  have hunion : M₁ ∪ (M₂ \ M₁) = M₂ := Set.union_sdiff_cancel hsub
  have hadd := h₁.euclideanEulerChar_union_of_disjoint (h₂.diff h₁) disjoint_sdiff_self_right
  rw [hunion] at hadd
  linarith

/-- Every closed affine half-space `{x | inner ℝ x u ≤ c}` in `EuclideanSpace ℝ (Fin d)` with
nonzero normal vector `u ≠ 0` has Euler characteristic `0`. -/
theorem euclideanEulerChar_halfspace_eq_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (c : ℝ) :
    euclideanEulerChar {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u ≤ c} = 0 := by
  have hu' : WithLp.ofLp u ≠ 0 := fun h ↦ hu (WithLp.ofLp_injective 2 h)
  have heq : WithLp.toLp 2 ⁻¹' {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u ≤ c} =
      {w : Fin d → ℝ | ∑ i : Fin d, (WithLp.ofLp u) i * w i ≤ c} := by
    ext w; simp [inner_toLp_eq_sum]
  rw [euclideanEulerChar_def, heq]
  exact realSemialgebraicEulerChar_halfspace_eq_zero hu' c

end EuclideanEulerChar

section HeightSublevelsAndTransform

/-- Directional height sublevel set `{x ∈ M | inner ℝ x v ≤ t}` of `M ⊆ EuclideanSpace ℝ (Fin d)`
along direction `v` at threshold `t`. -/
def heightSublevel {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ M | inner ℝ x v ≤ t}

lemma heightSublevel_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    heightSublevel M v t = {x ∈ M | inner ℝ x v ≤ t} := rfl

@[simp, grind =]
theorem mem_heightSublevel_iff {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ heightSublevel M v t ↔ x ∈ M ∧ inner ℝ x v ≤ t := Iff.rfl

@[simp, grind =]
theorem heightSublevel_empty {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    heightSublevel (∅ : Set (EuclideanSpace ℝ (Fin d))) v t = ∅ := by
  ext x; simp

/-- Every directional height sublevel set is a subset of `M`. -/
theorem heightSublevel_subset {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    heightSublevel M v t ⊆ M :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `t ↦ heightSublevel M v t`. -/
theorem heightSublevel_mono {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Monotone (heightSublevel M v) :=
  fun _ _ hab _ hx ↦ ⟨hx.1, hx.2.trans hab⟩

/-- Stabilization `heightSublevel M v t = M` when `inner ℝ x v ≤ t` for all `x ∈ M`. -/
theorem heightSublevel_eq_self_of_forall_le {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} {t : ℝ} (h : ∀ x ∈ M, inner ℝ x v ≤ t) :
    heightSublevel M v t = M :=
  Set.Subset.antisymm (heightSublevel_subset M v t) fun x hx ↦ ⟨hx, h x hx⟩

/-- Along the zero vector with threshold `0 ≤ t`, `heightSublevel M 0 t = M`. -/
theorem heightSublevel_zero_of_nonneg {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}
    (ht : 0 ≤ t) :
    heightSublevel M 0 t = M := by
  ext x; simp [ht]

/-- Along the zero vector with threshold `t < 0`, `heightSublevel M 0 t = ∅`. -/
theorem heightSublevel_zero_of_neg {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}
    (ht : t < 0) :
    heightSublevel M 0 t = ∅ := by
  ext x; simp [not_le.mpr ht]

/-- Positive rescaling identity `heightSublevel M (r • v) t = heightSublevel M v (t / r)` for
`0 < r`. -/
theorem heightSublevel_smul_pos {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    heightSublevel M (r • v) t = heightSublevel M v (t / r) := by
  ext x
  simp only [mem_heightSublevel_iff, inner_smul_right, le_div_iff₀ hr, mul_comm r]

/-- Preservation of `IsEuclideanSemialgebraic` under `heightSublevel`. -/
theorem IsEuclideanSemialgebraic.heightSublevel {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : IsEuclideanSemialgebraic M) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsEuclideanSemialgebraic (AlgebraicTopology.heightSublevel M v t) :=
  hM.inter (isEuclideanSemialgebraic_halfspace_le v t)

/-- **Euler Characteristic Transform (ECT)** of a Euclidean shape `M ⊆ EuclideanSpace ℝ (Fin d)`:
assigns to each unit direction `v ∈ S^(d - 1)` and height threshold `t ∈ ℝ` the o-minimal Euler
characteristic `χ({x ∈ M | inner ℝ x v.1 ≤ t})`. -/
noncomputable def eulerCharTransform {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) : ℤ :=
  euclideanEulerChar (heightSublevel M v.1 t)

lemma eulerCharTransform_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    eulerCharTransform M v t = euclideanEulerChar (heightSublevel M v.1 t) := rfl

@[simp, grind =]
theorem eulerCharTransform_empty {d : ℕ} :
    eulerCharTransform (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  ext v t; simp [eulerCharTransform_def]

/-- Stabilization of `eulerCharTransform M v t` at `euclideanEulerChar M` whenever `‖x‖ ≤ R ≤ t`
for all `x ∈ M`. -/
theorem eulerCharTransform_eq_euclideanEulerChar_of_forall_norm_le {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {R t : ℝ} (hM : ∀ x ∈ M, ‖x‖ ≤ R) (ht : R ≤ t)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    eulerCharTransform M v t = euclideanEulerChar M := by
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [eulerCharTransform_def, heightSublevel_eq_self_of_forall_le fun x hx ↦
    (real_inner_le_norm x v.1).trans ((by rw [hv, mul_one]; exact hM x hx : ‖x‖ * ‖v.1‖ ≤ R).trans
      ht)]

/-- Vanishing of `eulerCharTransform M v t` whenever `‖x‖ ≤ R` on `M` and `t < -R`. -/
theorem eulerCharTransform_eq_zero_of_forall_norm_le {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {R t : ℝ} (hM : ∀ x ∈ M, ‖x‖ ≤ R) (ht : t < -R)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    eulerCharTransform M v t = 0 := by
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hemp : heightSublevel M v.1 t = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hxM, hxt⟩ ↦ by
    have hlow : -R ≤ inner ℝ x v.1 := by
      have habs : |inner ℝ x v.1| ≤ R :=
        (abs_real_inner_le_norm x v.1).trans (by rw [hv, mul_one]; exact hM x hxM)
      linarith [(abs_le.mp habs).1]
    linarith
  rw [eulerCharTransform_def, hemp, euclideanEulerChar_empty]

end HeightSublevelsAndTransform

section RadonFubiniInjectivity

private lemma isSemialgebraic_radonIncidence {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : IsSemialgebraic S) (p₀ : Fin d → ℝ) :
    IsSemialgebraic {z : Fin (d + d) → ℝ |
      (fun i ↦ z (Fin.castAdd d i)) ∈ S ∧
        ∑ i : Fin d, (z (Fin.castAdd d i) - p₀ i) * z (Fin.natAdd d i) ≤ 0} := by
  have h₁ : IsSemialgebraic {z : Fin (d + d) → ℝ | (fun i ↦ z (Fin.castAdd d i)) ∈ S} :=
    hS.preimage_comp (Fin.castAdd d)
  have h₂ : IsSemialgebraic {z : Fin (d + d) → ℝ |
      ∑ i : Fin d, (z (Fin.castAdd d i) - p₀ i) * z (Fin.natAdd d i) ≤ 0} := by
    convert isSemialgebraic_eval_le
      (∑ i : Fin d, (X (Fin.castAdd d i) - MvPolynomial.C (p₀ i)) * X (Fin.natAdd d i))
      (MvPolynomial.C 0) using 1
    ext z; simp
  exact h₁.inter h₂

/-- **Schapira Pointwise Radon–Euler Inversion Identity.** For every semialgebraic subset
`S ⊆ ℝ^d` and test point `p₀ ∈ ℝ^d`, the incidence set
`{(x, u) ∈ ℝ^(d + d) | x ∈ S ∧ ∑ i, (x i - p₀ i) * u i ≤ 0}` has semialgebraic Euler
characteristic `(-1)^d` if `p₀ ∈ S` and `0` if `p₀ ∉ S`. -/
theorem realSemialgebraicEulerChar_radonIncidence {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : IsSemialgebraic S) (p₀ : Fin d → ℝ) [Decidable (p₀ ∈ S)] :
    realSemialgebraicEulerChar
      {z : Fin (d + d) → ℝ |
        (fun i ↦ z (Fin.castAdd d i)) ∈ S ∧
          ∑ i : Fin d, (z (Fin.castAdd d i) - p₀ i) * z (Fin.natAdd d i) ≤ 0} =
      if p₀ ∈ S then (-1 : ℤ) ^ d else 0 := by
  let I : Set (Fin (d + d) → ℝ) :=
    {z | (fun i ↦ z (Fin.castAdd d i)) ∈ S ∧
      ∑ i : Fin d, (z (Fin.castAdd d i) - p₀ i) * z (Fin.natAdd d i) ≤ 0}
  let J : Set (Fin (d + d) → ℝ) :=
    {z | Fin.append (fun i ↦ z (Fin.natAdd d i)) (fun j ↦ z (Fin.castAdd d j)) ∈ I}
  have hJ_iff : ∀ u x : Fin d → ℝ,
      Fin.append u x ∈ J ↔ x ∈ S ∧ ∑ i : Fin d, (x i - p₀ i) * u i ≤ 0 := fun u x ↦ by
    simp only [J, I, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
  have hJ : IsSemialgebraic J := by
    have heq : J = ((fun z : Fin (d + d) → ℝ ↦ z ∘ Fin.natAdd d) ⁻¹' S) ∩
        {z : Fin (d + d) → ℝ |
          ∑ i : Fin d, (z (Fin.natAdd d i) - p₀ i) * z (Fin.castAdd d i) ≤ 0} := by
      ext z
      simp only [J, I, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Fin.append_left, Fin.append_right]
      rfl
    rw [heq]
    refine (hS.preimage_comp (Fin.natAdd d)).inter ?_
    convert isSemialgebraic_eval_le
      (∑ i : Fin d, (X (Fin.natAdd d i) - MvPolynomial.C (p₀ i)) * X (Fin.castAdd d i))
      (MvPolynomial.C 0) using 1
    ext z; simp
  let P : Set (Fin (d + d) → ℝ) := {z | (fun i ↦ z (Fin.natAdd d i)) = p₀}
  have hP : IsSemialgebraic P :=
    (isSemialgebraic_singleton p₀).preimage_comp (Fin.natAdd d)
  let J_eq : Set (Fin (d + d) → ℝ) := J ∩ P
  let J_ne : Set (Fin (d + d) → ℝ) := J ∩ Pᶜ
  have hJ_part : J = J_eq ∪ J_ne := by
    ext z; simp only [J_eq, J_ne, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hJ_disj : Disjoint J_eq J_ne :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hJne_zero : realSemialgebraicEulerChar J_ne = 0 := by
    refine realSemialgebraicEulerChar_eq_zero_of_fiber_eq_zero (hJ.inter hP.compl) fun x ↦ ?_
    by_cases hx : x ∈ S ∧ x ≠ p₀
    · have hsub_ne : x - p₀ ≠ 0 := sub_ne_zero.mpr hx.2
      have hfib : {u : Fin d → ℝ | Fin.append u x ∈ J_ne} =
          {u : Fin d → ℝ | ∑ i : Fin d, (x - p₀) i * u i ≤ 0} := by
        ext u
        simp only [J_ne, P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
          Fin.append_right, hJ_iff, hx.1, hx.2, not_false_eq_true, true_and, and_true,
          Pi.sub_apply]
      rw [hfib, realSemialgebraicEulerChar_halfspace_eq_zero hsub_ne 0]
    · have hemp : {u : Fin d → ℝ | Fin.append u x ∈ J_ne} = ∅ :=
        Set.eq_empty_of_forall_notMem fun u ⟨huJ, huP⟩ ↦ by
          simp only [P, Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.append_right] at huP
          exact hx ⟨((hJ_iff u x).mp huJ).1, huP⟩
      rw [hemp, realSemialgebraicEulerChar_empty]
  have hJeq_val : realSemialgebraicEulerChar J_eq = if p₀ ∈ S then (-1 : ℤ) ^ d else 0 := by
    split_ifs with hp₀
    · refine realSemialgebraicEulerChar_const_fiber (c := (-1 : ℤ) ^ d) (hJ.inter hP)
        (isSemialgebraic_singleton p₀) (fun z hz ↦ Set.mem_singleton_iff.mpr hz.2)
        (fun x hx ↦ ?_) |>.trans (by rw [realSemialgebraicEulerChar_singleton, mul_one])
      rw [Set.mem_singleton_iff.mp hx]
      have hfib : {u : Fin d → ℝ | Fin.append u p₀ ∈ J_eq} = Set.univ := by
        ext u
        simp only [J_eq, P, Set.mem_ofPred_eq, Set.mem_inter_iff, hJ_iff, Fin.append_right, hp₀,
          sub_self, zero_mul, Finset.sum_const_zero, le_rfl, and_self, Set.mem_univ]
      rw [hfib, realSemialgebraicEulerChar_univ]
    · have hemp : J_eq = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzJ, hzP⟩ ↦ by
        have hzI : Fin.append (fun i ↦ z (Fin.natAdd d i)) (fun j ↦ z (Fin.castAdd d j)) ∈ I := hzJ
        have hzS : (fun i ↦ z (Fin.natAdd d i)) ∈ S := by simpa only [Fin.append_left] using hzI.1
        exact hp₀ (hzP ▸ hzS)
      rw [hemp, realSemialgebraicEulerChar_empty]
  change realSemialgebraicEulerChar I = if p₀ ∈ S then (-1 : ℤ) ^ d else 0
  rw [← realSemialgebraicEulerChar_blockSwap I]
  change realSemialgebraicEulerChar J = if p₀ ∈ S then (-1 : ℤ) ^ d else 0
  rw [hJ_part, (hJ.inter hP).realSemialgebraicEulerChar_union_of_disjoint (hJ.inter hP.compl)
    hJ_disj, hJne_zero, add_zero, hJeq_val]

private lemma norm_euclidean_single_one {d : ℕ} (i₀ : Fin d) :
    ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ i₀))

/-- **Injectivity of the Euler Characteristic Transform on bounded semialgebraic sets.**
In positive ambient dimension `[NeZero d]`, if `M₁, M₂ ⊆ EuclideanSpace ℝ (Fin d)` are bounded
semialgebraic sets with `eulerCharTransform M₁ = eulerCharTransform M₂`, then `M₁ = M₂`. -/
theorem eulerCharTransform_injective_of_isBounded {d : ℕ} [NeZero d]
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hM₁ : IsEuclideanSemialgebraic M₁) (hM₂ : IsEuclideanSemialgebraic M₂)
    (hbdd₁ : Bornology.IsBounded M₁) (hbdd₂ : Bornology.IsBounded M₂)
    (hect : eulerCharTransform M₁ = eulerCharTransform M₂) :
    M₁ = M₂ := by
  classical
  obtain ⟨R, hR⟩ := (hbdd₁.union hbdd₂).subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hnorm₁ : ∀ x ∈ M₁, ‖x‖ ≤ R := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Or.inl hx)
  have hnorm₂ : ∀ x ∈ M₂, ‖x‖ ≤ R := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Or.inr hx)
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1,
      mem_sphere_zero_iff_norm.mpr (norm_euclidean_single_one _)⟩
  have hχ_eq : euclideanEulerChar M₁ = euclideanEulerChar M₂ := by
    have h₁ := eulerCharTransform_eq_euclideanEulerChar_of_forall_norm_le hnorm₁ le_rfl e₀
    have h₂ := eulerCharTransform_eq_euclideanEulerChar_of_forall_norm_le hnorm₂ le_rfl e₀
    exact h₁.symm.trans ((congr_fun (congr_fun hect e₀) R).trans h₂)
  have hsub_eq : ∀ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      euclideanEulerChar (heightSublevel M₁ u c) =
        euclideanEulerChar (heightSublevel M₂ u c) := fun u c ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · rcases le_or_gt 0 c with hc | hc
      · rw [heightSublevel_zero_of_nonneg M₁ hc, heightSublevel_zero_of_nonneg M₂ hc, hχ_eq]
      · rw [heightSublevel_zero_of_neg M₁ hc, heightSublevel_zero_of_neg M₂ hc]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
            inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • v.1 := by simp [v, smul_smul, mul_inv_cancel₀ hpos.ne']
      conv_lhs => rw [hu_eq, heightSublevel_smul_pos M₁ v.1 c hpos]
      conv_rhs => rw [hu_eq, heightSublevel_smul_pos M₂ v.1 c hpos]
      exact congr_fun (congr_fun hect v) (c / ‖u‖)
  ext x₀
  let S₁ : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' M₁
  let S₂ : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' M₂
  let p₀ : Fin d → ℝ := WithLp.ofLp x₀
  let I₁ : Set (Fin (d + d) → ℝ) :=
    {z | (fun i ↦ z (Fin.castAdd d i)) ∈ S₁ ∧
      ∑ i : Fin d, (z (Fin.castAdd d i) - p₀ i) * z (Fin.natAdd d i) ≤ 0}
  let I₂ : Set (Fin (d + d) → ℝ) :=
    {z | (fun i ↦ z (Fin.castAdd d i)) ∈ S₂ ∧
      ∑ i : Fin d, (z (Fin.castAdd d i) - p₀ i) * z (Fin.natAdd d i) ≤ 0}
  have hfib_eq : ∀ {M : Set (EuclideanSpace ℝ (Fin d))} (u : Fin d → ℝ),
      {x : Fin d → ℝ | Fin.append x u ∈
        {z : Fin (d + d) → ℝ | (fun i ↦ z (Fin.castAdd d i)) ∈ WithLp.toLp 2 ⁻¹' M ∧
          ∑ i : Fin d, (z (Fin.castAdd d i) - p₀ i) * z (Fin.natAdd d i) ≤ 0}} =
      WithLp.toLp 2 ⁻¹' heightSublevel M (WithLp.toLp 2 u) (inner ℝ x₀ (WithLp.toLp 2 u)) :=
    fun {M} u ↦ by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_heightSublevel_iff, Fin.append_left,
        Fin.append_right]
      refine and_congr_right fun _ ↦ ?_
      have hxu : inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 u) = ∑ i : Fin d, x i * u i := by
        rw [inner_toLp_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hp₀u : inner ℝ x₀ (WithLp.toLp 2 u) = ∑ i : Fin d, p₀ i * u i := by
        rw [inner_euclidean_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hxu, hp₀u]
      have hsub_sum : (∑ i : Fin d, (x i - p₀ i) * u i) =
          (∑ i : Fin d, x i * u i) - ∑ i : Fin d, p₀ i * u i := by
        simp [sub_mul, Finset.sum_sub_distrib]
      rw [hsub_sum, sub_nonpos]
  have hI_eq : realSemialgebraicEulerChar I₁ = realSemialgebraicEulerChar I₂ :=
    realSemialgebraicEulerChar_eq_of_fiber_eq
      (isSemialgebraic_radonIncidence hM₁ p₀) (isSemialgebraic_radonIncidence hM₂ p₀) fun u ↦ by
        rw [hfib_eq u, hfib_eq u]
        exact hsub_eq (WithLp.toLp 2 u) (inner ℝ x₀ (WithLp.toLp 2 u))
  rw [realSemialgebraicEulerChar_radonIncidence hM₁ p₀,
    realSemialgebraicEulerChar_radonIncidence hM₂ p₀] at hI_eq
  have hmem₁ : (p₀ ∈ WithLp.toLp 2 ⁻¹' M₁) ↔ x₀ ∈ M₁ := Iff.rfl
  have hmem₂ : (p₀ ∈ WithLp.toLp 2 ⁻¹' M₂) ↔ x₀ ∈ M₂ := Iff.rfl
  rw [if_congr hmem₁ rfl rfl, if_congr hmem₂ rfl rfl] at hI_eq
  have hpow_ne : (-1 : ℤ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  by_cases hx₁ : x₀ ∈ M₁ <;> by_cases hx₂ : x₀ ∈ M₂
  · simp [hx₁, hx₂]
  · simp only [hx₁, hx₂, ↓reduceIte] at hI_eq
    exact False.elim (hpow_ne hI_eq)
  · simp only [hx₁, hx₂, ↓reduceIte] at hI_eq
    exact False.elim (hpow_ne hI_eq.symm)
  · simp [hx₁, hx₂]

/-- Equivalence characterization `eulerCharTransform M₁ = eulerCharTransform M₂ ↔ M₁ = M₂` for
bounded semialgebraic subsets of `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`). -/
theorem eulerCharTransform_eq_iff_of_isBounded {d : ℕ} [NeZero d]
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hM₁ : IsEuclideanSemialgebraic M₁) (hM₂ : IsEuclideanSemialgebraic M₂)
    (hbdd₁ : Bornology.IsBounded M₁) (hbdd₂ : Bornology.IsBounded M₂) :
    eulerCharTransform M₁ = eulerCharTransform M₂ ↔ M₁ = M₂ :=
  ⟨eulerCharTransform_injective_of_isBounded hM₁ hM₂ hbdd₁ hbdd₂, fun h ↦ h ▸ rfl⟩

/-- **Injectivity of the Euler Characteristic Transform on compact semialgebraic sets.**
In positive ambient dimension `[NeZero d]`, if `M₁, M₂ ⊆ EuclideanSpace ℝ (Fin d)` are compact
semialgebraic sets with `eulerCharTransform M₁ = eulerCharTransform M₂`, then `M₁ = M₂`. -/
theorem eulerCharTransform_injective_of_isCompact {d : ℕ} [NeZero d]
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hM₁ : IsEuclideanSemialgebraic M₁) (hM₂ : IsEuclideanSemialgebraic M₂)
    (hcomp₁ : IsCompact M₁) (hcomp₂ : IsCompact M₂)
    (hect : eulerCharTransform M₁ = eulerCharTransform M₂) :
    M₁ = M₂ :=
  eulerCharTransform_injective_of_isBounded hM₁ hM₂ hcomp₁.isBounded hcomp₂.isBounded hect

/-- Equivalence characterization `eulerCharTransform M₁ = eulerCharTransform M₂ ↔ M₁ = M₂` for
compact semialgebraic subsets of `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`). -/
theorem eulerCharTransform_eq_iff_of_isCompact {d : ℕ} [NeZero d]
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hM₁ : IsEuclideanSemialgebraic M₁) (hM₂ : IsEuclideanSemialgebraic M₂)
    (hcomp₁ : IsCompact M₁) (hcomp₂ : IsCompact M₂) :
    eulerCharTransform M₁ = eulerCharTransform M₂ ↔ M₁ = M₂ :=
  ⟨eulerCharTransform_injective_of_isCompact hM₁ hM₂ hcomp₁ hcomp₂, fun h ↦ h ▸ rfl⟩

end RadonFubiniInjectivity

section SharpnessCounterexamples

/-- In every dimension `d : ℕ`, the Euler characteristic transform of the ambient space
`Set.univ ⊆ EuclideanSpace ℝ (Fin d)` vanishes identically. -/
@[simp, grind =]
theorem eulerCharTransform_univ {d : ℕ} :
    eulerCharTransform (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  ext v t
  have hv_ne : v.1 ≠ 0 := by
    intro h0
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [h0, norm_zero] at hv1
    norm_num at hv1
  have hsub : heightSublevel Set.univ v.1 t = {x : EuclideanSpace ℝ (Fin d) | inner ℝ x v.1 ≤ t} :=
    by ext x; simp
  rw [eulerCharTransform_def, hsub, euclideanEulerChar_halfspace_eq_zero hv_ne t]; rfl

/-- **Sharpness of `[NeZero d]`.** In dimension `d = 0`, `∅` and `Set.univ` are distinct compact
semialgebraic subsets of `EuclideanSpace ℝ (Fin 0)` with identical Euler characteristic transforms
(since the unit sphere `S^(-1)` is empty). -/
theorem exists_eulerCharTransform_noninjective_dim_zero :
    ∃ M₁ M₂ : Set (EuclideanSpace ℝ (Fin 0)),
      IsEuclideanSemialgebraic M₁ ∧ IsEuclideanSemialgebraic M₂ ∧
        IsCompact M₁ ∧ IsCompact M₂ ∧ M₁ ≠ M₂ ∧
        eulerCharTransform M₁ = eulerCharTransform M₂ :=
  ⟨∅, Set.univ, isEuclideanSemialgebraic_empty, isEuclideanSemialgebraic_univ,
    isCompact_empty, isCompact_univ, Set.empty_ne_univ,
    by rw [eulerCharTransform_empty, eulerCharTransform_univ]⟩

/-- **Sharpness of `Bornology.IsBounded`.** In every positive dimension `[NeZero d]`, `∅` (bounded)
and `Set.univ` (unbounded) are distinct semialgebraic subsets of `EuclideanSpace ℝ (Fin d)` with
identical Euler characteristic transforms (`0`). -/
theorem exists_eulerCharTransform_noninjective_unbounded {d : ℕ} [NeZero d] :
    ∃ M₁ M₂ : Set (EuclideanSpace ℝ (Fin d)),
      IsEuclideanSemialgebraic M₁ ∧ IsEuclideanSemialgebraic M₂ ∧
        Bornology.IsBounded M₁ ∧ ¬ Bornology.IsBounded M₂ ∧ M₁ ≠ M₂ ∧
        eulerCharTransform M₁ = eulerCharTransform M₂ := by
  refine ⟨∅, Set.univ, isEuclideanSemialgebraic_empty, isEuclideanSemialgebraic_univ,
    Bornology.isBounded_empty, fun hbdd ↦ ?_, Set.empty_ne_univ,
    by rw [eulerCharTransform_empty, eulerCharTransform_univ]⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hle : ‖(max R 0 + 1) • e₀‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_univ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_euclidean_single_one, mul_one] at hle
  linarith [le_max_left R 0]

private lemma infinite_rat_in_Ioo {a b : ℝ} (hab : a < b) :
    {x : ℝ | x ∈ Set.Ioo a b ∧ ∃ q : ℚ, x = q}.Infinite := by
  intro hfin
  by_cases hne : {x : ℝ | x ∈ Set.Ioo a b ∧ ∃ q : ℚ, x = q}.Nonempty
  · let F := hfin.toFinset
    have hFne : F.Nonempty := hfin.toFinset_nonempty.mpr hne
    let m := F.min' hFne
    have hm_mem : m ∈ {x : ℝ | x ∈ Set.Ioo a b ∧ ∃ q : ℚ, x = q} :=
      hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hm_mem.1.1
    have hq_in : (q : ℝ) ∈ F :=
      hfin.mem_toFinset.mpr ⟨⟨hq₁, hq₂.trans hm_mem.1.2⟩, q, rfl⟩
    exact not_lt_of_ge (Finset.min'_le F (q : ℝ) hq_in) hq₂
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hab
    exact hne ⟨q, ⟨hq₁, hq₂⟩, q, rfl⟩

/-- **Sharpness of `IsEuclideanSemialgebraic`.** In dimension `d = 1`, the bounded rational subset
`M = {x | 0 < x 0 < 1 ∧ ∃ q : ℚ, x 0 = q}` and `∅` are distinct bounded subsets whose Euler
characteristic transforms both vanish identically (`0`). -/
theorem exists_eulerCharTransform_noninjective_not_semialgebraic :
    ∃ M₁ M₂ : Set (EuclideanSpace ℝ (Fin 1)),
      Bornology.IsBounded M₁ ∧ Bornology.IsBounded M₂ ∧
        ¬ IsEuclideanSemialgebraic M₁ ∧ IsEuclideanSemialgebraic M₂ ∧
        M₁ ≠ M₂ ∧ eulerCharTransform M₁ = eulerCharTransform M₂ := by
  let M₁ : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ q : ℚ, x 0 = q}
  have hnot_semi_of_Ioo : ∀ {S : Set (Fin 1 → ℝ)} {a b : ℝ}, a < b →
      (∀ t ∈ Set.Ioo a b, (∃ q : ℚ, t = q) → ![t] ∈ S) →
      (∀ y ∈ S, ∃ q : ℚ, y 0 = q) → ¬ IsSemialgebraic S := fun {S a b} hab hcontains hrat hsemi ↦ by
    have hfinU := hsemi.isFiniteUnionOfPointsAndIntervals_fin_one
    have hsub_rat : {x : ℝ | x ∈ Set.Ioo a b ∧ ∃ q : ℚ, x = q} ⊆ {t : ℝ | ![t] ∈ S} :=
      fun t ⟨ht, hq⟩ ↦ hcontains t ht hq
    have hinf : {t : ℝ | ![t] ∈ S}.Infinite := (infinite_rat_in_Ioo hab).mono hsub_rat
    obtain ⟨u, v, huv, hsub⟩ := hfinU.infinite_iff_exists_Ioo_subset.mp hinf
    obtain ⟨r, hirr, hur, hrv⟩ := exists_irrational_btwn huv
    obtain ⟨q, hq⟩ := hrat ![r] (hsub ⟨hur, hrv⟩)
    exact hirr ⟨q, hq.symm⟩
  have hM₁_not_semi : ¬ IsEuclideanSemialgebraic M₁ :=
    hnot_semi_of_Ioo zero_lt_one (fun t ht hq ↦ ⟨ht, hq⟩) fun y hy ↦ hy.2
  have hM₁_bdd : Bornology.IsBounded M₁ := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, abs_of_pos hx.1.1]
    exact hx.1.2.le
  have hM₁_ne : M₁ ≠ ∅ := by
    intro hemp
    have hmem : WithLp.toLp 2 ![(1 / 2 : ℝ)] ∈ M₁ :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num⟩⟩
    rw [hemp] at hmem
    exact hmem
  refine ⟨M₁, ∅, hM₁_bdd, Bornology.isBounded_empty, hM₁_not_semi,
    isEuclideanSemialgebraic_empty, hM₁_ne, ?_⟩
  rw [eulerCharTransform_empty]
  ext v t
  change euclideanEulerChar (heightSublevel M₁ v.1 t) = 0
  have hv_abs : |v.1 0| = 1 := by
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs] at hv
  have hinner_one : ∀ x : EuclideanSpace ℝ (Fin 1), inner ℝ x v.1 = v.1 0 * x 0 := fun x ↦ by
    rw [inner_euclidean_eq_sum, Fin.sum_univ_one]
  rcases eq_or_eq_neg_of_abs_eq hv_abs with hv1 | hv1
  · rcases le_or_gt t 0 with ht | ht
    · have hemp : heightSublevel M₁ v.1 t = ∅ :=
        Set.eq_empty_of_forall_notMem fun x ⟨hxM, hxt⟩ ↦ by
          rw [hinner_one, hv1, one_mul] at hxt
          linarith [hxM.1.1]
      rw [hemp, euclideanEulerChar_empty]
    · refine euclideanEulerChar_of_not_isEuclideanSemialgebraic
        (hnot_semi_of_Ioo (lt_min zero_lt_one ht) ?_ fun y hy ↦ hy.1.2)
      intro s hs hq
      refine ⟨⟨⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩, hq⟩, ?_⟩
      rw [hinner_one, hv1, one_mul]
      exact (hs.2.trans_le (min_le_right _ _)).le
  · rcases le_or_gt t (-1) with ht | ht
    · have hemp : heightSublevel M₁ v.1 t = ∅ :=
        Set.eq_empty_of_forall_notMem fun x ⟨hxM, hxt⟩ ↦ by
          rw [hinner_one, hv1, neg_one_mul] at hxt
          linarith [hxM.1.2]
      rw [hemp, euclideanEulerChar_empty]
    · refine euclideanEulerChar_of_not_isEuclideanSemialgebraic
        (hnot_semi_of_Ioo (max_lt zero_lt_one (neg_lt.mpr ht) : max 0 (-t) < 1) ?_
          fun y hy ↦ hy.1.2)
      intro s hs hq
      refine ⟨⟨⟨(le_max_left 0 (-t)).trans_lt hs.1, hs.2⟩, hq⟩, ?_⟩
      rw [hinner_one, hv1, neg_one_mul]
      change -s ≤ t
      have hns : -t < s := (le_max_right 0 (-t)).trans_lt hs.1
      linarith

end SharpnessCounterexamples

end AlgebraicTopology
