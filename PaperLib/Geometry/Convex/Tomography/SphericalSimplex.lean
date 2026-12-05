module

public import PaperLib.Geometry.Convex.Tomography.Basic
public import PaperLib.Geometry.Convex.Tomography.RadialBump

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regular Spherical Simplices, Cap Disjointness, Plane Rotations, and Spherical Lunes

Reusable Layer 3 spherical-tomography geometry on `EuclideanSpace ℝ (Fin n)`, extending
`PaperLib.Geometry.Convex.Tomography.Basic` and
`PaperLib.Geometry.Convex.Tomography.RadialBump`:
- **Elementary trigonometric and binary-sum bounds**: `Convex.sq_div_three_le_one_sub_cos`,
  `Convex.one_sub_cos_le_sq_div_two`, `Convex.five_div_six_mul_le_sin`,
  `Convex.sum_two_pow_lt`, and unconditional binary uniqueness `Convex.eq_of_sum_two_pow_eq`.
- **Regular spherical simplices**: `Convex.IsRegularSphericalSimplex` (unit vectors in
  `EuclideanSpace ℝ (Fin n)` anchored at $e_0$ when $n > 0$ with pairwise inner product $\cos v$),
  explicit closed-form construction via `Convex.simplexOnesVec`, `Convex.simplexSymmetricVec`,
  Householder alignment `Convex.simplexAlignEquiv`, and `Convex.regularSphericalSimplex`, together
  with positive and negative sharpness witnesses (`Convex.exists_isRegularSphericalSimplex`,
  `Convex.not_isRegularSphericalSimplex_const`, `Convex.exists_not_isRegularSphericalSimplex`).
- **Gram-sum bounds, cap disjointness, and hyperplane avoidance**:
  `Convex.sum_inner_simplexSymmetricVec_sq`, `Convex.le_sum_inner_regularSphericalSimplex_sq`,
  `Convex.not_mem_sphericalCapDisk_both_of_inner_eq_cos`,
  `Convex.disjoint_sphericalCapDisk_of_isRegularSphericalSimplex`,
  `Convex.card_le_of_forall_exists_mem_sphericalCapDisk`,
  `Convex.inner_sq_le_two_mul_one_sub_cos_of_nonempty_inter_greatSubsphere`, and
  `Convex.not_forall_nonempty_sphericalCapDisk_inter_greatSubsphere`.
- **2-plane rotations, spherical lunes, and Gram–Schmidt stability**:
  `Convex.planeRotation` (composition of two Householder reflections in $O(n)$ with $\det = 1$),
  `Convex.isRotation_planeRotation`, `Convex.isSubspaceRotation_planeRotation`,
  `Convex.planeRotation_apply`, `Convex.planeRotation_self_left`, `Convex.planeRotation_self_right`,
  `Convex.planeRotation_symm`, `Convex.norm_planeRotation_sub_planeRotation_le`,
  `Convex.sphericalLune`, `Convex.greatSubsphere_subset_sphericalLune`,
  `Convex.image_sphericalLune_linearIsometryEquiv`, `Convex.unitOrthogonalInSpan`,
  `Convex.norm_sub_inner_smul_of_inner_eq_cos`, `Convex.sub_inner_smul_ne_zero_of_norm_sub_le`,
  `Convex.norm_unitOrthogonalInSpan_sub_le`, and `Convex.exists_unit_orthogonal_of_three_le`.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace Convex

/-! ### Elementary trigonometric and binary-sum bounds -/

section ElemBounds
/-- Upper quadratic bound $1 - \cos x \le x^2 / 2$ for all $x \in \mathbb{R}$. -/
theorem one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- Linear lower bound $\frac{5}{6} x \le \sin x$ on $[0, 1]$. -/
theorem five_div_six_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (5 / 6 : ℝ) * x ≤ Real.sin x := by
  have hcube : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
  linarith [Real.sin_ge_sub_cube hx0]

/-- Lower quadratic bound $x^2 / 3 \le 1 - \cos x$ on $[0, 1]$. -/
theorem sq_div_three_le_one_sub_cos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 3 ≤ 1 - Real.cos x := by
  have hsin := five_div_six_mul_le_sin (x := x / 2) (by linarith) (by linarith)
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq := pow_le_pow_left₀ (by linarith) hsin 2
  rw [hcos]; nlinarith [sq_nonneg x]

private lemma sum_two_pow_range (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Every subset $S \subseteq \{0, \dots, m - 1\}$ satisfies $\sum_{k \in S} 2^k < 2^m$. -/
theorem sum_two_pow_lt {S : Finset ℕ} {m : ℕ} (hS : S ⊆ Finset.range m) :
    ∑ k ∈ S, 2 ^ k < 2 ^ m := by
  have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ 2 ^ k) hS
  have hgeo := sum_two_pow_range m; omega

private lemma eq_of_sum_two_pow_eq_aux :
    ∀ m : ℕ, ∀ {S T : Finset ℕ}, S ⊆ Finset.range m → T ⊆ Finset.range m →
      ∑ k ∈ S, 2 ^ k = ∑ k ∈ T, 2 ^ k → S = T
  | 0, S, T, hS, hT, _ => by
    rw [Finset.range_zero, Finset.subset_empty] at hS hT; rw [hS, hT]
  | m + 1, S, T, hS, hT, heq => by
    have hsub : ∀ {A : Finset ℕ}, A ⊆ Finset.range (m + 1) → A.erase m ⊆ Finset.range m :=
      fun hA k hk ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_erase.mp hk).1
        have := Finset.mem_range.mp (hA (Finset.mem_of_mem_erase hk)); omega)
    have hSsub := hsub hS; have hTsub := hsub hT
    have hSlt := sum_two_pow_lt hSsub; have hTlt := sum_two_pow_lt hTsub
    have hmem_of : ∀ {A B : Finset ℕ}, ∑ k ∈ A, 2 ^ k = ∑ k ∈ B, 2 ^ k →
        ∑ k ∈ B.erase m, 2 ^ k < 2 ^ m → m ∈ A → m ∈ B := fun hab hblt hm ↦ by
      by_contra hnot; rw [Finset.erase_eq_of_notMem hnot] at hblt
      have hge := Finset.single_le_sum (f := fun k ↦ 2 ^ k) (fun _ _ ↦ Nat.zero_le _) hm; omega
    by_cases hm : m ∈ S
    · have hmT := hmem_of heq hTlt hm
      have hSe := Finset.add_sum_erase _ (fun k ↦ 2 ^ k) hm
      have hTe := Finset.add_sum_erase _ (fun k ↦ 2 ^ k) hmT
      rw [← Finset.insert_erase hm, ← Finset.insert_erase hmT,
        eq_of_sum_two_pow_eq_aux m hSsub hTsub (by omega)]
    · have hmT : m ∉ T := fun h ↦ hm (hmem_of heq.symm hSlt h)
      rw [Finset.erase_eq_of_notMem hm] at hSsub; rw [Finset.erase_eq_of_notMem hmT] at hTsub
      exact eq_of_sum_two_pow_eq_aux m hSsub hTsub heq

/-- Unconditional uniqueness of binary representations of natural numbers as sums of distinct
powers of two: if $\sum_{k \in S} 2^k = \sum_{k \in T} 2^k$, then $S = T$. -/
theorem eq_of_sum_two_pow_eq {S T : Finset ℕ} (h : ∑ k ∈ S, 2 ^ k = ∑ k ∈ T, 2 ^ k) : S = T :=
  eq_of_sum_two_pow_eq_aux ((S ∪ T).sup id + 1)
    (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_union_left T hk))))
    (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_union_right S hk)))) h
end ElemBounds

/-! ### Private inner-product reflection helpers -/

section ReflectionHelpers

private lemma reflection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (h : U = V) (x : E) : U.reflection x = V.reflection x := by subst h; rfl

private lemma reflection_ortho_singleton_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) (x : E) :
    Submodule.reflection (ℝ ∙ v)ᗮ x = x - (2 * ⟪x, v⟫) • v := by
  have hproj : (ℝ ∙ v)ᗮ.starProjection x = x - ⟪v, x⟫ • v := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ v) x
    rw [show (ℝ ∙ v).starProjection x = ⟪v, x⟫ • v by
      rw [Submodule.starProjection_singleton]; simp [hv]] at hsum
    exact eq_sub_of_add_eq' hsum
  rw [Submodule.reflection_apply, hproj, real_inner_comm x v]; module

private lemma reflection_ortho_singleton_apply_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    Submodule.reflection (ℝ ∙ (u - w))ᗮ u = w := by
  by_cases h : u = w
  · subst h; rw [reflection_congr (by simp : (ℝ ∙ (u - u))ᗮ = ⊤) u, Submodule.reflection_apply,
      Submodule.starProjection_eq_self_iff.mpr trivial]; module
  · have hd_pos : 0 < ‖u - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    have hinner : 2 * ⟪u - w, u⟫ = ‖u - w‖ ^ 2 := by
      rw [norm_sub_sq_real, hu, hw, inner_sub_left, real_inner_self_eq_norm_sq, hu,
        real_inner_comm w u]; ring
    have hs : (ℝ ∙ (u - w)).starProjection u = (1 / 2 : ℝ) • (u - w) := by
      rw [Submodule.starProjection_singleton]; simp only [RCLike.ofReal_real_eq_id, id_eq]
      congr 1; rw [div_eq_iff hd_pos.ne']; linarith
    have hproj : (ℝ ∙ (u - w))ᗮ.starProjection u = u - (1 / 2 : ℝ) • (u - w) := by
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ (u - w)) u
      rw [hs] at hsum; exact eq_sub_of_add_eq' hsum
    rw [Submodule.reflection_apply, hproj]; module

private lemma det_reflection_ortho_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) :
    LinearMap.det (Submodule.reflection (ℝ ∙ v)ᗮ).toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]

end ReflectionHelpers

/-! ### Regular spherical simplices -/

section RegularSphericalSimplex
variable {n : ℕ}

/-- A tuple $\xi : \mathrm{Fin}\,n \to \mathbb{R}^n$ is a *regular spherical simplex* of angular
edge length $v$ if every $\xi_i$ lies on the unit sphere $S^{n-1}$, $\xi_0 = e_0$ whenever
$n > 0$, and $\langle \xi_i, \xi_j \rangle = \cos v$ for all $i \neq j$. -/
def IsRegularSphericalSimplex (v : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin n, ξ i ∈ sphere 0 1) ∧
  (∀ h : 0 < n, ξ ⟨0, h⟩ = EuclideanSpace.single ⟨0, h⟩ 1) ∧
  (∀ i j : Fin n, i ≠ j → ⟪ξ i, ξ j⟫ = Real.cos v)

theorem isRegularSphericalSimplex_def (v : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin n)) :
    IsRegularSphericalSimplex v ξ ↔
      (∀ i : Fin n, ξ i ∈ sphere 0 1) ∧
      (∀ h : 0 < n, ξ ⟨0, h⟩ = EuclideanSpace.single ⟨0, h⟩ 1) ∧
      (∀ i j : Fin n, i ≠ j → ⟪ξ i, ξ j⟫ = Real.cos v) := Iff.rfl

@[simp, grind =] theorem isRegularSphericalSimplex_iff {v : ℝ}
    {ξ : Fin n → EuclideanSpace ℝ (Fin n)} :
    IsRegularSphericalSimplex v ξ ↔
      (∀ i : Fin n, ξ i ∈ sphere 0 1) ∧
      (∀ h : 0 < n, ξ ⟨0, h⟩ = EuclideanSpace.single ⟨0, h⟩ 1) ∧
      (∀ i j : Fin n, i ≠ j → ⟪ξ i, ξ j⟫ = Real.cos v) := Iff.rfl

theorem IsRegularSphericalSimplex.mem_sphere {v : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin n)}
    (h : IsRegularSphericalSimplex v ξ) (i : Fin n) : ξ i ∈ sphere 0 1 := h.1 i

theorem IsRegularSphericalSimplex.norm_eq {v : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin n)}
    (h : IsRegularSphericalSimplex v ξ) (i : Fin n) : ‖ξ i‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (h.1 i)

theorem IsRegularSphericalSimplex.zero_eq [NeZero n] {v : ℝ}
    {ξ : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsRegularSphericalSimplex v ξ) :
    ξ 0 = EuclideanSpace.single 0 1 := h.2.1 (NeZero.pos n)

theorem IsRegularSphericalSimplex.inner_eq_cos {v : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin n)}
    (h : IsRegularSphericalSimplex v ξ) {i j : Fin n} (hij : i ≠ j) :
    ⟪ξ i, ξ j⟫ = Real.cos v := h.2.2 i j hij

/-- Distinct vertices of a regular spherical simplex with $v \in [0, \pi]$ have geodesic distance
exactly $v$. -/
theorem IsRegularSphericalSimplex.sphericalDist_eq {v : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin n)}
    (h : IsRegularSphericalSimplex v ξ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi)
    {i j : Fin n} (hij : i ≠ j) : sphericalDist (ξ i) (ξ j) = v := by
  rw [sphericalDist_def, h.inner_eq_cos hij, Real.arccos_cos hv0 hvpi]

/-- The all-ones vector $\mathbf{1} = (1, \dots, 1) \in \mathbb{R}^n$. -/
noncomputable def simplexOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

theorem simplexOnesVec_def (n : ℕ) :
    simplexOnesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := (rfl)

@[simp, grind =] theorem simplexOnesVec_apply (n : ℕ) (i : Fin n) :
    simplexOnesVec n i = 1 := (rfl)

@[simp, grind =] theorem inner_simplexOnesVec_left (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪simplexOnesVec n, w⟫ = ∑ i : Fin n, w i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, simplexOnesVec_def]

@[simp, grind =] theorem inner_simplexOnesVec_right (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, simplexOnesVec n⟫ = ∑ i : Fin n, w i := by
  rw [real_inner_comm, inner_simplexOnesVec_left]

/-- Symmetric unaligned regular spherical simplex vertex
$s_i = a e_i + b \mathbf{1} \in \mathbb{R}^n$, where $a = \sqrt{1 - \cos v}$ and
$b = (\sqrt{1 - \cos v + n \cos v} - a) / n$. -/
noncomputable def simplexSymmetricVec (n : ℕ) (v : ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  Real.sqrt (1 - Real.cos v) • EuclideanSpace.single i (1 : ℝ) +
    ((Real.sqrt (1 - Real.cos v + (n : ℝ) * Real.cos v) - Real.sqrt (1 - Real.cos v)) /
      (n : ℝ)) • simplexOnesVec n

theorem simplexSymmetricVec_def (n : ℕ) (v : ℝ) (i : Fin n) :
    simplexSymmetricVec n v i =
      Real.sqrt (1 - Real.cos v) • EuclideanSpace.single i (1 : ℝ) +
        ((Real.sqrt (1 - Real.cos v + (n : ℝ) * Real.cos v) - Real.sqrt (1 - Real.cos v)) /
          (n : ℝ)) • simplexOnesVec n := (rfl)

private lemma simplex_ab_ident (hn : n ≠ 0) {v : ℝ} (hcos : 0 ≤ Real.cos v) :
    let a := Real.sqrt (1 - Real.cos v)
    let b := (Real.sqrt (1 - Real.cos v + (n : ℝ) * Real.cos v) - a) / (n : ℝ)
    2 * a * b + (n : ℝ) * b ^ 2 = Real.cos v := by
  intro a b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ha2 : a ^ 2 = 1 - Real.cos v := Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one v))
  set r : ℝ := Real.sqrt (1 - Real.cos v + (n : ℝ) * Real.cos v)
  have hr2 : r ^ 2 = 1 - Real.cos v + (n : ℝ) * Real.cos v :=
    Real.sq_sqrt (by have := Real.cos_le_one v; positivity)
  have hb : b = (r - a) / (n : ℝ) := rfl
  rw [hb]; field_simp [hn_pos.ne']; linear_combination hr2 - ha2

private lemma inner_simplexSymmetricVec_left_apply (n : ℕ) (v : ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪simplexSymmetricVec n v i, w⟫ =
      Real.sqrt (1 - Real.cos v) * w i +
        ((Real.sqrt (1 - Real.cos v + (n : ℝ) * Real.cos v) - Real.sqrt (1 - Real.cos v)) /
          (n : ℝ)) * ⟪simplexOnesVec n, w⟫ := by
  rw [simplexSymmetricVec_def, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp [EuclideanSpace.inner_single_left]

/-- Pairwise inner products of `simplexSymmetricVec n v` equal `1` on the diagonal and `cos v`
off the diagonal whenever `0 ≤ Real.cos v`. -/
theorem inner_simplexSymmetricVec {v : ℝ} (hcos : 0 ≤ Real.cos v) (i j : Fin n) :
    ⟪simplexSymmetricVec n v i, simplexSymmetricVec n v j⟫ =
      if i = j then 1 else Real.cos v := by
  have hn : n ≠ 0 := fun h0 ↦ Fin.elim0 (h0 ▸ i)
  have hab := simplex_ab_ident hn hcos
  set a : ℝ := Real.sqrt (1 - Real.cos v)
  set b : ℝ := (Real.sqrt (1 - Real.cos v + (n : ℝ) * Real.cos v) - a) / (n : ℝ)
  have ha2 : a ^ 2 = 1 - Real.cos v := Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one v))
  have hones_sq : ⟪simplexOnesVec n, simplexOnesVec n⟫ = (n : ℝ) := by
    rw [inner_simplexOnesVec_left]; simp
  have hei_ones : ∀ k : Fin n, ⟪EuclideanSpace.single k (1 : ℝ), simplexOnesVec n⟫ = 1 :=
    fun k ↦ by simp [EuclideanSpace.inner_single_left]
  have hones_ej : ∀ k : Fin n, ⟪simplexOnesVec n, EuclideanSpace.single k (1 : ℝ)⟫ = 1 :=
    fun k ↦ by rw [real_inner_comm, hei_ones]
  have heij : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
      if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  rw [simplexSymmetricVec_def, simplexSymmetricVec_def]
  change ⟪a • EuclideanSpace.single i (1 : ℝ) + b • simplexOnesVec n,
    a • EuclideanSpace.single j (1 : ℝ) + b • simplexOnesVec n⟫ = _
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    heij, hei_ones, hones_ej, hones_sq]
  split_ifs <;> linarith

/-- Every symmetric simplex vertex `simplexSymmetricVec n v i` has norm `1` when
`0 ≤ Real.cos v`. -/
theorem norm_simplexSymmetricVec {v : ℝ} (hcos : 0 ≤ Real.cos v) (i : Fin n) :
    ‖simplexSymmetricVec n v i‖ = 1 := by
  have hsq : ‖simplexSymmetricVec n v i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_simplexSymmetricVec hcos i i, ite_eq_left rfl]
  exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦
    by linarith [norm_nonneg (simplexSymmetricVec n v i)]

/-- Exact Gram-sum identity for `simplexSymmetricVec`: for any $w \in \mathbb{R}^n$ and
$\cos v \ge 0$, $\sum_i \langle s_i, w \rangle^2 = (1 - \cos v) \|w\|^2 +
\cos v \langle \mathbf{1}, w \rangle^2$. -/
theorem sum_inner_simplexSymmetricVec_sq {v : ℝ} (hcos : 0 ≤ Real.cos v)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ⟪simplexSymmetricVec n v i, w⟫ ^ 2 =
      (1 - Real.cos v) * ‖w‖ ^ 2 + Real.cos v * ⟪simplexOnesVec n, w⟫ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; have hw : w = 0 := Subsingleton.elim w 0; simp [hw]
  · have hab := simplex_ab_ident hn hcos
    set a : ℝ := Real.sqrt (1 - Real.cos v)
    set b : ℝ := (Real.sqrt (1 - Real.cos v + (n : ℝ) * Real.cos v) - a) / (n : ℝ)
    set S : ℝ := ⟪simplexOnesVec n, w⟫
    have ha2 : a ^ 2 = 1 - Real.cos v := Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one v))
    have hnorm_sq : ∑ i : Fin n, w i ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    calc ∑ i : Fin n, ⟪simplexSymmetricVec n v i, w⟫ ^ 2
        = ∑ i : Fin n, (a ^ 2 * w i ^ 2 + (2 * a * b * S) * w i + b ^ 2 * S ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inner_simplexSymmetricVec_left_apply]; ring
      _ = a ^ 2 * (∑ i : Fin n, w i ^ 2) + (2 * a * b * S) * (∑ i : Fin n, w i) +
            (n : ℝ) * (b ^ 2 * S ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = a ^ 2 * ‖w‖ ^ 2 + (2 * a * b + (n : ℝ) * b ^ 2) * S ^ 2 := by
          rw [hnorm_sq, ← inner_simplexOnesVec_left n w]; ring
      _ = (1 - Real.cos v) * ‖w‖ ^ 2 + Real.cos v * S ^ 2 := by rw [ha2, hab]

/-- Householder linear isometry sending `simplexSymmetricVec n v ⟨0, h⟩` to `e₀` when `0 < n`,
and the identity map when `n = 0`. -/
noncomputable def simplexAlignEquiv (n : ℕ) (v : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  if h : 0 < n then
    Submodule.reflection
      (ℝ ∙ (simplexSymmetricVec n v ⟨0, h⟩ - EuclideanSpace.single ⟨0, h⟩ (1 : ℝ)))ᗮ
  else LinearIsometryEquiv.refl ℝ _

/-- Evaluation of `simplexAlignEquiv` when `0 < n`. -/
theorem simplexAlignEquiv_eq_reflection (v : ℝ) (h : 0 < n) :
    simplexAlignEquiv n v =
      Submodule.reflection
        (ℝ ∙ (simplexSymmetricVec n v ⟨0, h⟩ - EuclideanSpace.single ⟨0, h⟩ (1 : ℝ)))ᗮ := by
  dsimp only [simplexAlignEquiv]; rw [dite_eq_left h]

@[simp, grind =] theorem simplexAlignEquiv_zero (v : ℝ) :
    simplexAlignEquiv 0 v = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)) := by
  dsimp only [simplexAlignEquiv]; rw [dite_eq_right (Nat.not_lt_zero 0)]

/-- Explicit canonical regular spherical simplex in `EuclideanSpace ℝ (Fin n)` with edge angle $v$,
aligned via a Householder reflection so that vertex $0$ is the north pole $e_0$ whenever $n > 0$. -/
noncomputable def regularSphericalSimplex (n : ℕ) (v : ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  simplexAlignEquiv n v (simplexSymmetricVec n v i)

theorem regularSphericalSimplex_def (n : ℕ) (v : ℝ) (i : Fin n) :
    regularSphericalSimplex n v i = simplexAlignEquiv n v (simplexSymmetricVec n v i) := (rfl)

/-- Whenever $\cos v \ge 0$, `regularSphericalSimplex n v` is a regular spherical simplex of angle
$v$. -/
theorem isRegularSphericalSimplex_regularSphericalSimplex_of_cos_nonneg {v : ℝ}
    (hcos : 0 ≤ Real.cos v) : IsRegularSphericalSimplex v (regularSphericalSimplex n v) := by
  refine ⟨fun i ↦ ?_, fun h ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, regularSphericalSimplex_def, LinearIsometryEquiv.norm_map]
    exact norm_simplexSymmetricVec hcos i
  · rw [regularSphericalSimplex_def, simplexAlignEquiv_eq_reflection v h]
    exact reflection_ortho_singleton_apply_eq_of_norm_eq
      (norm_simplexSymmetricVec hcos ⟨0, h⟩) (by simp)
  · rw [regularSphericalSimplex_def, regularSphericalSimplex_def,
      LinearIsometryEquiv.inner_map_map, inner_simplexSymmetricVec hcos i j, ite_eq_right hij]

/-- For $v \in [0, \pi / 2]$, `regularSphericalSimplex n v` is a regular spherical simplex of
geodesic edge length $v$. -/
theorem isRegularSphericalSimplex_regularSphericalSimplex {v : ℝ}
    (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi / 2) :
    IsRegularSphericalSimplex v (regularSphericalSimplex n v) :=
  isRegularSphericalSimplex_regularSphericalSimplex_of_cos_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hvpi⟩)

/-- Positive non-vacuity witness: a regular spherical simplex of edge length $v$ exists for every
$n \in \mathbb{N}$ and $v \in [0, \pi / 2]$. -/
theorem exists_isRegularSphericalSimplex {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi / 2) :
    ∃ ξ : Fin n → EuclideanSpace ℝ (Fin n), IsRegularSphericalSimplex v ξ :=
  ⟨regularSphericalSimplex n v, isRegularSphericalSimplex_regularSphericalSimplex hv0 hvpi⟩

/-- Negative sharpness witness: for $n \ge 2$ and $\cos v \ne 1$, no constant tuple
$i \mapsto u$ is a regular spherical simplex of angle $v$. -/
theorem not_isRegularSphericalSimplex_const (hn : 2 ≤ n) {v : ℝ} (hcos : Real.cos v ≠ 1)
    (u : EuclideanSpace ℝ (Fin n)) : ¬ IsRegularSphericalSimplex v (fun _ : Fin n ↦ u) := by
  intro h
  have hu := h.norm_eq ⟨0, by omega⟩
  have hinner := h.inner_eq_cos (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])
  rw [real_inner_self_eq_norm_sq, hu, one_pow] at hinner; exact hcos hinner.symm

/-- Non-tautology witness: for $n \ge 2$ and $\cos v \ne 1$, there exists a tuple failing
`IsRegularSphericalSimplex v`. -/
theorem exists_not_isRegularSphericalSimplex (hn : 2 ≤ n) {v : ℝ} (hcos : Real.cos v ≠ 1) :
    ∃ ξ : Fin n → EuclideanSpace ℝ (Fin n), ¬ IsRegularSphericalSimplex v ξ :=
  ⟨fun _ ↦ 0, not_isRegularSphericalSimplex_const hn hcos 0⟩
end RegularSphericalSimplex

/-! ### Gram-sum bound, spherical cap disjointness, and hyperplane avoidance -/

section CapDisjointnessAndAvoidance
variable {n : ℕ}

/-- Gram-sum lower bound for `regularSphericalSimplex n v`: whenever $\cos v \ge 0$,
$(1 - \cos v) \|w\|^2 \le \sum_{i} \langle \xi_i, w \rangle^2$ for every $w \in \mathbb{R}^n$. -/
theorem le_sum_inner_regularSphericalSimplex_sq {v : ℝ} (hcos : 0 ≤ Real.cos v)
    (w : EuclideanSpace ℝ (Fin n)) :
    (1 - Real.cos v) * ‖w‖ ^ 2 ≤ ∑ i : Fin n, ⟪regularSphericalSimplex n v i, w⟫ ^ 2 := by
  let U := simplexAlignEquiv n v
  have hsum : ∑ i : Fin n, ⟪regularSphericalSimplex n v i, w⟫ ^ 2 =
      ∑ i : Fin n, ⟪simplexSymmetricVec n v i, U.symm w⟫ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [regularSphericalSimplex_def, ← U.inner_map_map (simplexSymmetricVec n v i) (U.symm w),
        U.apply_symm_apply]
  rw [hsum, sum_inner_simplexSymmetricVec_sq hcos (U.symm w), U.symm.norm_map]
  linarith [mul_nonneg hcos (sq_nonneg ⟪simplexOnesVec n, U.symm w⟫)]

/-- Two unit vectors $u_1, u_2 \in S^{n-1}$ with $\langle u_1, u_2 \rangle = \cos v$ cannot both
lie in the same spherical cap disk $D_c(r)$ ($c \in S^{n-1}$, $r \in [0, \pi]$) whenever
$4 (1 - \cos r) < 1 - \cos v$. -/
theorem not_mem_sphericalCapDisk_both_of_inner_eq_cos {v r : ℝ}
    {c u₁ u₂ : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h1 : u₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h2 : u₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hinner : ⟪u₁, u₂⟫ = Real.cos v) (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hsep : 4 * (1 - Real.cos r) < 1 - Real.cos v) :
    ¬ (u₁ ∈ sphericalCapDisk c r ∧ u₂ ∈ sphericalCapDisk c r) := by
  rintro ⟨hm1, hm2⟩
  have hc_norm := mem_sphere_zero_iff_norm.mp hc
  have h1_norm := mem_sphere_zero_iff_norm.mp h1
  have h2_norm := mem_sphere_zero_iff_norm.mp h2
  have hc1 := ((mem_sphericalCapDisk_iff_cos_le_inner hc_norm hr0 hrpi).mp hm1).2
  have hc2 := ((mem_sphericalCapDisk_iff_cos_le_inner hc_norm hr0 hrpi).mp hm2).2
  have hd1 : ‖u₁ - c‖ ^ 2 ≤ 2 * (1 - Real.cos r) := by
    rw [norm_sub_sq_eq_two_mul_one_sub_inner h1_norm hc_norm]; linarith
  have hd2 : ‖u₂ - c‖ ^ 2 ≤ 2 * (1 - Real.cos r) := by
    rw [norm_sub_sq_eq_two_mul_one_sub_inner h2_norm hc_norm]; linarith
  have htri : ‖u₁ - u₂‖ ≤ ‖u₁ - c‖ + ‖u₂ - c‖ := by
    simpa [norm_sub_rev c u₂] using norm_sub_le_norm_sub_add_norm_sub u₁ c u₂
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h12 : ‖u₁ - u₂‖ ^ 2 = 2 * (1 - Real.cos v) := by
    rw [norm_sub_sq_eq_two_mul_one_sub_inner h1_norm h2_norm, hinner]
  nlinarith [sq_nonneg (‖u₁ - c‖ - ‖u₂ - c‖)]

/-- Distinct vertices of a regular spherical simplex of angle $v$ have pairwise disjoint spherical
cap disks of radius $r \in [0, \pi]$ whenever $4 (1 - \cos r) < 1 - \cos v$. -/
theorem disjoint_sphericalCapDisk_of_isRegularSphericalSimplex {v r : ℝ}
    {ξ : Fin n → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularSphericalSimplex v ξ)
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) (hsep : 4 * (1 - Real.cos r) < 1 - Real.cos v)
    {i j : Fin n} (hij : i ≠ j) :
    Disjoint (sphericalCapDisk (ξ i) r) (sphericalCapDisk (ξ j) r) := by
  refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
  have ⟨hu_norm, hd1⟩ := mem_sphericalCapDisk.mp hu1
  have ⟨_, hd2⟩ := mem_sphericalCapDisk.mp hu2
  exact not_mem_sphericalCapDisk_both_of_inner_eq_cos (mem_sphere_zero_iff_norm.mpr hu_norm)
    (hξ.mem_sphere i) (hξ.mem_sphere j) (hξ.inner_eq_cos hij) hr0 hrpi hsep
    ⟨mem_sphericalCapDisk.mpr ⟨hξ.norm_eq i, by rwa [sphericalDist_comm]⟩,
      mem_sphericalCapDisk.mpr ⟨hξ.norm_eq j, by rwa [sphericalDist_comm]⟩⟩

/-- Pigeonhole cap-covering lower bound: if unit vectors $y : \iota \to S^{n-1}$ have pairwise
inner product $\cos v$ and every $y_i$ lies in some cap $D_c(r)$ with $c \in S \subseteq S^{n-1}$
where $4 (1 - \cos r) < 1 - \cos v$, then $|\iota| \le |S|$. -/
theorem card_le_of_forall_exists_mem_sphericalCapDisk {ι : Type*} [Fintype ι] {v r : ℝ}
    {y : ι → EuclideanSpace ℝ (Fin n)} {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hy : ∀ i : ι, y i ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hS : ∀ c ∈ S, c ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hinner : ∀ i j : ι, i ≠ j → ⟪y i, y j⟫ = Real.cos v)
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) (hsep : 4 * (1 - Real.cos r) < 1 - Real.cos v)
    (hcov : ∀ i : ι, ∃ c ∈ S, y i ∈ sphericalCapDisk c r) : Fintype.card ι ≤ S.card := by
  classical
  choose f hfS hfy using hcov
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    exact not_mem_sphericalCapDisk_both_of_inner_eq_cos (hS (f i) (hfS i))
      (hy i) (hy j) (hinner i j hne) hr0 hrpi hsep ⟨hfy i, hij ▸ hfy j⟩
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn f (fun i _ ↦ hfS i) (fun i _ j _ h ↦ hinj h)

/-- If the spherical cap disk $D_\xi(r)$ ($\xi \in S^{n-1}$, $r \in [0, \pi]$) meets the great
subsphere $S^{n-2}(w)$ ($w \in S^{n-1}$), then $\langle \xi, w \rangle^2 \le 2 (1 - \cos r)$. -/
theorem inner_sq_le_two_mul_one_sub_cos_of_nonempty_inter_greatSubsphere {r : ℝ}
    {ξ w : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hne : (sphericalCapDisk ξ r ∩ greatSubsphere w).Nonempty) :
    ⟪ξ, w⟫ ^ 2 ≤ 2 * (1 - Real.cos r) := by
  obtain ⟨u, hu_cap, hu_sub⟩ := hne
  have ⟨hu_norm, hu_w⟩ := mem_greatSubsphere.mp hu_sub
  have hξ_norm := mem_sphere_zero_iff_norm.mp hξ
  have hw_norm := mem_sphere_zero_iff_norm.mp hw
  have hcos := ((mem_sphericalCapDisk_iff_cos_le_inner hξ_norm hr0 hrpi).mp hu_cap).2
  have hcs : |⟪ξ, w⟫| ≤ ‖ξ - u‖ := by
    rw [show ⟪ξ, w⟫ = ⟪ξ - u, w⟫ by rw [inner_sub_left, hu_w, sub_zero]]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hw_norm, mul_one])
  have hsq : ⟪ξ, w⟫ ^ 2 ≤ ‖ξ - u‖ ^ 2 := by
    rw [← sq_abs ⟪ξ, w⟫]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hnorm_sq : ‖ξ - u‖ ^ 2 = 2 * (1 - ⟪u, ξ⟫) := by
    rw [norm_sub_sq_eq_two_mul_one_sub_inner hξ_norm hu_norm, real_inner_comm]
  linarith

/-- Hyperplane cap-avoidance: whenever $\cos v \ge 0$, $r \in [0, \pi]$, and
$2 n (1 - \cos r) < 1 - \cos v$, no central great subsphere $S^{n-2}(w)$ ($w \in S^{n-1}$)
intersects all $n$ spherical caps of `regularSphericalSimplex n v`. -/
theorem not_forall_nonempty_sphericalCapDisk_inter_greatSubsphere {v r : ℝ}
    (hv : 0 ≤ Real.cos v) (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hsep : 2 * (n : ℝ) * (1 - Real.cos r) < 1 - Real.cos v)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ¬ ∀ i : Fin n,
      (sphericalCapDisk (regularSphericalSimplex n v i) r ∩ greatSubsphere w).Nonempty := by
  intro hall
  have hξ := isRegularSphericalSimplex_regularSphericalSimplex_of_cos_nonneg (n := n) hv
  have hlow : 1 - Real.cos v ≤ ∑ i : Fin n, ⟪regularSphericalSimplex n v i, w⟫ ^ 2 := by
    simpa [mem_sphere_zero_iff_norm.mp hw] using
      le_sum_inner_regularSphericalSimplex_sq (n := n) hv w
  have hup : ∑ i : Fin n, ⟪regularSphericalSimplex n v i, w⟫ ^ 2 ≤
      2 * (n : ℝ) * (1 - Real.cos r) := by
    calc ∑ i : Fin n, ⟪regularSphericalSimplex n v i, w⟫ ^ 2
        ≤ ∑ _i : Fin n, 2 * (1 - Real.cos r) := Finset.sum_le_sum fun i _ ↦
          inner_sq_le_two_mul_one_sub_cos_of_nonempty_inter_greatSubsphere
            (hξ.mem_sphere i) hw hr0 hrpi (hall i)
      _ = 2 * (n : ℝ) * (1 - Real.cos r) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith
end CapDisjointnessAndAvoidance

/-! ### 2-Plane rotations, spherical lunes, and Gram–Schmidt stability -/

section PlaneRotationAndLune
variable {n : ℕ}

/-- 2-plane rotation in the span of $(p, q)$ by angle $\theta$, constructed as the composition of
two Householder reflections across $q^\perp$ and
$(\sin(\theta / 2)\, p - \cos(\theta / 2)\, q)^\perp$. For orthonormal $(p, q)$, it rotates
$p \mapsto \cos \theta \, p + \sin \theta \, q$,
$q \mapsto -\sin \theta \, p + \cos \theta \, q$, fixes $\{p, q\}^\perp$, and belongs to
$SO(n)$. -/
noncomputable def planeRotation (p q : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Submodule.reflection (ℝ ∙ q)ᗮ).trans
    (Submodule.reflection (ℝ ∙ (Real.sin (θ / 2) • p - Real.cos (θ / 2) • q))ᗮ)

theorem planeRotation_def (p q : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    planeRotation p q θ =
      (Submodule.reflection (ℝ ∙ q)ᗮ).trans
        (Submodule.reflection (ℝ ∙ (Real.sin (θ / 2) • p - Real.cos (θ / 2) • q))ᗮ) := (rfl)

@[simp, grind =] theorem planeRotation_zero (p q : EuclideanSpace ℝ (Fin n)) :
    planeRotation p q 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  apply LinearIsometryEquiv.ext; intro x
  have hsub : (ℝ ∙ (Real.sin (0 / 2) • p - Real.cos (0 / 2) • q))ᗮ = (ℝ ∙ q)ᗮ := by
    ext y; simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [planeRotation_def, LinearIsometryEquiv.trans_apply, reflection_congr hsub,
    Submodule.reflection_reflection]; rfl

private lemma norm_sin_sub_cos_axis {p q : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0) (θ : ℝ) :
    ‖Real.sin (θ / 2) • p - Real.cos (θ / 2) • q‖ = 1 := by
  set u := Real.sin (θ / 2) • p - Real.cos (θ / 2) • q
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hp, hq, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hpq]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by linarith [norm_nonneg u]

/-- For orthonormal $(p, q)$, `planeRotation p q θ` is a rotation ($\det = 1$). -/
theorem isRotation_planeRotation {p q : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0) (θ : ℝ) :
    PaperLib.LinearIsometryEquiv.IsRotation (planeRotation p q θ) := by
  rw [PaperLib.LinearIsometryEquiv.isRotation_iff, planeRotation_def]
  change LinearMap.det ((Submodule.reflection
    (ℝ ∙ (Real.sin (θ / 2) • p - Real.cos (θ / 2) • q))ᗮ).toLinearMap.comp
      (Submodule.reflection (ℝ ∙ q)ᗮ).toLinearMap) = 1
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq; norm_num at hq
  have hu_norm := norm_sin_sub_cos_axis hp hq hpq θ
  have hu_ne : Real.sin (θ / 2) • p - Real.cos (θ / 2) • q ≠ 0 :=
    fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  rw [LinearMap.det_comp, det_reflection_ortho_singleton hu_ne,
    det_reflection_ortho_singleton hq_ne]; norm_num

/-- Every vector orthogonal to both `p` and `q` is fixed by `planeRotation p q θ`. -/
theorem planeRotation_apply_of_orthogonal {p q x : EuclideanSpace ℝ (Fin n)}
    (hxp : ⟪x, p⟫ = 0) (hxq : ⟪x, q⟫ = 0) (θ : ℝ) : planeRotation p q θ x = x := by
  rw [planeRotation_def, LinearIsometryEquiv.trans_apply]
  have hx1 : x ∈ (ℝ ∙ q)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hxq
  have hx2 : x ∈ (ℝ ∙ (Real.sin (θ / 2) • p - Real.cos (θ / 2) • q))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, hxp, hxq]; ring
  rw [Submodule.reflection_mem_subspace_eq_self hx1, Submodule.reflection_mem_subspace_eq_self hx2]

/-- If $(p, q)$ is orthonormal and both vectors are orthogonal to $w$, then `planeRotation p q θ`
is a subspace rotation around $w$. -/
theorem isSubspaceRotation_planeRotation {p q w : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0)
    (hpw : ⟪p, w⟫ = 0) (hqw : ⟪q, w⟫ = 0) (θ : ℝ) :
    PaperLib.LinearIsometryEquiv.IsSubspaceRotation w (planeRotation p q θ) :=
  PaperLib.LinearIsometryEquiv.isSubspaceRotation_iff.mpr
    ⟨isRotation_planeRotation hp hq hpq θ,
      planeRotation_apply_of_orthogonal (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) θ⟩

/-- Explicit Rodrigues formula for `planeRotation p q θ x` when $(p, q)$ is orthonormal. -/
theorem planeRotation_apply {p q : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planeRotation p q θ x =
      x + ((Real.cos θ - 1) * ⟪x, p⟫ - Real.sin θ * ⟪x, q⟫) • p +
        (Real.sin θ * ⟪x, p⟫ + (Real.cos θ - 1) * ⟪x, q⟫) • q := by
  set u := Real.sin (θ / 2) • p - Real.cos (θ / 2) • q
  rw [planeRotation_def, LinearIsometryEquiv.trans_apply,
    reflection_ortho_singleton_apply hq x,
    reflection_ortho_singleton_apply (norm_sin_sub_cos_axis hp hq hpq θ)]
  have hqp : ⟪q, p⟫ = 0 := by rw [real_inner_comm, hpq]
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hinner : ⟪x - (2 * ⟪x, q⟫) • q, u⟫ =
      Real.sin (θ / 2) * ⟪x, p⟫ + Real.cos (θ / 2) * ⟪x, q⟫ := by
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hqp, hqq]; ring
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcos_s : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hcos_c : Real.cos θ - 1 = 2 * Real.cos (θ / 2) ^ 2 - 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  rw [hinner]
  change (x - (2 * ⟪x, q⟫) • q) -
      (2 * (Real.sin (θ / 2) * ⟪x, p⟫ + Real.cos (θ / 2) * ⟪x, q⟫)) •
        (Real.sin (θ / 2) • p - Real.cos (θ / 2) • q) = _
  rw [smul_sub, smul_smul, smul_smul]
  have hc1 : -((2 * (Real.sin (θ / 2) * ⟪x, p⟫ + Real.cos (θ / 2) * ⟪x, q⟫)) *
      Real.sin (θ / 2)) = (Real.cos θ - 1) * ⟪x, p⟫ - Real.sin θ * ⟪x, q⟫ := by
    rw [hsin, hcos_s]; ring
  have hc2 : -(2 * ⟪x, q⟫) + (2 * (Real.sin (θ / 2) * ⟪x, p⟫ + Real.cos (θ / 2) * ⟪x, q⟫)) *
      Real.cos (θ / 2) = Real.sin θ * ⟪x, p⟫ + (Real.cos θ - 1) * ⟪x, q⟫ := by
    rw [hsin, hcos_c]; ring
  rw [← hc1, ← hc2]; module

/-- Action of `planeRotation p q θ` on the first basis vector `p`. -/
theorem planeRotation_self_left {p q : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0) (θ : ℝ) :
    planeRotation p q θ p = Real.cos θ • p + Real.sin θ • q := by
  rw [planeRotation_apply hp hq hpq θ p, real_inner_self_eq_norm_sq, hp, one_pow, hpq]
  simp only [mul_one, mul_zero, sub_zero, add_zero]; module

/-- Action of `planeRotation p q θ` on the second basis vector `q`. -/
theorem planeRotation_self_right {p q : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0) (θ : ℝ) :
    planeRotation p q θ q = (-Real.sin θ) • p + Real.cos θ • q := by
  have hqp : ⟪q, p⟫ = 0 := by rw [real_inner_comm, hpq]
  rw [planeRotation_apply hp hq hpq θ q, real_inner_self_eq_norm_sq, hq, one_pow, hqp]
  simp only [mul_zero, mul_one, zero_sub, zero_add]; module

/-- Inverse of `planeRotation p q θ` for orthonormal $(p, q)$ is `planeRotation p q (-θ)`. -/
theorem planeRotation_symm {p q : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ = 0) (θ : ℝ) :
    (planeRotation p q θ).symm = planeRotation p q (-θ) := by
  apply LinearIsometryEquiv.ext; intro x
  rw [LinearIsometryEquiv.symm_apply_eq]
  set y := planeRotation p q (-θ) x; set α := ⟪x, p⟫; set β := ⟪x, q⟫
  set c := Real.cos θ; set s := Real.sin θ
  have hqp : ⟪q, p⟫ = 0 := by rw [real_inner_comm, hpq]
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hy : y = x + ((c - 1) * α + s * β) • p + (-s * α + (c - 1) * β) • q := by
    rw [show y = planeRotation p q (-θ) x from rfl, planeRotation_apply hp hq hpq (-θ) x,
      Real.cos_neg, Real.sin_neg]
    congr 2; rw [show (c - 1) * α - -s * β = (c - 1) * α + s * β by ring]
  have hyp : ⟪y, p⟫ = c * α + s * β := by
    rw [hy]; simp only [inner_add_left, real_inner_smul_left, hpp, hqp]; ring
  have hyq : ⟪y, q⟫ = -s * α + c * β := by
    rw [hy]; simp only [inner_add_left, real_inner_smul_left, hpq, hqq]; ring
  rw [planeRotation_apply hp hq hpq θ y, hyp, hyq, hy]
  have hpyth : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hc1 : (c - 1) * α + s * β + ((c - 1) * (c * α + s * β) - s * (-s * α + c * β)) = 0 := by
    linear_combination α * hpyth
  have hc2 : -s * α + (c - 1) * β + (s * (c * α + s * β) + (c - 1) * (-s * α + c * β)) = 0 := by
    linear_combination β * hpyth
  calc x = x + (0 : ℝ) • p + (0 : ℝ) • q := by simp
    _ = x + ((c - 1) * α + s * β + ((c - 1) * (c * α + s * β) - s * (-s * α + c * β))) • p +
          (-s * α + (c - 1) * β + (s * (c * α + s * β) + (c - 1) * (-s * α + c * β))) • q := by
        rw [hc1, hc2]
    _ = _ := by module

private lemma norm_inner_smul_sub_inner_smul_le (a₁ a₂ b₁ b₂ x : EuclideanSpace ℝ (Fin n))
    (ha₂ : ‖a₂‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    ‖⟪x, a₁⟫ • b₁ - ⟪x, a₂⟫ • b₂‖ ≤ (‖a₁ - a₂‖ + ‖b₁ - b₂‖) * ‖x‖ := by
  have hid : ⟪x, a₁⟫ • b₁ - ⟪x, a₂⟫ • b₂ = ⟪x, a₁ - a₂⟫ • b₁ + ⟪x, a₂⟫ • (b₁ - b₂) := by
    rw [inner_sub_right, sub_smul, smul_sub]; module
  rw [hid]
  have h1 : ‖⟪x, a₁ - a₂⟫ • b₁‖ ≤ ‖a₁ - a₂‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, hb₁, mul_one, mul_comm]
    exact abs_real_inner_le_norm x (a₁ - a₂)
  have h2 : ‖⟪x, a₂⟫ • (b₁ - b₂)‖ ≤ ‖b₁ - b₂‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪x, a₂⟫| ≤ ‖x‖ := by simpa [ha₂, mul_one] using abs_real_inner_le_norm x a₂
    exact (mul_le_mul_of_nonneg_right hcs (norm_nonneg _)).trans_eq (mul_comm _ _)
  exact (norm_add_le _ _).trans (by linarith)

/-- Basis-perturbation stability of `planeRotation` for arbitrary `x`:
$\|R_{p_1, q_1}(\theta) x - R_{p_2, q_2}(\theta) x\| \le
6 (\|p_1 - p_2\| + \|q_1 - q_2\|) \|x\|$. -/
theorem norm_planeRotation_sub_planeRotation_le_mul_norm
    {p₁ q₁ p₂ q₂ x : EuclideanSpace ℝ (Fin n)}
    (hp₁ : ‖p₁‖ = 1) (hq₁ : ‖q₁‖ = 1) (hpq₁ : ⟪p₁, q₁⟫ = 0)
    (hp₂ : ‖p₂‖ = 1) (hq₂ : ‖q₂‖ = 1) (hpq₂ : ⟪p₂, q₂⟫ = 0) (θ : ℝ) :
    ‖planeRotation p₁ q₁ θ x - planeRotation p₂ q₂ θ x‖ ≤
      6 * (‖p₁ - p₂‖ + ‖q₁ - q₂‖) * ‖x‖ := by
  rw [planeRotation_apply hp₁ hq₁ hpq₁ θ x, planeRotation_apply hp₂ hq₂ hpq₂ θ x]
  set c : ℝ := Real.cos θ - 1; set s : ℝ := Real.sin θ
  have hc : |c| ≤ 2 := abs_le.mpr ⟨by linarith [Real.neg_one_le_cos θ],
    by linarith [Real.cos_le_one θ]⟩
  have hs : |s| ≤ 1 := Real.abs_sin_le_one θ
  have hid : (x + (c * ⟪x, p₁⟫ - s * ⟪x, q₁⟫) • p₁ + (s * ⟪x, p₁⟫ + c * ⟪x, q₁⟫) • q₁) -
      (x + (c * ⟪x, p₂⟫ - s * ⟪x, q₂⟫) • p₂ + (s * ⟪x, p₂⟫ + c * ⟪x, q₂⟫) • q₂) =
      c • ((⟪x, p₁⟫ • p₁ - ⟪x, p₂⟫ • p₂) + (⟪x, q₁⟫ • q₁ - ⟪x, q₂⟫ • q₂)) +
      s • ((⟪x, p₁⟫ • q₁ - ⟪x, p₂⟫ • q₂) - (⟪x, q₁⟫ • p₁ - ⟪x, q₂⟫ • p₂)) := by module
  rw [hid]
  have hpp := norm_inner_smul_sub_inner_smul_le p₁ p₂ p₁ p₂ x hp₂ hp₁
  have hqq := norm_inner_smul_sub_inner_smul_le q₁ q₂ q₁ q₂ x hq₂ hq₁
  have hpq := norm_inner_smul_sub_inner_smul_le p₁ p₂ q₁ q₂ x hp₂ hq₁
  have hqp := norm_inner_smul_sub_inner_smul_le q₁ q₂ p₁ p₂ x hq₂ hp₁
  have ht1 : ‖c • ((⟪x, p₁⟫ • p₁ - ⟪x, p₂⟫ • p₂) + (⟪x, q₁⟫ • q₁ - ⟪x, q₂⟫ • q₂))‖ ≤
      4 * (‖p₁ - p₂‖ + ‖q₁ - q₂‖) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hadd : ‖(⟪x, p₁⟫ • p₁ - ⟪x, p₂⟫ • p₂) + (⟪x, q₁⟫ • q₁ - ⟪x, q₂⟫ • q₂)‖ ≤
        2 * (‖p₁ - p₂‖ + ‖q₁ - q₂‖) * ‖x‖ := by
      linarith [norm_add_le (⟪x, p₁⟫ • p₁ - ⟪x, p₂⟫ • p₂) (⟪x, q₁⟫ • q₁ - ⟪x, q₂⟫ • q₂)]
    exact (mul_le_mul hc hadd (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht2 : ‖s • ((⟪x, p₁⟫ • q₁ - ⟪x, p₂⟫ • q₂) - (⟪x, q₁⟫ • p₁ - ⟪x, q₂⟫ • p₂))‖ ≤
      2 * (‖p₁ - p₂‖ + ‖q₁ - q₂‖) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖(⟪x, p₁⟫ • q₁ - ⟪x, p₂⟫ • q₂) - (⟪x, q₁⟫ • p₁ - ⟪x, q₂⟫ • p₂)‖ ≤
        2 * (‖p₁ - p₂‖ + ‖q₁ - q₂‖) * ‖x‖ := by
      linarith [norm_sub_le (⟪x, p₁⟫ • q₁ - ⟪x, p₂⟫ • q₂) (⟪x, q₁⟫ • p₁ - ⟪x, q₂⟫ • p₂)]
    exact (mul_le_mul hs hsub (norm_nonneg _) zero_le_one).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by linarith)

/-- Basis-perturbation stability of `planeRotation` on the unit sphere $S^{n-1}$:
$\|R_{p_1, q_1}(\theta) x - R_{p_2, q_2}(\theta) x\| \le 6 (\|p_1 - p_2\| + \|q_1 - q_2\|)$. -/
theorem norm_planeRotation_sub_planeRotation_le {p₁ q₁ p₂ q₂ x : EuclideanSpace ℝ (Fin n)}
    (hp₁ : ‖p₁‖ = 1) (hq₁ : ‖q₁‖ = 1) (hpq₁ : ⟪p₁, q₁⟫ = 0)
    (hp₂ : ‖p₂‖ = 1) (hq₂ : ‖q₂‖ = 1) (hpq₂ : ⟪p₂, q₂⟫ = 0) (hx : ‖x‖ = 1) (θ : ℝ) :
    ‖planeRotation p₁ q₁ θ x - planeRotation p₂ q₂ θ x‖ ≤ 6 * (‖p₁ - p₂‖ + ‖q₁ - q₂‖) := by
  simpa [hx, mul_one] using
    norm_planeRotation_sub_planeRotation_le_mul_norm hp₁ hq₁ hpq₁ hp₂ hq₂ hpq₂ (x := x) θ

/-- The spherical lune formed by the union of all central great $(n - 2)$-subspheres
$S^{n-2}(w)$ ($w \in S^{n-1}$) intersecting both spherical cap disks $D_{\xi_1}(\delta)$ and
$D_{\xi_2}(\delta)$. -/
def sphericalLune (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (sphericalCapDisk ξ₁ δ ∩ greatSubsphere w).Nonempty ∧
    (sphericalCapDisk ξ₂ δ ∩ greatSubsphere w).Nonempty ∧
    u ∈ greatSubsphere w}

theorem sphericalLune_def (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    sphericalLune ξ₁ ξ₂ δ =
      {u | ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (sphericalCapDisk ξ₁ δ ∩ greatSubsphere w).Nonempty ∧
        (sphericalCapDisk ξ₂ δ ∩ greatSubsphere w).Nonempty ∧
        u ∈ greatSubsphere w} := (rfl)

@[simp, grind =] theorem mem_sphericalLune {ξ₁ ξ₂ u : EuclideanSpace ℝ (Fin n)} {δ : ℝ} :
    u ∈ sphericalLune ξ₁ ξ₂ δ ↔
      ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (sphericalCapDisk ξ₁ δ ∩ greatSubsphere w).Nonempty ∧
        (sphericalCapDisk ξ₂ δ ∩ greatSubsphere w).Nonempty ∧
        u ∈ greatSubsphere w := Iff.rfl

/-- Every great subsphere $S^{n-2}(w)$ ($w \in S^{n-1}$) intersecting both $D_{\xi_1}(\delta)$
and $D_{\xi_2}(\delta)$ is contained in `sphericalLune ξ₁ ξ₂ δ`. -/
theorem greatSubsphere_subset_sphericalLune {ξ₁ ξ₂ w : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h1 : (sphericalCapDisk ξ₁ δ ∩ greatSubsphere w).Nonempty)
    (h2 : (sphericalCapDisk ξ₂ δ ∩ greatSubsphere w).Nonempty) :
    greatSubsphere w ⊆ sphericalLune ξ₁ ξ₂ δ := fun _ hu ↦ ⟨w, hw, h1, h2, hu⟩

/-- Symmetry of `sphericalLune` in its two center points. -/
theorem sphericalLune_comm (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    sphericalLune ξ₁ ξ₂ δ = sphericalLune ξ₂ ξ₁ δ := by
  ext u; simp only [mem_sphericalLune]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2, hu⟩ ↦ ⟨h2, h1, hu⟩, fun ⟨h1, h2, hu⟩ ↦ ⟨h2, h1, hu⟩⟩

/-- Monotonicity of `sphericalLune` in the cap radius $\delta$. -/
theorem sphericalLune_mono (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    sphericalLune ξ₁ ξ₂ δ₁ ⊆ sphericalLune ξ₁ ξ₂ δ₂ := by
  rintro u ⟨w, hw, h1, h2, hu⟩
  exact ⟨w, hw, h1.mono (inter_subset_inter_left _ (sphericalCapDisk_mono ξ₁ h)),
    h2.mono (inter_subset_inter_left _ (sphericalCapDisk_mono ξ₂ h)), hu⟩

/-- Every element of `sphericalLune ξ₁ ξ₂ δ` lies on the unit sphere $S^{n-1}$. -/
theorem sphericalLune_subset_sphere (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    sphericalLune ξ₁ ξ₂ δ ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rintro u ⟨_, _, _, _, hu⟩; exact mem_sphere_zero_iff_norm.mpr (mem_greatSubsphere.mp hu).1

/-- Orthogonal equivariance of `sphericalLune`:
$U(\mathrm{sphericalLune}(\xi_1, \xi_2, \delta)) =
\mathrm{sphericalLune}(U \xi_1, U \xi_2, \delta)$. -/
theorem image_sphericalLune_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    U '' sphericalLune ξ₁ ξ₂ δ = sphericalLune (U ξ₁) (U ξ₂) δ := by
  have hsub : ∀ {ξ w : EuclideanSpace ℝ (Fin n)}
      (V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      (sphericalCapDisk ξ δ ∩ greatSubsphere w).Nonempty →
      (sphericalCapDisk (V ξ) δ ∩ greatSubsphere (V w)).Nonempty := fun V ⟨z, hz1, hz2⟩ ↦
    ⟨V z, mem_sphericalCapDisk.mpr ⟨by simp [(mem_sphericalCapDisk.mp hz1).1], by
        rw [sphericalDist_linearIsometryEquiv]; exact (mem_sphericalCapDisk.mp hz1).2⟩,
      mem_greatSubsphere.mpr ⟨by simp [(mem_greatSubsphere.mp hz2).1], by
        rw [V.inner_map_map]; exact (mem_greatSubsphere.mp hz2).2⟩⟩
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨w, hw, h1, h2, hx⟩, rfl⟩
    exact ⟨U w, by simpa using hw, hsub U h1, hsub U h2, mem_greatSubsphere.mpr
      ⟨by simp [(mem_greatSubsphere.mp hx).1], by
        rw [U.inner_map_map]; exact (mem_greatSubsphere.mp hx).2⟩⟩
  · rintro ⟨w, hw, h1, h2, hy⟩
    exact ⟨U.symm y, ⟨U.symm w, by simpa using hw, by simpa using hsub U.symm h1,
      by simpa using hsub U.symm h2, mem_greatSubsphere.mpr
        ⟨by simp [(mem_greatSubsphere.mp hy).1], by
          rw [U.symm.inner_map_map]; exact (mem_greatSubsphere.mp hy).2⟩⟩, U.apply_symm_apply y⟩
end PlaneRotationAndLune

/-! ### Gram–Schmidt normalization and orthogonal complement existence -/

section GramSchmidtAndOrthogonal
variable {n : ℕ}

/-- Normalized component of `u` orthogonal to `p`:
`unitOrthogonalInSpan p u = ‖u - ⟪u, p⟫ • p‖⁻¹ • (u - ⟪u, p⟫ • p)`. -/
noncomputable def unitOrthogonalInSpan (p u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ‖u - ⟪u, p⟫ • p‖⁻¹ • (u - ⟪u, p⟫ • p)

theorem unitOrthogonalInSpan_def (p u : EuclideanSpace ℝ (Fin n)) :
    unitOrthogonalInSpan p u = ‖u - ⟪u, p⟫ • p‖⁻¹ • (u - ⟪u, p⟫ • p) := (rfl)

/-- Whenever `u - ⟪u, p⟫ • p ≠ 0`, `unitOrthogonalInSpan p u` is a unit vector. -/
theorem norm_unitOrthogonalInSpan {p u : EuclideanSpace ℝ (Fin n)}
    (hne : u - ⟪u, p⟫ • p ≠ 0) : ‖unitOrthogonalInSpan p u‖ = 1 := by
  rw [unitOrthogonalInSpan_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- For any unit vector `p`, `unitOrthogonalInSpan p u` is orthogonal to `p`. -/
theorem inner_unitOrthogonalInSpan_left {p u : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ = 1) :
    ⟪p, unitOrthogonalInSpan p u⟫ = 0 := by
  rw [unitOrthogonalInSpan_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, one_pow, mul_one, real_inner_comm p u, sub_self, mul_zero]

/-- If `p` and `u` are both orthogonal to `w`, then so is `unitOrthogonalInSpan p u`. -/
theorem inner_unitOrthogonalInSpan_of_orthogonal {p u w : EuclideanSpace ℝ (Fin n)}
    (hp : ⟪p, w⟫ = 0) (hu : ⟪u, w⟫ = 0) : ⟪unitOrthogonalInSpan p u, w⟫ = 0 := by
  rw [unitOrthogonalInSpan_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    hp, hu, mul_zero, sub_zero, mul_zero]

/-- For unit vectors $p, u$ with $\langle u, p \rangle = \cos v$ ($v \in [0, \pi]$), the orthogonal
component has norm $\sin v$. -/
theorem norm_sub_inner_smul_of_inner_eq_cos {p u : EuclideanSpace ℝ (Fin n)} {v : ℝ}
    (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hinner : ⟪u, p⟫ = Real.cos v)
    (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) : ‖u - ⟪u, p⟫ • p‖ = Real.sin v := by
  have hsq : ‖u - ⟪u, p⟫ • p‖ ^ 2 = Real.sin v ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, hp, mul_one,
      sq_abs, hinner]; linarith [Real.sin_sq_add_cos_sq v]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvpi)).mp hsq

private lemma norm_proj_sub_proj_le {p₁ u₁ p₂ u₂ : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hp₁ : ‖p₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hdp : ‖p₁ - p₂‖ ≤ d) (hdu : ‖u₁ - u₂‖ ≤ d) :
    ‖(u₁ - ⟪u₁, p₁⟫ • p₁) - (u₂ - ⟪u₂, p₂⟫ • p₂)‖ ≤ 4 * d := by
  have hid : (u₁ - ⟪u₁, p₁⟫ • p₁) - (u₂ - ⟪u₂, p₂⟫ • p₂) =
      (u₁ - u₂) - (⟪u₁ - u₂, p₁⟫ • p₁ + ⟪u₂, p₁ - p₂⟫ • p₁ + ⟪u₂, p₂⟫ • (p₁ - p₂)) := by
    rw [inner_sub_left, inner_sub_right, sub_smul, sub_smul, smul_sub]; module
  rw [hid]
  have h1 : ‖⟪u₁ - u₂, p₁⟫ • p₁‖ ≤ d := by
    rw [norm_smul, Real.norm_eq_abs, hp₁, mul_one]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hp₁, mul_one]; exact hdu)
  have h2 : ‖⟪u₂, p₁ - p₂⟫ • p₁‖ ≤ d := by
    rw [norm_smul, Real.norm_eq_abs, hp₁, mul_one]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hu₂, one_mul]; exact hdp)
  have h3 : ‖⟪u₂, p₂⟫ • (p₁ - p₂)‖ ≤ d := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪u₂, p₂⟫| ≤ 1 := by simpa [hu₂, hp₂, mul_one] using abs_real_inner_le_norm u₂ p₂
    exact (mul_le_mul hcs hdp (norm_nonneg _) zero_le_one).trans_eq (one_mul d)
  have ha := norm_add_le (⟪u₁ - u₂, p₁⟫ • p₁ + ⟪u₂, p₁ - p₂⟫ • p₁) (⟪u₂, p₂⟫ • (p₁ - p₂))
  have hb := norm_add_le (⟪u₁ - u₂, p₁⟫ • p₁) (⟪u₂, p₁ - p₂⟫ • p₁)
  exact (norm_sub_le _ _).trans (by linarith)

/-- Non-vanishing of the perturbed Gram–Schmidt orthogonal component
$u_2 - \langle u_2, p_2 \rangle p_2$ under unit-vector perturbations $\|p_1 - p_2\| \le d$,
$\|u_1 - u_2\| \le d$ with $4 d < s$. -/
theorem sub_inner_smul_ne_zero_of_norm_sub_le {p₁ u₁ p₂ u₂ : EuclideanSpace ℝ (Fin n)} {s d : ℝ}
    (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (hu₂ : ‖u₂‖ = 1) (hs : ‖u₁ - ⟪u₁, p₁⟫ • p₁‖ = s)
    (hdp : ‖p₁ - p₂‖ ≤ d) (hdu : ‖u₁ - u₂‖ ≤ d) (h4d : 4 * d < s) :
    u₂ - ⟪u₂, p₂⟫ • p₂ ≠ 0 := by
  intro hzero
  have hdiff := norm_proj_sub_proj_le hp₁ hu₂ hp₂ hdp hdu
  rw [hzero, sub_zero, hs] at hdiff; linarith

/-- Quantitative stability of Gram–Schmidt normalization: for unit vectors with
$\|p_1 - p_2\| \le d$, $\|u_1 - u_2\| \le d$, $\|u_1 - \langle u_1, p_1 \rangle p_1\| = s > 0$,
and $4 d < s$, we have
$\|\mathrm{unitOrthogonalInSpan}(p_1, u_1) - \mathrm{unitOrthogonalInSpan}(p_2, u_2)\| \le
8 d / s$. -/
theorem norm_unitOrthogonalInSpan_sub_le {p₁ u₁ p₂ u₂ : EuclideanSpace ℝ (Fin n)} {s d : ℝ}
    (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hs : ‖u₁ - ⟪u₁, p₁⟫ • p₁‖ = s) (hs_pos : 0 < s)
    (hdp : ‖p₁ - p₂‖ ≤ d) (hdu : ‖u₁ - u₂‖ ≤ d) (h4d : 4 * d < s) :
    ‖unitOrthogonalInSpan p₁ u₁ - unitOrthogonalInSpan p₂ u₂‖ ≤ 8 * d / s := by
  set a := u₁ - ⟪u₁, p₁⟫ • p₁; set b := u₂ - ⟪u₂, p₂⟫ • p₂
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr
    (sub_inner_smul_ne_zero_of_norm_sub_le hp₁ hp₂ hu₂ hs hdp hdu h4d)
  have hdiff : ‖a - b‖ ≤ 4 * d := norm_proj_sub_proj_le hp₁ hu₂ hp₂ hdp hdu
  have hid : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; module
  rw [unitOrthogonalInSpan_def, unitOrthogonalInSpan_def]
  change ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 8 * d / s; rw [hid]
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ 4 * d / s := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), hs, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hdiff hs_pos.le
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ 4 * d / s := by
    rw [norm_smul, Real.norm_eq_abs, hs]
    have hcoeff : |s⁻¹ - ‖b‖⁻¹| * ‖b‖ = |‖b‖ - s| / s := by
      rw [show s⁻¹ - ‖b‖⁻¹ = (‖b‖ - s) / (s * ‖b‖) by field_simp [hs_pos.ne', hb_pos.ne'],
        abs_div, abs_of_pos (mul_pos hs_pos hb_pos)]
      field_simp [hb_pos.ne']
    rw [hcoeff]
    have hrev : |‖b‖ - s| ≤ 4 * d := by
      rw [← hs, abs_sub_comm]; exact (abs_norm_sub_norm_le a b).trans hdiff
    exact div_le_div_of_nonneg_right hrev hs_pos.le
  calc ‖‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ ≤ 4 * d / s + 4 * d / s := add_le_add h1 h2
    _ = 8 * d / s := by ring

/-- In dimension $n \ge 3$, for any two vectors $a, b \in \mathbb{R}^n$ there exists a unit vector
$q \in S^{n-1}$ orthogonal to both $a$ and $b$. -/
theorem exists_unit_orthogonal_of_three_le (hn : 3 ≤ n) (a b : EuclideanSpace ℝ (Fin n)) :
    ∃ q ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪q, a⟫ = 0 ∧ ⟪q, b⟫ = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ a) ⊔ (ℝ ∙ b)
  have hspan_le : ∀ x : EuclideanSpace ℝ (Fin n), Module.finrank ℝ (ℝ ∙ x) ≤ 1 := fun x ↦ by
    by_cases hx : x = 0
    · rw [show (ℝ ∙ x) = ⊥ by ext y; simp [hx], finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hx]
  have hS_le : Module.finrank ℝ S ≤ 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ a) (ℝ ∙ b)
    have ha := hspan_le a; have hb := hspan_le b
    change Module.finrank ℝ (↥((ℝ ∙ a) ⊔ (ℝ ∙ b))) ≤ 2; omega
  have horth_dim : 1 ≤ Module.finrank ℝ Sᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Sᗮ ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at horth_dim; omega)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  · have hva : ⟪a, v⟫ = 0 := (Submodule.mem_orthogonal S v).mp hv_mem a
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a))
    rw [real_inner_smul_left, real_inner_comm, hva, mul_zero]
  · have hvb : ⟪b, v⟫ = 0 := (Submodule.mem_orthogonal S v).mp hv_mem b
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
    rw [real_inner_smul_left, real_inner_comm, hvb, mul_zero]

end GramSchmidtAndOrthogonal

end Convex
