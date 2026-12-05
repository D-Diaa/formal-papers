module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cayley–Klein Quadrics, Projective Model Spaces, and Flag-Compatible Orthogonal Groups

Coordinate, bilinear, projective, and matrix-group foundations of $n$-dimensional Cayley–Klein
geometry parameterized by $k : \mathrm{Fin}\, n \to \mathbb{R}$ on homogeneous coordinates
$\mathrm{Fin}\, (n + 1) \to \mathbb{R}$.

## Main definitions

- `PaperLib.CayleyKlein.IsDiscreteSpec`, `PaperLib.CayleyKlein.cumWeight`,
  `PaperLib.CayleyKlein.relWeight`: discrete specifications, cumulative weights $\kappa_{0 m}$, and
  relative cocycle weights $\kappa_{a b}$.
- `PaperLib.CayleyKlein.ckDot`, `PaperLib.CayleyKlein.ckBilin`,
  `PaperLib.CayleyKlein.ckQuad`: Cayley–Klein symmetric scalar pairing, bilinear form, and
  quadratic form.
- `PaperLib.CayleyKlein.ckSpace`, `PaperLib.CayleyKlein.ckOrigin`,
  `PaperLib.CayleyKlein.AreCKOrthogonal`, `PaperLib.CayleyKlein.prefixSpec`,
  `PaperLib.CayleyKlein.subspaceIncl`, `PaperLib.CayleyKlein.projSubspaceIncl`: projective model
  space, polar orthogonality, and zero-padded nested subspace inclusions.
- `PaperLib.CayleyKlein.blockStart`, `PaperLib.CayleyKlein.blockEnd`,
  `PaperLib.CayleyKlein.IsFlagInvariant`, `PaperLib.CayleyKlein.IsUpperOrthogonal`,
  `PaperLib.CayleyKlein.IsLowerOrthogonal`, `PaperLib.CayleyKlein.IsGenOrthogonal`,
  `PaperLib.CayleyKlein.IsGenOrthogonal.projMap`: interval blocks, generalized flag-orthogonal
  matrices, and induced projective actions.

## Main results

- `PaperLib.CayleyKlein.ckDot_mul_ckDot_sub_sq`: weighted Lagrange–Binet–Cauchy identity.
- `PaperLib.CayleyKlein.mk_mem_ckSpace_iff`,
  `PaperLib.CayleyKlein.mem_ckSpace_projSubspaceIncl_iff`,
  `PaperLib.CayleyKlein.areCKOrthogonal_projSubspaceIncl_iff`: unit-pseudosphere
  characterization of `ckSpace` and pullback along nested projective inclusions.
- `PaperLib.CayleyKlein.isUpperOrthogonal_iff_isLowerOrthogonal`: unconditional equivalence
  between upper column-orthogonal and lower row-orthogonal matrices.
- `PaperLib.CayleyKlein.IsGenOrthogonal.mul`,
  `PaperLib.CayleyKlein.IsGenOrthogonal.det_sq_eq_one`,
  `PaperLib.CayleyKlein.IsGenOrthogonal.inv`,
  `PaperLib.CayleyKlein.IsGenOrthogonal.ckDot_mulVec`,
  `PaperLib.CayleyKlein.IsGenOrthogonal.projMap_bijective`: group closure, determinant $\pm 1$,
  inversion, preservation of `ckDot`, and bijective projective actions.

## References

- F. Klein, *Ueber die sogenannte Nicht-Euklidische Geometrie*, Math. Ann. **4** (1871),
  573–625, doi:10.1007/bf02100583.
- H. Struve and R. Struve, *Non-euclidean geometries: the Cayley–Klein approach*, J. Geom. **98**
  (2010), 151–170, doi:10.1007/s00022-010-0053-z.
- I. M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer-Verlag, New
  York, 1979, doi:10.1007/978-1-4612-6135-3.
- B. Rosenfeld, *Geometry of Lie Groups*, Springer, Dordrecht, 1997,
  doi:10.1007/978-1-4757-5325-7.
- M. Berger, *Geometry I*, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-540-93815-6.
-/

public section

open scoped LinearAlgebra.Projectivization
open Matrix

namespace PaperLib.CayleyKlein

/-! ### 1. Curvature Specifications, Cumulative Weights, and Relative Weights -/

section WeightsExplicit

variable {n : ℕ} (k : Fin n → ℝ)

/-- A tuple $k : \mathrm{Fin}\, n \to \mathbb{R}$ is discrete when every $k_i \in \{-1, 0, 1\}$. -/
def IsDiscreteSpec : Prop := ∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1

lemma isDiscreteSpec_def : IsDiscreteSpec k ↔ ∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1 := Iff.rfl

@[grind =] theorem isDiscreteSpec_iff :
    IsDiscreteSpec k ↔ ∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1 := Iff.rfl

/-- Cumulative Cayley–Klein weight $\kappa_{0 m} = \prod_{p < m} k_p$. -/
def cumWeight (m : Fin (n + 1)) : ℝ := ∏ i ∈ Finset.univ.filter (fun p : Fin n ↦ p.val < m.val), k i

lemma cumWeight_def (m : Fin (n + 1)) :
    cumWeight k m = ∏ i ∈ Finset.univ.filter (fun p : Fin n ↦ p.val < m.val), k i := by rfl

/-- Relative Cayley–Klein weight $\kappa_{a b} = \prod_{a \le p < b} k_p$. -/
def relWeight (a b : Fin (n + 1)) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun p : Fin n ↦ a.val ≤ p.val ∧ p.val < b.val), k i

lemma relWeight_def (a b : Fin (n + 1)) : relWeight k a b =
    ∏ i ∈ Finset.univ.filter (fun p : Fin n ↦ a.val ≤ p.val ∧ p.val < b.val), k i := by rfl

@[simp, grind =] theorem cumWeight_zero : cumWeight k 0 = 1 := by
  rw [cumWeight_def]; convert Finset.prod_empty; ext p; simp

@[simp, grind =] theorem cumWeight_succ (i : Fin n) :
    cumWeight k i.succ = cumWeight k i.castSucc * k i := by
  rw [cumWeight_def, cumWeight_def]
  have hf : Finset.univ.filter (fun p : Fin n ↦ p.val < i.succ.val) =
      insert i (Finset.univ.filter (fun p : Fin n ↦ p.val < i.castSucc.val)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hf, Finset.prod_insert (by simp [Fin.val_castSucc]), mul_comm]

/-- When $b \le a$, the interval $[a, b)$ is empty and `relWeight k a b = 1`. -/
theorem relWeight_eq_one_of_le {a b : Fin (n + 1)} (hba : b ≤ a) : relWeight k a b = 1 := by
  rw [relWeight_def]; convert Finset.prod_empty; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have : b.val ≤ a.val := hba; omega

@[simp, grind =] theorem relWeight_self (a : Fin (n + 1)) : relWeight k a a = 1 :=
  relWeight_eq_one_of_le k le_rfl

@[simp, grind =] theorem relWeight_zero_left (m : Fin (n + 1)) : relWeight k 0 m = cumWeight k m :=
  by simp [relWeight_def, cumWeight_def]

/-- Stepping the upper index of `relWeight` from `i.castSucc` to `i.succ` when `a ≤ i.castSucc`. -/
theorem relWeight_succ_right {a : Fin (n + 1)} {i : Fin n} (hai : a ≤ i.castSucc) :
    relWeight k a i.succ = relWeight k a i.castSucc * k i := by
  rw [relWeight_def, relWeight_def]; have hai' : a.val ≤ i.val := hai
  have hf : Finset.univ.filter (fun p : Fin n ↦ a.val ≤ p.val ∧ p.val < i.succ.val) =
      insert i (Finset.univ.filter (fun p : Fin n ↦ a.val ≤ p.val ∧ p.val < i.castSucc.val)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hf, Finset.prod_insert (by simp [Fin.val_castSucc]), mul_comm]

@[simp, grind =] theorem relWeight_succ_self (i : Fin n) : relWeight k i.castSucc i.succ = k i := by
  rw [relWeight_succ_right k le_rfl, relWeight_self, one_mul]

/-- Multiplicative cocycle law $\kappa_{a b} \kappa_{b c} = \kappa_{a c}$ for $a \le b \le c$. -/
theorem relWeight_mul_relWeight {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    relWeight k a b * relWeight k b c = relWeight k a c := by
  rw [relWeight_def, relWeight_def, relWeight_def]
  have : a.val ≤ b.val := hab; have : b.val ≤ c.val := hbc
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n ↦ a.val ≤ p.val ∧ p.val < b.val))
      (Finset.univ.filter (fun p : Fin n ↦ b.val ≤ p.val ∧ p.val < c.val)) := by
    rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  rw [← Finset.prod_union hdisj]; congr 1; ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Factorization $\kappa_{0 b} = \kappa_{0 a} \kappa_{a b}$ of cumulative weights for $a \le b$. -/
theorem cumWeight_eq_mul_relWeight {a b : Fin (n + 1)} (hab : a ≤ b) :
    cumWeight k b = cumWeight k a * relWeight k a b := by
  rw [← relWeight_zero_left k b, ← relWeight_zero_left k a,
    relWeight_mul_relWeight k (Fin.zero_le a) hab]

/-- `relWeight k a b = 0` iff some parameter $k_p$ with $a \le p < b$ vanishes. -/
theorem relWeight_eq_zero_iff (a b : Fin (n + 1)) :
    relWeight k a b = 0 ↔ ∃ p : Fin n, a.val ≤ p.val ∧ p.val < b.val ∧ k p = 0 := by
  simp only [relWeight_def, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    and_assoc]

/-- `relWeight k a b ≠ 0` iff every parameter $k_p$ with $a \le p < b$ is nonzero. -/
theorem relWeight_ne_zero_iff (a b : Fin (n + 1)) :
    relWeight k a b ≠ 0 ↔ ∀ p : Fin n, a.val ≤ p.val → p.val < b.val → k p ≠ 0 := by
  rw [ne_eq, relWeight_eq_zero_iff]; push Not; rfl

end WeightsExplicit

section WeightsImplicit

variable {n : ℕ} {k : Fin n → ℝ}

/-- Every nonzero entry of a discrete Cayley–Klein specification has square $1$. -/
theorem sq_eq_one_of_ne_zero (hk : IsDiscreteSpec k) {i : Fin n} (hi : k i ≠ 0) : k i ^ 2 = 1 := by
  rcases hk i with h | h | h
  · rw [h]; norm_num
  · exact absurd h hi
  · rw [h]; norm_num

/-- Every entry of a discrete Cayley–Klein specification belongs to $\{-1, 0, 1\}$. -/
theorem mem_set_of_isDiscreteSpec (hk : IsDiscreteSpec k) (i : Fin n) :
    k i ∈ ({-1, 0, 1} : Set ℝ) := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hk i

/-- Under non-vanishing curvature parameters, every relative weight is nonzero. -/
theorem relWeight_ne_zero_of_forall_ne_zero (hk : ∀ p, k p ≠ 0) (a b : Fin (n + 1)) :
    relWeight k a b ≠ 0 := (relWeight_ne_zero_iff k a b).mpr fun p _ _ ↦ hk p

/-- Under non-vanishing curvature parameters, every cumulative weight is nonzero. -/
theorem cumWeight_ne_zero_of_forall_ne_zero (hk : ∀ p, k p ≠ 0) (m : Fin (n + 1)) :
    cumWeight k m ≠ 0 := relWeight_zero_left k m ▸ relWeight_ne_zero_of_forall_ne_zero hk 0 m

private lemma prod_mem_neg_one_zero_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i = -1 ∨ f i = 0 ∨ f i = 1) :
    (∏ i ∈ s, f i) = -1 ∨ (∏ i ∈ s, f i) = 0 ∨ (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with h1 | h1 | h1 <;>
      rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with h2 | h2 | h2 <;>
      rw [h1, h2] <;> norm_num

/-- Discrete specifications preserve the value set $\{-1, 0, 1\}$ under `relWeight`. -/
theorem IsDiscreteSpec.relWeight_dichotomy (hk : IsDiscreteSpec k) (a b : Fin (n + 1)) :
    relWeight k a b = -1 ∨ relWeight k a b = 0 ∨ relWeight k a b = 1 :=
  prod_mem_neg_one_zero_one _ _ fun i _ ↦ hk i

/-- Discrete specifications preserve the value set $\{-1, 0, 1\}$ under `cumWeight`. -/
theorem IsDiscreteSpec.cumWeight_dichotomy (hk : IsDiscreteSpec k) (m : Fin (n + 1)) :
    cumWeight k m = -1 ∨ cumWeight k m = 0 ∨ cumWeight k m = 1 :=
  relWeight_zero_left k m ▸ hk.relWeight_dichotomy 0 m

/-- Every nonzero relative weight of a discrete specification has square $1$. -/
theorem IsDiscreteSpec.relWeight_sq_eq_one (hk : IsDiscreteSpec k) {a b : Fin (n + 1)}
    (h : relWeight k a b ≠ 0) : relWeight k a b ^ 2 = 1 := by
  rcases hk.relWeight_dichotomy a b with h' | h' | h'
  · rw [h']; norm_num
  · exact absurd h' h
  · rw [h']; norm_num

/-- Every nonzero cumulative weight of a discrete specification has square $1$. -/
theorem IsDiscreteSpec.cumWeight_sq_eq_one (hk : IsDiscreteSpec k) {m : Fin (n + 1)}
    (h : cumWeight k m ≠ 0) : cumWeight k m ^ 2 = 1 := by
  rw [← relWeight_zero_left] at h ⊢; exact hk.relWeight_sq_eq_one h

end WeightsImplicit

/-! ### 2. Cayley–Klein Bilinear/Quadratic Form and Lagrange–Binet–Cauchy Identity -/

section BilinearAndQuadratic

variable {n : ℕ} (k : Fin n → ℝ)

/-- Cayley–Klein symmetric scalar pairing $\langle x, y \rangle_k = \sum_i \kappa_{0 i} x_i y_i$. -/
def ckDot (x y : Fin (n + 1) → ℝ) : ℝ := ∑ i : Fin (n + 1), cumWeight k i * x i * y i

lemma ckDot_def (x y : Fin (n + 1) → ℝ) :
    ckDot k x y = ∑ i : Fin (n + 1), cumWeight k i * x i * y i := by rfl

/-- Symmetry of the Cayley–Klein scalar pairing. -/
theorem ckDot_comm (x y : Fin (n + 1) → ℝ) : ckDot k x y = ckDot k y x := by
  simp only [ckDot_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem ckDot_add_left (x₁ x₂ y : Fin (n + 1) → ℝ) :
    ckDot k (x₁ + x₂) y = ckDot k x₁ y + ckDot k x₂ y := by
  simp only [ckDot_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem ckDot_add_right (x y₁ y₂ : Fin (n + 1) → ℝ) :
    ckDot k x (y₁ + y₂) = ckDot k x y₁ + ckDot k x y₂ := by
  rw [ckDot_comm, ckDot_add_left, ckDot_comm k y₁, ckDot_comm k y₂]

@[simp, grind =] theorem ckDot_smul_left (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    ckDot k (c • x) y = c * ckDot k x y := by
  simp only [ckDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem ckDot_smul_right (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    ckDot k x (c • y) = c * ckDot k x y := by rw [ckDot_comm, ckDot_smul_left, ckDot_comm]

@[simp, grind =] theorem ckDot_zero_left (y : Fin (n + 1) → ℝ) : ckDot k 0 y = 0 := by
  simp [ckDot_def]

@[simp, grind =] theorem ckDot_zero_right (x : Fin (n + 1) → ℝ) : ckDot k x 0 = 0 := by
  simp [ckDot_def]

@[simp, grind =] theorem ckDot_neg_left (x y : Fin (n + 1) → ℝ) :
    ckDot k (-x) y = -ckDot k x y := by simpa using ckDot_smul_left k (-1) x y

@[simp, grind =] theorem ckDot_neg_right (x y : Fin (n + 1) → ℝ) :
    ckDot k x (-y) = -ckDot k x y := by simpa using ckDot_smul_right k (-1) x y

@[simp, grind =] theorem ckDot_sub_left (x₁ x₂ y : Fin (n + 1) → ℝ) :
    ckDot k (x₁ - x₂) y = ckDot k x₁ y - ckDot k x₂ y := by
  rw [sub_eq_add_neg, ckDot_add_left, ckDot_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem ckDot_sub_right (x y₁ y₂ : Fin (n + 1) → ℝ) :
    ckDot k x (y₁ - y₂) = ckDot k x y₁ - ckDot k x y₂ := by
  rw [sub_eq_add_neg, ckDot_add_right, ckDot_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem ckDot_single_single (i j : Fin (n + 1)) (a b : ℝ) :
    ckDot k (Pi.single i a) (Pi.single j b) = if i = j then cumWeight k i * a * b else 0 := by
  rw [ckDot_def, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Bundled symmetric $\mathbb{R}$-bilinear form associated to `ckDot k`. -/
def ckBilin : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ) :=
  LinearMap.mk₂ ℝ (ckDot k) (ckDot_add_left k) (ckDot_smul_left k)
    (ckDot_add_right k) (ckDot_smul_right k)

@[simp, grind =] theorem ckBilin_apply (x y : Fin (n + 1) → ℝ) :
    ckBilin k x y = ckDot k x y := by rfl

/-- Symmetry of `ckBilin k`. -/
theorem isSymm_ckBilin : (ckBilin k).IsSymm := ⟨ckDot_comm k⟩

/-- Bundled Cayley–Klein quadratic form $Q_k(x) = \langle x, x \rangle_k$. -/
def ckQuad : QuadraticForm ℝ (Fin (n + 1) → ℝ) := (ckBilin k).toQuadraticMap

lemma ckQuad_def : ckQuad k = (ckBilin k).toQuadraticMap := by rfl

@[simp, grind =] theorem ckQuad_apply (x : Fin (n + 1) → ℝ) : ckQuad k x = ckDot k x x := by rfl

/-- The polar bilinear pairing of `ckQuad k` equals $2 \langle x, y \rangle_k$. -/
theorem polar_ckQuad (x y : Fin (n + 1) → ℝ) :
    QuadraticMap.polar (ckQuad k) x y = 2 * ckDot k x y := by
  rw [ckQuad_def, LinearMap.BilinMap.polar_toQuadraticMap, ckBilin_apply, ckBilin_apply,
    ckDot_comm k y x, two_mul]

private lemma lagrange_sum_eq {ι : Type*} [Fintype ι] [LinearOrder ι] (w x y : ι → ℝ) :
    (∑ i, w i * x i * x i) * (∑ j, w j * y j * y j) - (∑ i, w i * x i * y i) ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), w i * w j * (x i * y j - x j * y i) ^ 2 := by
  set S := ∑ i, ∑ j, w i * w j * (x i * y j - x j * y i) ^ 2
  have h1 : S = 2 * ((∑ i, w i * x i * x i) * (∑ j, w j * y j * y j) -
      (∑ i, w i * x i * y i) ^ 2) := by
    calc S = (∑ i, ∑ j, (w i * x i * x i) * (w j * y j * y j)) +
          (∑ i, ∑ j, (w i * y i * y i) * (w j * x j * x j)) -
          2 * (∑ i, ∑ j, (w i * x i * y i) * (w j * x j * y j)) := by
          simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hsplit (i : ι) : (∑ j, w i * w j * (x i * y j - x j * y i) ^ 2) =
      (∑ j ∈ Finset.univ.filter (i < ·), w i * w j * (x i * y j - x j * y i) ^ 2) +
      (∑ j ∈ Finset.univ.filter (· < i), w i * w j * (x i * y j - x j * y i) ^ 2) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hj
    obtain rfl := le_antisymm hj.2 hj.1; ring
  have hswap : (∑ i, ∑ j ∈ Finset.univ.filter (· < i), w i * w j * (x i * y j - x j * y i) ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), w i * w j * (x i * y j - x j * y i) ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> [ring; rfl]
  have h2 : S = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      w i * w j * (x i * y j - x j * y i) ^ 2 := by
    simp_rw [S, hsplit, Finset.sum_add_distrib]; rw [hswap, two_mul]
  linarith

/-- **Weighted Lagrange–Binet–Cauchy identity** for `ckDot k`. -/
theorem ckDot_mul_ckDot_sub_sq (x y : Fin (n + 1) → ℝ) :
    ckDot k x x * ckDot k y y - ckDot k x y ^ 2 =
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        cumWeight k i * cumWeight k j * (x i * y j - x j * y i) ^ 2 :=
  lagrange_sum_eq (cumWeight k) x y

end BilinearAndQuadratic

/-! ### 3. Projective Model Space `ckSpace`, Polar Orthogonality, and Subspace Inclusion -/

section ProjectiveSpace

variable {n : ℕ}

/-- Cayley–Klein projective model space $\{[u] \in \mathbb{P}_{\mathbb{R}}(\mathbb{R}^{n+1}) \mid
\langle u, u \rangle_k = 1\}$. -/
def ckSpace (k : Fin n → ℝ) : Set (ℙ ℝ (Fin (n + 1) → ℝ)) :=
  {P | ∃ u : Fin (n + 1) → ℝ, ∃ hu : u ≠ 0, Projectivization.mk ℝ u hu = P ∧ ckDot k u u = 1}

lemma ckSpace_def (k : Fin n → ℝ) : ckSpace k = {P | ∃ u : Fin (n + 1) → ℝ, ∃ hu : u ≠ 0,
    Projectivization.mk ℝ u hu = P ∧ ckDot k u u = 1} := by rfl

/-- A projective point `[v]` belongs to `ckSpace k` iff $\langle v, v \rangle_k > 0$. -/
@[simp, grind =] theorem mk_mem_ckSpace_iff {k : Fin n → ℝ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ ckSpace k ↔ 0 < ckDot k v v := by
  constructor
  · rintro ⟨u, _, hmk, hu1⟩; rw [Projectivization.mk_eq_mk_iff] at hmk; rcases hmk with ⟨a, rfl⟩
    change ckDot k ((a : ℝ) • v) ((a : ℝ) • v) = 1 at hu1
    rw [ckDot_smul_left, ckDot_smul_right, ← mul_assoc, ← sq] at hu1
    nlinarith [sq_pos_of_ne_zero a.ne_zero]
  · intro hpos; set r := Real.sqrt (ckDot k v v)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hrr : r * r = ckDot k v v := Real.mul_self_sqrt hpos.le
    have hrinv : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
    refine ⟨r⁻¹ • v, smul_ne_zero hrinv hv, ?_, ?_⟩
    · rw [Projectivization.mk_eq_mk_iff]; exact ⟨Units.mk0 r⁻¹ hrinv, rfl⟩
    · rw [ckDot_smul_left, ckDot_smul_right, ← hrr, ← mul_assoc r⁻¹ r r,
        inv_mul_cancel₀ hr.ne', one_mul, inv_mul_cancel₀ hr.ne']

/-- Membership in `ckSpace k` in terms of positivity of `P.rep`. -/
theorem mem_ckSpace_iff_pos_rep {k : Fin n → ℝ} {P : ℙ ℝ (Fin (n + 1) → ℝ)} :
    P ∈ ckSpace k ↔ 0 < ckDot k P.rep P.rep := by
  conv_lhs => rw [← P.mk_rep]
  exact mk_mem_ckSpace_iff P.rep_ne_zero

/-- Normalized unit representatives of the same point in `ckSpace k` agree up to $\pm 1$. -/
theorem eq_or_eq_neg_of_ckDot_eq_one_of_mk_eq_mk {k : Fin n → ℝ} {u v : Fin (n + 1) → ℝ}
    {hu : u ≠ 0} {hv : v ≠ 0} (hu1 : ckDot k u u = 1) (hv1 : ckDot k v v = 1)
    (hmk : Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv) : u = v ∨ u = -v := by
  rw [Projectivization.mk_eq_mk_iff'] at hmk; rcases hmk with ⟨a, rfl⟩
  rw [ckDot_smul_left, ckDot_smul_right, hv1, mul_one, ← sq, sq_eq_one_iff] at hu1
  rcases hu1 with rfl | rfl
  · exact Or.inl (one_smul ℝ v)
  · exact Or.inr (neg_one_smul ℝ v)

/-- Canonical Cayley–Klein origin $[e_0] = [1 : 0 : \dots : 0]$. -/
noncomputable def ckOrigin : ℙ ℝ (Fin (n + 1) → ℝ) :=
  Projectivization.mk ℝ (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ)
    (fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h 0))

lemma ckOrigin_def : (ckOrigin : ℙ ℝ (Fin (n + 1) → ℝ)) =
    Projectivization.mk ℝ (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ)
      (fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h 0)) := by rfl

@[simp] theorem ckOrigin_mem_ckSpace (k : Fin n → ℝ) : ckOrigin ∈ ckSpace k := by
  rw [ckOrigin_def, mk_mem_ckSpace_iff]; simp

/-- For every curvature specification `k`, `ckSpace k` is nonempty. -/
theorem ckSpace_nonempty (k : Fin n → ℝ) : (ckSpace k).Nonempty :=
  ⟨ckOrigin, ckOrigin_mem_ckSpace k⟩

/-- Polar orthogonality of projective points $P, Q$ with respect to `ckDot k`. -/
def AreCKOrthogonal (k : Fin n → ℝ) (P Q : ℙ ℝ (Fin (n + 1) → ℝ)) : Prop :=
  ckDot k P.rep Q.rep = 0

lemma areCKOrthogonal_def (k : Fin n → ℝ) (P Q : ℙ ℝ (Fin (n + 1) → ℝ)) :
    AreCKOrthogonal k P Q ↔ ckDot k P.rep Q.rep = 0 := Iff.rfl

/-- Representative-independence of `AreCKOrthogonal`. -/
@[simp, grind =] theorem areCKOrthogonal_mk_iff (k : Fin n → ℝ) {u v : Fin (n + 1) → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    AreCKOrthogonal k (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) ↔
      ckDot k u v = 0 := by
  rw [areCKOrthogonal_def]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, ckDot_smul_left, ckDot_smul_right]
  simp [Units.ne_zero]

/-- Symmetry of Cayley–Klein polar orthogonality. -/
theorem AreCKOrthogonal.symm {k : Fin n → ℝ} {P Q : ℙ ℝ (Fin (n + 1) → ℝ)}
    (h : AreCKOrthogonal k P Q) : AreCKOrthogonal k Q P := by rwa [areCKOrthogonal_def, ckDot_comm]

/-- Symmetry equivalence for `AreCKOrthogonal`. -/
theorem areCKOrthogonal_comm (k : Fin n → ℝ) (P Q : ℙ ℝ (Fin (n + 1) → ℝ)) :
    AreCKOrthogonal k P Q ↔ AreCKOrthogonal k Q P := ⟨AreCKOrthogonal.symm, AreCKOrthogonal.symm⟩

/-- No point of `ckSpace k` is polar-orthogonal to itself. -/
theorem not_areCKOrthogonal_self_of_mem_ckSpace {k : Fin n → ℝ} {P : ℙ ℝ (Fin (n + 1) → ℝ)}
    (hP : P ∈ ckSpace k) : ¬ AreCKOrthogonal k P P := (mem_ckSpace_iff_pos_rep.mp hP).ne'

end ProjectiveSpace

section SubspaceInclusion

variable {m n : ℕ}

/-- Prefix specification $k|_{[0, m)} : \mathrm{Fin}\, m \to \mathbb{R}$ for $m \le n$. -/
def prefixSpec (hmn : m ≤ n) (k : Fin n → ℝ) : Fin m → ℝ := fun i ↦ k (Fin.castLE hmn i)

lemma prefixSpec_def (hmn : m ≤ n) (k : Fin n → ℝ) :
    prefixSpec hmn k = fun i ↦ k (Fin.castLE hmn i) := by rfl

@[grind =] theorem prefixSpec_apply (hmn : m ≤ n) (k : Fin n → ℝ) (i : Fin m) :
    prefixSpec hmn k i = k (Fin.castLE hmn i) := by rfl

/-- Prefix restriction preserves discrete specifications. -/
theorem IsDiscreteSpec.prefixSpec (hmn : m ≤ n) {k : Fin n → ℝ} (hk : IsDiscreteSpec k) :
    IsDiscreteSpec (PaperLib.CayleyKlein.prefixSpec hmn k) := fun i ↦ hk (Fin.castLE hmn i)

@[simp, grind =] theorem cumWeight_prefixSpec (hmn : m ≤ n) (k : Fin n → ℝ) (i : Fin (m + 1)) :
    cumWeight (prefixSpec hmn k) i = cumWeight k (Fin.castLE (Nat.add_le_add_right hmn 1) i) := by
  rw [cumWeight_def, cumWeight_def]
  refine Finset.prod_bij (fun p _ ↦ Fin.castLE hmn p)
    (fun p hp ↦ by simpa [Fin.val_castLE] using hp)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hq
  exact ⟨⟨q.val, lt_of_lt_of_le hq (Nat.lt_succ_iff.mp i.isLt)⟩, by simp [hq], rfl⟩

/-- Zero-padding $\mathbb{R}$-linear injection $(\mathrm{Fin}\,(m + 1) \to \mathbb{R})
\to_{\mathbb{R}} (\mathrm{Fin}\,(n + 1) \to \mathbb{R})$ for $m \le n$. -/
def subspaceIncl (hmn : m ≤ n) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := ∑ i : Fin (m + 1), Pi.single (Fin.castLE (Nat.add_le_add_right hmn 1) i) (x i)
  map_add' x y := by
    ext j; simp only [Finset.sum_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : j = Fin.castLE (Nat.add_le_add_right hmn 1) i <;> simp [h]
  map_smul' c x := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : j = Fin.castLE (Nat.add_le_add_right hmn 1) i <;> simp [h]

lemma subspaceIncl_def (hmn : m ≤ n) (x : Fin (m + 1) → ℝ) : subspaceIncl hmn x =
    ∑ i : Fin (m + 1), Pi.single (Fin.castLE (Nat.add_le_add_right hmn 1) i) (x i) := by rfl

@[simp, grind =] theorem subspaceIncl_apply_castLE (hmn : m ≤ n) (x : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    subspaceIncl hmn x (Fin.castLE (Nat.add_le_add_right hmn 1) i) = x i := by
  rw [subspaceIncl_def, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [Pi.single_eq_of_ne ((Fin.castLE_injective (Nat.add_le_add_right hmn 1)).ne hbi.symm)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp, grind =] theorem subspaceIncl_apply_of_gt (hmn : m ≤ n) (x : Fin (m + 1) → ℝ)
    {j : Fin (n + 1)} (hj : m < j.val) : subspaceIncl hmn x j = 0 := by
  rw [subspaceIncl_def, Finset.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : j ≠ Fin.castLE (Nat.add_le_add_right hmn 1) i := fun h ↦ by
    have hval := congrArg Fin.val h; simp only [Fin.val_castLE] at hval; omega
  simp [Pi.single_eq_of_ne hne]

/-- Injectivity of `subspaceIncl hmn`. -/
theorem subspaceIncl_injective (hmn : m ≤ n) : Function.Injective (subspaceIncl hmn) := by
  intro x y hxy; ext i
  simpa only [subspaceIncl_apply_castLE] using
    congrFun hxy (Fin.castLE (Nat.add_le_add_right hmn 1) i)

/-- `subspaceIncl hmn` intertwines `ckDot (prefixSpec hmn k)` with `ckDot k`. -/
@[simp, grind =] theorem ckDot_subspaceIncl (hmn : m ≤ n) (k : Fin n → ℝ)
    (x y : Fin (m + 1) → ℝ) :
    ckDot k (subspaceIncl hmn x) (subspaceIncl hmn y) = ckDot (prefixSpec hmn k) x y := by
  have hcast := Nat.add_le_add_right hmn 1
  rw [ckDot_def, ckDot_def, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.image (Fin.castLE hcast)))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hcast h]; simp
  · intro j _ hj
    have hgt : m < j.val := by
      by_contra hle; exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
    simp [subspaceIncl_apply_of_gt hmn x hgt]

/-- Induced projective subspace embedding for $m \le n$. -/
noncomputable def projSubspaceIncl (hmn : m ≤ n) :
    ℙ ℝ (Fin (m + 1) → ℝ) → ℙ ℝ (Fin (n + 1) → ℝ) :=
  Projectivization.map (subspaceIncl hmn) (subspaceIncl_injective hmn)

lemma projSubspaceIncl_def (hmn : m ≤ n) : projSubspaceIncl hmn =
    Projectivization.map (subspaceIncl hmn) (subspaceIncl_injective hmn) := by rfl

@[simp, grind =] theorem projSubspaceIncl_mk (hmn : m ≤ n) {v : Fin (m + 1) → ℝ} (hv : v ≠ 0) :
    projSubspaceIncl hmn (Projectivization.mk ℝ v hv) = Projectivization.mk ℝ (subspaceIncl hmn v)
      (map_zero (subspaceIncl hmn) ▸ (subspaceIncl_injective hmn).ne hv) := by rfl

/-- Injectivity of `projSubspaceIncl hmn`. -/
theorem projSubspaceIncl_injective (hmn : m ≤ n) : Function.Injective (projSubspaceIncl hmn) :=
  Projectivization.map_injective (subspaceIncl hmn) (subspaceIncl_injective hmn)

/-- `projSubspaceIncl hmn` pulls back `ckSpace k` sharply to `ckSpace (prefixSpec hmn k)`. -/
@[simp, grind =] theorem mem_ckSpace_projSubspaceIncl_iff (hmn : m ≤ n) (k : Fin n → ℝ)
    (P : ℙ ℝ (Fin (m + 1) → ℝ)) :
    projSubspaceIncl hmn P ∈ ckSpace k ↔ P ∈ ckSpace (prefixSpec hmn k) := by
  induction P using Projectivization.ind with | h v hv => simp

/-- `projSubspaceIncl hmn` maps `ckSpace (prefixSpec hmn k)` into `ckSpace k`. -/
theorem mapsTo_projSubspaceIncl_ckSpace (hmn : m ≤ n) (k : Fin n → ℝ) :
    Set.MapsTo (projSubspaceIncl hmn) (ckSpace (prefixSpec hmn k)) (ckSpace k) :=
  fun _ hP ↦ (mem_ckSpace_projSubspaceIncl_iff hmn k _).mpr hP

/-- `projSubspaceIncl hmn` preserves and reflects `AreCKOrthogonal`. -/
@[simp, grind =] theorem areCKOrthogonal_projSubspaceIncl_iff (hmn : m ≤ n) (k : Fin n → ℝ)
    (P Q : ℙ ℝ (Fin (m + 1) → ℝ)) :
    AreCKOrthogonal k (projSubspaceIncl hmn P) (projSubspaceIncl hmn Q) ↔
      AreCKOrthogonal (prefixSpec hmn k) P Q := by
  induction P using Projectivization.ind with | h u hu =>
    induction Q using Projectivization.ind with | h v hv => simp

@[simp] theorem projSubspaceIncl_ckOrigin (hmn : m ≤ n) :
    projSubspaceIncl hmn ckOrigin = ckOrigin := by
  rw [ckOrigin_def, ckOrigin_def, projSubspaceIncl_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨1, ?_⟩; rw [one_smul, subspaceIncl_def, Finset.sum_eq_single 0]
  · rfl
  · intro i _ hi0; simp [Pi.single_eq_of_ne hi0]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

end SubspaceInclusion

/-! ### 4. Nondegenerate Block Partition and Flag-Compatible Generalized Orthogonal Group -/

section BlocksExplicit

variable {n : ℕ} (k : Fin n → ℝ)

/-- Left endpoint $\min \{a \le j \mid \kappa_{a j} \ne 0\}$ of the nondegenerate block of $j$. -/
noncomputable def blockStart (j : Fin (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter (fun a : Fin (n + 1) ↦ a ≤ j ∧ relWeight k a j ≠ 0)).min' ⟨j, by simp⟩

lemma blockStart_def (j : Fin (n + 1)) : blockStart k j =
    (Finset.univ.filter (fun a : Fin (n + 1) ↦ a ≤ j ∧ relWeight k a j ≠ 0)).min'
      ⟨j, by simp⟩ := by rfl

/-- Right endpoint $\max \{b \ge i \mid \kappa_{i b} \ne 0\}$ of the nondegenerate block of $i$. -/
noncomputable def blockEnd (i : Fin (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter (fun b : Fin (n + 1) ↦ i ≤ b ∧ relWeight k i b ≠ 0)).max' ⟨i, by simp⟩

lemma blockEnd_def (i : Fin (n + 1)) : blockEnd k i =
    (Finset.univ.filter (fun b : Fin (n + 1) ↦ i ≤ b ∧ relWeight k i b ≠ 0)).max'
      ⟨i, by simp⟩ := by rfl

/-- `blockStart k j` never exceeds `j`. -/
theorem blockStart_le (j : Fin (n + 1)) : blockStart k j ≤ j :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun a : Fin (n + 1) ↦ a ≤ j ∧ relWeight k a j ≠ 0)) ⟨j, by simp⟩)).2.1

/-- The relative weight from `blockStart k j` to `j` is nonzero. -/
theorem relWeight_blockStart_ne_zero (j : Fin (n + 1)) : relWeight k (blockStart k j) j ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun a : Fin (n + 1) ↦ a ≤ j ∧ relWeight k a j ≠ 0)) ⟨j, by simp⟩)).2.2

/-- `blockEnd k i` is always at least `i`. -/
theorem le_blockEnd (i : Fin (n + 1)) : i ≤ blockEnd k i :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter (fun b : Fin (n + 1) ↦ i ≤ b ∧ relWeight k i b ≠ 0)) ⟨i, by simp⟩)).2.1

/-- The relative weight from `i` to `blockEnd k i` is nonzero. -/
theorem relWeight_blockEnd_ne_zero (i : Fin (n + 1)) : relWeight k i (blockEnd k i) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter (fun b : Fin (n + 1) ↦ i ≤ b ∧ relWeight k i b ≠ 0)) ⟨i, by simp⟩)).2.2

/-- For $a \le j$, `blockStart k j ≤ a` iff $\kappa_{a j} \ne 0$. -/
theorem blockStart_le_iff {a j : Fin (n + 1)} (haj : a ≤ j) :
    blockStart k j ≤ a ↔ relWeight k a j ≠ 0 := by
  refine ⟨fun hle hzero ↦ ?_, fun hne ↦ Finset.min'_le _ a (by simp [haj, hne])⟩
  have hmul := relWeight_mul_relWeight k hle haj
  rw [hzero, mul_zero] at hmul; exact relWeight_blockStart_ne_zero k j hmul.symm

/-- For $i \le b$, `b ≤ blockEnd k i` iff $\kappa_{i b} \ne 0$. -/
theorem le_blockEnd_iff {i b : Fin (n + 1)} (hib : i ≤ b) :
    b ≤ blockEnd k i ↔ relWeight k i b ≠ 0 := by
  refine ⟨fun hle hzero ↦ ?_, fun hne ↦ Finset.le_max' _ b (by simp [hib, hne])⟩
  have hmul := relWeight_mul_relWeight k hib hle
  rw [hzero, zero_mul] at hmul; exact relWeight_blockEnd_ne_zero k i hmul.symm

/-- Monotonicity of `blockStart k`. -/
theorem blockStart_mono : Monotone (blockStart k) := by
  intro a b hab; by_cases h : blockStart k b ≤ a
  · refine (blockStart_le_iff k h).mpr fun hz ↦ ?_
    have hmul := relWeight_mul_relWeight k h hab
    rw [hz, zero_mul] at hmul; exact relWeight_blockStart_ne_zero k b hmul.symm
  · exact le_of_lt (lt_of_le_of_lt (blockStart_le k a) (not_le.mp h))

/-- Monotonicity of `blockEnd k`. -/
theorem blockEnd_mono : Monotone (blockEnd k) := by
  intro a b hab; by_cases h : b ≤ blockEnd k a
  · refine (le_blockEnd_iff k h).mpr fun hz ↦ ?_
    have hmul := relWeight_mul_relWeight k hab h
    rw [hz, mul_zero] at hmul; exact relWeight_blockEnd_ne_zero k a hmul.symm
  · exact le_of_lt (lt_of_lt_of_le (not_le.mp h) (le_blockEnd k b))

/-- Ordered indices $a \le b$ share the same `blockStart` iff $\kappa_{a b} \ne 0$. -/
theorem blockStart_eq_iff_relWeight_ne_zero {a b : Fin (n + 1)} (hab : a ≤ b) :
    blockStart k a = blockStart k b ↔ relWeight k a b ≠ 0 := by
  refine ⟨fun heq ↦ (blockStart_le_iff k hab).mp (heq ▸ blockStart_le k a), fun hne ↦ ?_⟩
  refine le_antisymm (blockStart_mono k hab)
    ((blockStart_le_iff k (le_trans (blockStart_le k a) hab)).mpr ?_)
  rw [← relWeight_mul_relWeight k (blockStart_le k a) hab]
  exact mul_ne_zero (relWeight_blockStart_ne_zero k a) hne

/-- Ordered indices $a \le b$ share the same `blockEnd` iff $\kappa_{a b} \ne 0$. -/
theorem blockEnd_eq_iff_relWeight_ne_zero {a b : Fin (n + 1)} (hab : a ≤ b) :
    blockEnd k a = blockEnd k b ↔ relWeight k a b ≠ 0 := by
  refine ⟨fun heq ↦ (le_blockEnd_iff k hab).mp (heq ▸ le_blockEnd k b), fun hne ↦ ?_⟩
  refine le_antisymm (blockEnd_mono k hab)
    ((le_blockEnd_iff k (le_trans hab (le_blockEnd k b))).mpr ?_)
  rw [← relWeight_mul_relWeight k hab (le_blockEnd k b)]
  exact mul_ne_zero hne (relWeight_blockEnd_ne_zero k b)

/-- Two indices share the same `blockStart` iff they share the same `blockEnd`. -/
theorem blockStart_eq_iff_blockEnd_eq (a b : Fin (n + 1)) :
    blockStart k a = blockStart k b ↔ blockEnd k a = blockEnd k b := by
  rcases le_total a b with hab | hba
  · rw [blockStart_eq_iff_relWeight_ne_zero k hab, blockEnd_eq_iff_relWeight_ne_zero k hab]
  · rw [eq_comm (a := blockStart k a), eq_comm (a := blockEnd k a),
      blockStart_eq_iff_relWeight_ne_zero k hba, blockEnd_eq_iff_relWeight_ne_zero k hba]

@[simp, grind =] theorem blockStart_blockStart (j : Fin (n + 1)) :
    blockStart k (blockStart k j) = blockStart k j :=
  (blockStart_eq_iff_relWeight_ne_zero k (blockStart_le k j)).mpr (relWeight_blockStart_ne_zero k j)

@[simp, grind =] theorem blockEnd_blockEnd (i : Fin (n + 1)) :
    blockEnd k (blockEnd k i) = blockEnd k i :=
  ((blockEnd_eq_iff_relWeight_ne_zero k (le_blockEnd k i)).mpr
    (relWeight_blockEnd_ne_zero k i)).symm

@[simp, grind =] theorem blockStart_blockEnd (i : Fin (n + 1)) :
    blockStart k (blockEnd k i) = blockStart k i :=
  ((blockStart_eq_iff_relWeight_ne_zero k (le_blockEnd k i)).mpr
    (relWeight_blockEnd_ne_zero k i)).symm

@[simp, grind =] theorem blockEnd_blockStart (j : Fin (n + 1)) :
    blockEnd k (blockStart k j) = blockEnd k j :=
  (blockEnd_eq_iff_relWeight_ne_zero k (blockStart_le k j)).mpr (relWeight_blockStart_ne_zero k j)

/-- `blockStart k y = blockStart k x` iff `blockStart k x ≤ y ≤ blockEnd k x`. -/
theorem blockStart_eq_iff_mem_interval (x y : Fin (n + 1)) :
    blockStart k y = blockStart k x ↔ blockStart k x ≤ y ∧ y ≤ blockEnd k x := by
  refine ⟨fun h ↦ ⟨h ▸ blockStart_le k y,
    ((blockStart_eq_iff_blockEnd_eq k y x).mp h) ▸ le_blockEnd k y⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact le_antisymm (blockStart_blockEnd k x ▸ blockStart_mono k h₂)
    (blockStart_blockStart k x ▸ blockStart_mono k h₁)

/-- The cumulative weight $\kappa_{0 i}$ is nonzero iff `blockStart k i = 0`. -/
theorem cumWeight_ne_zero_iff_blockStart_eq_zero (i : Fin (n + 1)) :
    cumWeight k i ≠ 0 ↔ blockStart k i = 0 := by
  rw [← relWeight_zero_left, ← blockStart_le_iff k (Fin.zero_le i)]
  exact ⟨fun h ↦ le_antisymm h (Fin.zero_le _), fun h ↦ h.le⟩

private lemma blockStart_lt_blockStart_iff (i j : Fin (n + 1)) :
    blockStart k i < blockStart k j ↔ i < j ∧ relWeight k i j = 0 := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hij, hz⟩ ↦ lt_of_le_of_ne (blockStart_mono k hij.le) fun heq ↦
    ((blockStart_eq_iff_relWeight_ne_zero k hij.le).mp heq) hz⟩
  have hij : i < j := by
    by_contra hji; exact not_le_of_gt hlt (blockStart_mono k (not_lt.mp hji))
  refine ⟨hij, ?_⟩; by_contra hne
  exact hlt.ne ((blockStart_eq_iff_relWeight_ne_zero k hij.le).mpr hne)

/-- Flag-invariance of $M$: whenever $i < j$ and $\kappa_{i j} = 0$, $M_{i j} = 0$. -/
def IsFlagInvariant (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∀ i j : Fin (n + 1), i < j → relWeight k i j = 0 → M i j = 0

lemma isFlagInvariant_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsFlagInvariant k M ↔ ∀ i j : Fin (n + 1), i < j → relWeight k i j = 0 → M i j = 0 := Iff.rfl

/-- `IsFlagInvariant k M` holds iff $M_{i j} = 0$ whenever `blockStart k i < blockStart k j`. -/
theorem isFlagInvariant_iff_blockStart (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsFlagInvariant k M ↔ ∀ i j : Fin (n + 1), blockStart k i < blockStart k j → M i j = 0 := by
  simp only [isFlagInvariant_def, ← and_imp, ← blockStart_lt_blockStart_iff]

@[simp] theorem isFlagInvariant_one :
    IsFlagInvariant k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  fun _ _ hij _ ↦ Matrix.one_apply_ne hij.ne

/-- Upper (column) flag-compatible Cayley–Klein orthogonality. -/
def IsUpperOrthogonal (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  IsFlagInvariant k M ∧ ∀ j₁ j₂ : Fin (n + 1), j₁ ≤ j₂ →
    (1 / relWeight k (blockStart k j₁) j₁) *
      (∑ i ∈ Finset.univ.filter (fun i ↦ blockStart k j₁ ≤ i),
        relWeight k (blockStart k j₁) i * M i j₁ * M i j₂) = if j₁ = j₂ then 1 else 0

lemma isUpperOrthogonal_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsUpperOrthogonal k M ↔ IsFlagInvariant k M ∧ ∀ j₁ j₂ : Fin (n + 1), j₁ ≤ j₂ →
      (1 / relWeight k (blockStart k j₁) j₁) *
        (∑ i ∈ Finset.univ.filter (fun i ↦ blockStart k j₁ ≤ i),
          relWeight k (blockStart k j₁) i * M i j₁ * M i j₂) = if j₁ = j₂ then 1 else 0 := Iff.rfl

/-- Lower (row) flag-compatible Cayley–Klein orthogonality. -/
def IsLowerOrthogonal (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  IsFlagInvariant k M ∧ ∀ i₁ i₂ : Fin (n + 1), i₁ ≤ i₂ →
    relWeight k (blockStart k i₂) i₂ *
      (∑ j ∈ Finset.univ.filter (fun j ↦ blockStart k i₂ ≤ j ∧ j ≤ blockEnd k i₂),
        M i₁ j * M i₂ j / relWeight k (blockStart k i₂) j) = if i₁ = i₂ then 1 else 0

lemma isLowerOrthogonal_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLowerOrthogonal k M ↔ IsFlagInvariant k M ∧ ∀ i₁ i₂ : Fin (n + 1), i₁ ≤ i₂ →
      relWeight k (blockStart k i₂) i₂ *
        (∑ j ∈ Finset.univ.filter (fun j ↦ blockStart k i₂ ≤ j ∧ j ≤ blockEnd k i₂),
          M i₁ j * M i₂ j / relWeight k (blockStart k i₂) j) = if i₁ = i₂ then 1 else 0 := Iff.rfl

/-- Generalized Cayley–Klein orthogonal matrices, unconditionally equivalent to both
`IsUpperOrthogonal` and `IsLowerOrthogonal`. -/
def IsGenOrthogonal (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop := IsUpperOrthogonal k M

lemma isGenOrthogonal_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsGenOrthogonal k M ↔ IsUpperOrthogonal k M := Iff.rfl

/-- Equivalence of `IsGenOrthogonal` and `IsUpperOrthogonal`. -/
theorem isGenOrthogonal_iff_isUpperOrthogonal (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsGenOrthogonal k M ↔ IsUpperOrthogonal k M := Iff.rfl

end BlocksExplicit

section FlagOrthogonal

variable {n : ℕ} {k : Fin n → ℝ}

/-- Under non-vanishing curvature parameters, every index has `blockStart` equal to $0$. -/
theorem blockStart_eq_zero_of_forall_ne_zero (hk : ∀ p, k p ≠ 0) (j : Fin (n + 1)) :
    blockStart k j = 0 :=
  le_antisymm ((blockStart_le_iff k (Fin.zero_le j)).mpr
    (relWeight_ne_zero_of_forall_ne_zero hk 0 j)) (Fin.zero_le _)

/-- Under non-vanishing curvature parameters, every index has `blockEnd` equal to `Fin.last n`. -/
theorem blockEnd_eq_last_of_forall_ne_zero (hk : ∀ p, k p ≠ 0) (i : Fin (n + 1)) :
    blockEnd k i = Fin.last n :=
  le_antisymm (Fin.le_last _) ((le_blockEnd_iff k (Fin.le_last i)).mpr
    (relWeight_ne_zero_of_forall_ne_zero hk i (Fin.last n)))

private lemma isFlagInvariant_blockTriangular {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsFlagInvariant k M) : Matrix.BlockTriangular M (OrderDual.toDual ∘ blockStart k) :=
  fun _ _ hlt ↦ (isFlagInvariant_iff_blockStart k M).mp hM _ _ hlt

/-- Closure of `IsFlagInvariant k` under matrix multiplication. -/
theorem IsFlagInvariant.mul {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : IsFlagInvariant k X) (hY : IsFlagInvariant k Y) : IsFlagInvariant k (X * Y) := by
  rw [isFlagInvariant_iff_blockStart] at hX hY ⊢
  intro i j hij; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases him : blockStart k i < blockStart k m
  · rw [hX i m him, zero_mul]
  · rw [hY m j (lt_of_le_of_lt (not_lt.mp him) hij), mul_zero]

/-- Every generalized orthogonal matrix is flag-invariant. -/
theorem IsGenOrthogonal.isFlagInvariant {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGenOrthogonal k M) : IsFlagInvariant k M := hM.1

/-- **Non-degenerate column characterization** of `IsUpperOrthogonal` when $\forall p,\, k_p \ne 0$.
-/
theorem isUpperOrthogonal_iff_of_forall_ne_zero (hk : ∀ p, k p ≠ 0)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsUpperOrthogonal k M ↔ ∀ j₁ j₂ : Fin (n + 1),
      (1 / cumWeight k (min j₁ j₂)) * ckDot k (fun i ↦ M i j₁) (fun i ↦ M i j₂) =
        if j₁ = j₂ then 1 else 0 := by
  simp only [isUpperOrthogonal_def, blockStart_eq_zero_of_forall_ne_zero hk, relWeight_zero_left,
    Fin.zero_le, Finset.filter_true, ← ckDot_def]
  have hflag : IsFlagInvariant k M := fun i j _ hz ↦
    absurd hz (relWeight_ne_zero_of_forall_ne_zero hk i j)
  refine ⟨fun ⟨_, h⟩ j₁ j₂ ↦ ?_,
    fun h ↦ ⟨hflag, fun j₁ j₂ hj ↦ by simpa [min_eq_left hj] using h j₁ j₂⟩⟩
  rcases le_total j₁ j₂ with hj | hj
  · simpa only [min_eq_left hj] using h j₁ j₂ hj
  · by_cases hij : j₁ = j₂
    · subst hij; simpa only [min_self] using h j₁ j₁ le_rfl
    · rw [min_eq_right hj, ckDot_comm]; simpa only [hij, Ne.symm hij, ↓reduceIte] using h j₂ j₁ hj

/-- **Non-degenerate row characterization** of `IsLowerOrthogonal` when $\forall p,\, k_p \ne 0$. -/
theorem isLowerOrthogonal_iff_of_forall_ne_zero (hk : ∀ p, k p ≠ 0)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLowerOrthogonal k M ↔ ∀ i₁ i₂ : Fin (n + 1),
      cumWeight k (max i₁ i₂) * (∑ p : Fin (n + 1), M i₁ p * M i₂ p / cumWeight k p) =
        if i₁ = i₂ then 1 else 0 := by
  simp only [isLowerOrthogonal_def, blockStart_eq_zero_of_forall_ne_zero hk,
    blockEnd_eq_last_of_forall_ne_zero hk, relWeight_zero_left, Fin.zero_le, Fin.le_last,
    and_self, Finset.filter_true]
  have hflag : IsFlagInvariant k M := fun i j _ hz ↦
    absurd hz (relWeight_ne_zero_of_forall_ne_zero hk i j)
  refine ⟨fun ⟨_, h⟩ i₁ i₂ ↦ ?_,
    fun h ↦ ⟨hflag, fun i₁ i₂ hi ↦ by simpa [max_eq_right hi] using h i₁ i₂⟩⟩
  rcases le_total i₁ i₂ with hi | hi
  · simpa only [max_eq_right hi] using h i₁ i₂ hi
  · by_cases hii : i₁ = i₂
    · subst hii; simpa only [max_self] using h i₁ i₁ le_rfl
    · rw [max_eq_left hi]; have hji := h i₂ i₁ hi
      simp only [hii, Ne.symm hii, ↓reduceIte] at hji ⊢
      rw [← hji]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable abbrev sqBlk (k : Fin n → ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1)) := M.toSquareBlock (blockStart k) a

private noncomputable def diagWeightBlock (k : Fin n → ℝ) (a : Fin (n + 1)) :
    Matrix {x : Fin (n + 1) // blockStart k x = a} {x : Fin (n + 1) // blockStart k x = a} ℝ :=
  Matrix.diagonal fun x ↦ relWeight k a x.val

private noncomputable def diagWeightBlockInv (k : Fin n → ℝ) (a : Fin (n + 1)) :
    Matrix {x : Fin (n + 1) // blockStart k x = a} {x : Fin (n + 1) // blockStart k x = a} ℝ :=
  Matrix.diagonal fun x ↦ (relWeight k a x.val)⁻¹

private lemma relWeight_ne_zero_of_blockStart_eq {a x : Fin (n + 1)}
    (hx : blockStart k x = a) : relWeight k a x ≠ 0 := hx ▸ relWeight_blockStart_ne_zero k x

private lemma sum_filter_eq_sum_subtype {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) : (∑ i ∈ Finset.univ.filter p, f i) = ∑ i : {x : ι // p x}, f i.val :=
  Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma toSquareBlock_apply' {m β α : Type*} (M : Matrix m m α) (b : m → β) (a : β)
    (x y : {i : m // b i = a}) : M.toSquareBlock b a x y = M x.val y.val := rfl

private lemma matrix_eq_of_transpose_eq_of_le {p : Fin (n + 1) → Prop}
    {P Q : Matrix {x : Fin (n + 1) // p x} {x : Fin (n + 1) // p x} ℝ}
    (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hle : ∀ x y, x.val ≤ y.val → P x y = Q x y) : P = Q := by
  ext x y; rcases le_total x.val y.val with h | h
  · exact hle x y h
  · exact (Matrix.transpose_apply P y x).symm.trans <| (congrFun (congrFun hP y) x).trans <|
      (hle y x h).trans <| (congrFun (congrFun hQ.symm y) x).trans (Matrix.transpose_apply Q y x)

private lemma transpose_mul_diagonal_mul_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ x, d x ≠ 0) (A : Matrix ι ι ℝ) :
    Aᵀ * Matrix.diagonal d * A = Matrix.diagonal d ↔
      A * Matrix.diagonal (fun x ↦ (d x)⁻¹) * Aᵀ = Matrix.diagonal (fun x ↦ (d x)⁻¹) := by
  have fwd : ∀ {w : ι → ℝ}, (∀ x, w x ≠ 0) → ∀ (B : Matrix ι ι ℝ),
      Bᵀ * Matrix.diagonal w * B = Matrix.diagonal w →
        B * Matrix.diagonal (fun x ↦ (w x)⁻¹) * Bᵀ = Matrix.diagonal (fun x ↦ (w x)⁻¹) := by
    intro w hw B hB; set D := Matrix.diagonal w; set Dinv := Matrix.diagonal fun x ↦ (w x)⁻¹
    have hDDinv : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal,
        show (fun x ↦ w x * (w x)⁻¹) = 1 from funext fun x ↦ mul_inv_cancel₀ (hw x)]; simp
    have hDinvD : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal,
        show (fun x ↦ (w x)⁻¹ * w x) = 1 from funext fun x ↦ inv_mul_cancel₀ (hw x)]; simp
    have hleft : (Dinv * Bᵀ * D) * B = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hB, hDinvD]
    calc B * Dinv * Bᵀ = B * Dinv * Bᵀ * (D * Dinv) := by rw [hDDinv, Matrix.mul_one]
      _ = (B * (Dinv * Bᵀ * D)) * Dinv := by simp only [Matrix.mul_assoc]
      _ = Dinv := by rw [mul_eq_one_comm.mp hleft, Matrix.one_mul]
  refine ⟨fwd hd A, fun hA ↦ ?_⟩
  simpa only [inv_inv, Matrix.transpose_transpose] using
    fwd (fun x ↦ inv_ne_zero (hd x)) Aᵀ (by simpa only [Matrix.transpose_transpose] using hA)

private lemma det_sq_eq_one_of_transpose_mul_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ x, d x ≠ 0) {A : Matrix ι ι ℝ}
    (hA : Aᵀ * Matrix.diagonal d * A = Matrix.diagonal d) : A.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hDne : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ hd x
  have hzero : (A.det ^ 2 - 1) * (Matrix.diagonal d).det = 0 := by
    calc (A.det ^ 2 - 1) * (Matrix.diagonal d).det
        = A.det * (Matrix.diagonal d).det * A.det - (Matrix.diagonal d).det := by ring
      _ = 0 := sub_eq_zero.mpr hdet
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hDne)

private lemma block_gram_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a : Fin (n + 1))
    (x₁ x₂ : {x : Fin (n + 1) // blockStart k x = a}) :
    ((sqBlk k M a)ᵀ * diagWeightBlock k a * sqBlk k M a) x₁ x₂ =
      ∑ i ∈ Finset.univ.filter (fun i ↦ blockStart k i = a),
        relWeight k a i * M i x₁.val * M i x₂.val := by
  rw [Matrix.mul_apply, sum_filter_eq_sum_subtype]
  simp only [diagWeightBlock, Matrix.mul_diagonal, Matrix.transpose_apply, toSquareBlock_apply']
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma block_inv_gram_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a : Fin (n + 1))
    (x₁ x₂ : {x : Fin (n + 1) // blockStart k x = a}) :
    (sqBlk k M a * diagWeightBlockInv k a * (sqBlk k M a)ᵀ) x₁ x₂ =
      ∑ j ∈ Finset.univ.filter (fun j ↦ blockStart k j = a),
        M x₁.val j * M x₂.val j / relWeight k a j := by
  rw [Matrix.mul_apply, sum_filter_eq_sum_subtype]
  simp only [diagWeightBlockInv, Matrix.mul_diagonal, Matrix.transpose_apply, toSquareBlock_apply']
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isUpperOrthogonal_iff_diagWeightBlock (k : Fin n → ℝ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsUpperOrthogonal k M ↔ IsFlagInvariant k M ∧ ∀ a : Fin (n + 1),
      (sqBlk k M a)ᵀ * diagWeightBlock k a * sqBlk k M a = diagWeightBlock k a := by
  rw [isUpperOrthogonal_def]; refine and_congr_right fun hflag ↦ ?_
  have hflag' := (isFlagInvariant_iff_blockStart k M).mp hflag
  have hsum_eq (j₁ j₂ : Fin (n + 1)) :
      (∑ i ∈ Finset.univ.filter (fun i ↦ blockStart k j₁ ≤ i),
        relWeight k (blockStart k j₁) i * M i j₁ * M i j₂) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ blockStart k i = blockStart k j₁),
        relWeight k (blockStart k j₁) i * M i j₁ * M i j₂ := by
    symm; refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ((blockStart_eq_iff_mem_interval k j₁ i).mp hi).1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
      rw [blockStart_eq_iff_mem_interval] at hni
      have hz : relWeight k (blockStart k j₁) i = 0 := by
        by_contra hne; have hle := (le_blockEnd_iff k hi).mpr hne
        rw [blockEnd_blockStart] at hle; exact hni ⟨hi, hle⟩
      simp [hz]
  constructor
  · intro hcol a
    refine matrix_eq_of_transpose_eq_of_le
      (by simp only [diagWeightBlock, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc])
      (Matrix.diagonal_transpose _) fun x₁ x₂ hxle ↦ ?_
    have hc := hcol x₁.val x₂.val hxle; rw [hsum_eq, x₁.2] at hc
    replace hc := congrArg (relWeight k a x₁.val * ·) hc
    rw [← mul_assoc, mul_one_div_cancel (relWeight_ne_zero_of_blockStart_eq x₁.2), one_mul,
      mul_ite, mul_one, mul_zero] at hc
    rw [block_gram_apply, hc]; simp [diagWeightBlock, Matrix.diagonal_apply, Subtype.ext_iff]
  · intro hblk j₁ j₂ hjle; rw [hsum_eq]
    by_cases hsame : blockStart k j₁ = blockStart k j₂
    · have hentry := congrFun (congrFun (hblk (blockStart k j₁)) ⟨j₁, rfl⟩) ⟨j₂, hsame.symm⟩
      rw [block_gram_apply] at hentry
      simp only [diagWeightBlock, Matrix.diagonal_apply, Subtype.ext_iff] at hentry
      rw [hentry]; split_ifs
      · exact one_div_mul_cancel (relWeight_blockStart_ne_zero k j₁)
      · simp
    · have hjj : j₁ ≠ j₂ := fun h ↦ hsame (congrArg (blockStart k) h)
      have hlt := lt_of_le_of_ne (blockStart_mono k hjle) hsame
      simp only [hjj, ↓reduceIte]
      suffices (∑ i ∈ Finset.univ.filter (fun i ↦ blockStart k i = blockStart k j₁),
          relWeight k (blockStart k j₁) i * M i j₁ * M i j₂) = 0 by simp [this]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [hflag' i j₂ (((Finset.mem_filter.mp hi).2).trans_lt hlt), mul_zero]

private lemma isLowerOrthogonal_iff_diagWeightBlockInv (k : Fin n → ℝ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLowerOrthogonal k M ↔ IsFlagInvariant k M ∧ ∀ a : Fin (n + 1),
      sqBlk k M a * diagWeightBlockInv k a * (sqBlk k M a)ᵀ = diagWeightBlockInv k a := by
  rw [isLowerOrthogonal_def]; refine and_congr_right fun hflag ↦ ?_
  have hflag' := (isFlagInvariant_iff_blockStart k M).mp hflag
  have hfilter_eq (i₂ : Fin (n + 1)) :
      Finset.univ.filter (fun j ↦ blockStart k i₂ ≤ j ∧ j ≤ blockEnd k i₂) =
        Finset.univ.filter (fun j ↦ blockStart k j = blockStart k i₂) := by
    ext j; simp [blockStart_eq_iff_mem_interval]
  simp_rw [hfilter_eq]; constructor
  · intro hrow a
    refine matrix_eq_of_transpose_eq_of_le
      (by simp only [diagWeightBlockInv, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc])
      (Matrix.diagonal_transpose _) fun x₁ x₂ hxle ↦ ?_
    have hr := hrow x₁.val x₂.val hxle; rw [x₂.2] at hr
    replace hr := congrArg ((relWeight k a x₂.val)⁻¹ * ·) hr
    rw [← mul_assoc, inv_mul_cancel₀ (relWeight_ne_zero_of_blockStart_eq x₂.2), one_mul,
      mul_ite, mul_one, mul_zero] at hr
    rw [block_inv_gram_apply, hr]
    simp only [diagWeightBlockInv, Matrix.diagonal_apply, Subtype.ext_iff]
    split_ifs with hxx <;> [rw [hxx]; rfl]
  · intro hblk i₁ i₂ hile
    by_cases hsame : blockStart k i₁ = blockStart k i₂
    · have hentry := congrFun (congrFun (hblk (blockStart k i₂)) ⟨i₁, hsame⟩) ⟨i₂, rfl⟩
      rw [block_inv_gram_apply] at hentry
      simp only [diagWeightBlockInv, Matrix.diagonal_apply, Subtype.ext_iff] at hentry
      rw [hentry]; split_ifs with hii
      · subst hii; exact mul_inv_cancel₀ (relWeight_blockStart_ne_zero k i₁)
      · simp
    · have hii : i₁ ≠ i₂ := fun h ↦ hsame (congrArg (blockStart k) h)
      have hlt := lt_of_le_of_ne (blockStart_mono k hile) hsame
      simp only [hii, ↓reduceIte]
      suffices (∑ j ∈ Finset.univ.filter (fun j ↦ blockStart k j = blockStart k i₂),
          M i₁ j * M i₂ j / relWeight k (blockStart k i₂) j) = 0 by simp [this]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [hflag' i₁ j (hlt.trans_eq ((Finset.mem_filter.mp hj).2).symm), zero_mul, zero_div]

/-- **Unconditional equivalence of upper and lower Cayley–Klein orthogonality** for all `k`. -/
theorem isUpperOrthogonal_iff_isLowerOrthogonal (k : Fin n → ℝ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsUpperOrthogonal k M ↔ IsLowerOrthogonal k M := by
  rw [isUpperOrthogonal_iff_diagWeightBlock, isLowerOrthogonal_iff_diagWeightBlockInv]
  exact and_congr_right fun _ ↦ forall_congr' fun a ↦
    transpose_mul_diagonal_mul_eq_iff (fun x ↦ relWeight_ne_zero_of_blockStart_eq x.2)
      (sqBlk k M a)

/-- Equivalence of `IsGenOrthogonal` and `IsLowerOrthogonal`. -/
theorem isGenOrthogonal_iff_isLowerOrthogonal (k : Fin n → ℝ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsGenOrthogonal k M ↔ IsLowerOrthogonal k M := isUpperOrthogonal_iff_isLowerOrthogonal k M

/-- The identity matrix belongs to `IsGenOrthogonal k` for every `k`. -/
@[simp] theorem isGenOrthogonal_one (k : Fin n → ℝ) :
    IsGenOrthogonal k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  rw [isGenOrthogonal_def, isUpperOrthogonal_iff_diagWeightBlock]
  refine ⟨isFlagInvariant_one k, fun a ↦ ?_⟩
  have h1 : sqBlk k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a = 1 := by
    ext ⟨i, _⟩ ⟨j, _⟩; simp [sqBlk, toSquareBlock_apply', Matrix.one_apply, Subtype.ext_iff]
  rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

@[simp] theorem isUpperOrthogonal_one (k : Fin n → ℝ) :
    IsUpperOrthogonal k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := isGenOrthogonal_one k

@[simp] theorem isLowerOrthogonal_one (k : Fin n → ℝ) :
    IsLowerOrthogonal k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  (isUpperOrthogonal_iff_isLowerOrthogonal k 1).mp (isUpperOrthogonal_one k)

private lemma toSquareBlock_mul_of_isFlagInvariant {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : IsFlagInvariant k X) (hY : IsFlagInvariant k Y) (a : Fin (n + 1)) :
    sqBlk k (X * Y) a = sqBlk k X a * sqBlk k Y a := by
  have hX' := (isFlagInvariant_iff_blockStart k X).mp hX
  have hY' := (isFlagInvariant_iff_blockStart k Y).mp hY
  ext ⟨i, hi⟩ ⟨j, hj⟩; rw [Matrix.mul_apply]
  simp only [sqBlk, toSquareBlock_apply', Matrix.mul_apply]
  rw [← sum_filter_eq_sum_subtype (fun m ↦ blockStart k m = a) (fun m ↦ X i m * Y m j)]
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [hY' m j (hj ▸ hlt), mul_zero]
  · rw [hX' i m (hi ▸ hgt), zero_mul]

/-- Closure of `IsGenOrthogonal k` under matrix multiplication. -/
theorem IsGenOrthogonal.mul {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : IsGenOrthogonal k X) (hY : IsGenOrthogonal k Y) : IsGenOrthogonal k (X * Y) := by
  rw [isGenOrthogonal_def, isUpperOrthogonal_iff_diagWeightBlock] at hX hY ⊢
  refine ⟨hX.1.mul hY.1, fun a ↦ ?_⟩
  rw [toSquareBlock_mul_of_isFlagInvariant hX.1 hY.1 a, Matrix.transpose_mul]
  calc (sqBlk k Y a)ᵀ * (sqBlk k X a)ᵀ * diagWeightBlock k a * (sqBlk k X a * sqBlk k Y a)
      = (sqBlk k Y a)ᵀ * ((sqBlk k X a)ᵀ * diagWeightBlock k a * sqBlk k X a) * sqBlk k Y a := by
        simp only [Matrix.mul_assoc]
    _ = diagWeightBlock k a := by rw [hX.2 a, hY.2 a]

end FlagOrthogonal

section GenOrthogonalGroup

variable {n : ℕ} {k : Fin n → ℝ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- Every generalized Cayley–Klein orthogonal matrix has $\det(M)^2 = 1$. -/
theorem IsGenOrthogonal.det_sq_eq_one (hM : IsGenOrthogonal k M) : M.det ^ 2 = 1 := by
  rw [Matrix.BlockTriangular.det (isFlagInvariant_blockTriangular hM.isFlagInvariant),
    ← Finset.prod_pow]
  refine Finset.prod_eq_one fun b _ ↦ ?_
  set a : Fin (n + 1) := OrderDual.ofDual b
  have hequiv : (M.toSquareBlock (OrderDual.toDual ∘ blockStart k) b).det =
      (sqBlk k M a).det := by
    let e : {x : Fin (n + 1) // (OrderDual.toDual ∘ blockStart k) x = b} ≃
        {x : Fin (n + 1) // blockStart k x = a} :=
      Equiv.subtypeEquivRight fun _ ↦ OrderDual.toDual.injective.eq_iff
    rw [sqBlk, toSquareBlock_def, toSquareBlock_def, ← Matrix.det_reindex_self e]; rfl
  rw [hequiv]
  exact det_sq_eq_one_of_transpose_mul_diagonal_mul
    (fun x ↦ relWeight_ne_zero_of_blockStart_eq x.2)
    (((isUpperOrthogonal_iff_diagWeightBlock k M).mp hM).2 a)

/-- The determinant of any generalized Cayley–Klein orthogonal matrix is $1$ or $-1$. -/
theorem IsGenOrthogonal.det_eq_one_or_neg_one (hM : IsGenOrthogonal k M) :
    M.det = 1 ∨ M.det = -1 := sq_eq_one_iff.mp hM.det_sq_eq_one

/-- Every generalized Cayley–Klein orthogonal matrix has $|\det(M)| = 1$. -/
theorem IsGenOrthogonal.abs_det_eq_one (hM : IsGenOrthogonal k M) : |M.det| = 1 := by
  rcases hM.det_eq_one_or_neg_one with h | h <;> simp [h]

/-- The determinant of any generalized Cayley–Klein orthogonal matrix is a unit in $\mathbb{R}$. -/
theorem IsGenOrthogonal.isUnit_det (hM : IsGenOrthogonal k M) : IsUnit M.det := by
  refine isUnit_iff_ne_zero.mpr fun hz ↦ ?_
  have h1 := hM.det_sq_eq_one; rw [hz] at h1; norm_num at h1

/-- Every generalized Cayley–Klein orthogonal matrix is invertible (`IsUnit M`). -/
theorem IsGenOrthogonal.isUnit (hM : IsGenOrthogonal k M) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr hM.isUnit_det

private lemma leftInv_block_of_isGenOrthogonal (hM : IsGenOrthogonal k M) (a : Fin (n + 1)) :
    (diagWeightBlockInv k a * (sqBlk k M a)ᵀ * diagWeightBlock k a) * sqBlk k M a = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (sqBlk k M a)ᵀ,
    ((isUpperOrthogonal_iff_diagWeightBlock k M).mp hM).2 a, diagWeightBlockInv, diagWeightBlock,
    Matrix.diagonal_mul_diagonal, show (fun x : {x // blockStart k x = a} ↦
      (relWeight k a x.val)⁻¹ * relWeight k a x.val) = 1 from
      funext fun x ↦ inv_mul_cancel₀ (relWeight_ne_zero_of_blockStart_eq x.2)]; simp

/-- Closure of `IsGenOrthogonal k` under nonsingular matrix inversion `M⁻¹`. -/
theorem IsGenOrthogonal.inv (hM : IsGenOrthogonal k M) : IsGenOrthogonal k M⁻¹ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM.isUnit_det
  have hMflag := (isFlagInvariant_iff_blockStart k M).mp hM.isFlagInvariant
  have hinv_flag : IsFlagInvariant k M⁻¹ := by
    rw [isFlagInvariant_iff_blockStart]
    suffices ∀ s : ℕ, ∀ i j : Fin (n + 1), (blockStart k i).val = s →
        blockStart k i < blockStart k j → M⁻¹ i j = 0 from
      fun i j hij ↦ this (blockStart k i).val i j rfl hij
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro i j hs hij; set a := blockStart k i
      let v : {x : Fin (n + 1) // blockStart k x = a} → ℝ := fun x ↦ M⁻¹ x.val j
      have hv0 : sqBlk k M a *ᵥ v = 0 := by
        ext ⟨x, hx⟩
        have h1 : (M * M⁻¹) x j = 0 := by
          rw [hmul, Matrix.one_apply_ne (fun h ↦ by subst h; exact hij.ne hx.symm)]
        rw [Matrix.mul_apply] at h1
        have hsplit : (∑ m : Fin (n + 1), M x m * M⁻¹ m j) =
            ∑ m ∈ Finset.univ.filter (fun m ↦ blockStart k m = a), M x m * M⁻¹ m j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · rw [ih (blockStart k m).val (hs ▸ hlt) m j rfl (hlt.trans hij), mul_zero]
          · rw [hMflag x m (hx ▸ hgt), zero_mul]
        rw [hsplit, sum_filter_eq_sum_subtype] at h1
        simpa only [sqBlk, Matrix.mulVec, dotProduct, toSquareBlock_apply', Pi.zero_apply, v]
          using h1
      let L := diagWeightBlockInv k a * (sqBlk k M a)ᵀ * diagWeightBlock k a
      have hv_eq : v = 0 := by
        calc v = (L * sqBlk k M a) *ᵥ v := by
              rw [leftInv_block_of_isGenOrthogonal hM a, Matrix.one_mulVec]
          _ = L *ᵥ (sqBlk k M a *ᵥ v) := (Matrix.mulVec_mulVec v _ _).symm
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      exact congrFun hv_eq ⟨i, rfl⟩
  rw [isGenOrthogonal_def, isUpperOrthogonal_iff_diagWeightBlock]; refine ⟨hinv_flag, fun a ↦ ?_⟩
  have hblk_one : sqBlk k M a * sqBlk k M⁻¹ a = 1 := by
    rw [← toSquareBlock_mul_of_isFlagInvariant hM.isFlagInvariant hinv_flag a, hmul]
    ext ⟨x, _⟩ ⟨y, _⟩; simp [sqBlk, toSquareBlock_apply', Matrix.one_apply, Subtype.ext_iff]
  calc (sqBlk k M⁻¹ a)ᵀ * diagWeightBlock k a * sqBlk k M⁻¹ a
      = (sqBlk k M⁻¹ a)ᵀ * ((sqBlk k M a)ᵀ * diagWeightBlock k a * sqBlk k M a) * sqBlk k M⁻¹ a :=
        by rw [((isUpperOrthogonal_iff_diagWeightBlock k M).mp hM).2 a]
    _ = (sqBlk k M a * sqBlk k M⁻¹ a)ᵀ * diagWeightBlock k a * (sqBlk k M a * sqBlk k M⁻¹ a) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = diagWeightBlock k a := by
        rw [hblk_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Explicit non-degenerate inverse formula**: when $\forall p,\, k_p \ne 0$,
$(M^{-1})_{j i} = (\kappa_{0 i} / \kappa_{0 j}) M_{i j}$. -/
theorem IsGenOrthogonal.inv_apply_of_forall_ne_zero (hk : ∀ p, k p ≠ 0)
    (hM : IsGenOrthogonal k M) (j i : Fin (n + 1)) :
    M⁻¹ j i = (cumWeight k i / cumWeight k j) * M i j := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r s ↦ (cumWeight k s / cumWeight k r) * M s r
  suffices hNM : N * M = 1 by rw [Matrix.inv_eq_left_inv hNM]; rfl
  have hcol := (isUpperOrthogonal_iff_of_forall_ne_zero hk M).mp hM
  ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ m : Fin (n + 1), N r m * M m s) =
      (1 / cumWeight k r) * ckDot k (fun m ↦ M m r) (fun m ↦ M m s) := by
    simp only [N, Matrix.of_apply, ckDot_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; have hc := hcol r s; by_cases hrs : r = s
  · subst hrs; simpa only [min_self, ↓reduceIte] using hc
  · simp only [hrs, ↓reduceIte] at hc ⊢
    rw [(mul_eq_zero.mp hc).resolve_left
      (one_div_ne_zero (cumWeight_ne_zero_of_forall_ne_zero hk (min r s))), mul_zero]

/-- Explicit lower-block-triangular inverse across a degenerate Cayley–Klein split. -/
theorem fromBlocks_zero₁₂_inv {m₁ m₂ : ℕ} {k₁ : Fin m₁ → ℝ} {k₂ : Fin m₂ → ℝ}
    {A : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ} (B : Matrix (Fin (m₂ + 1)) (Fin (m₁ + 1)) ℝ)
    {C : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hA : IsGenOrthogonal k₁ A) (hC : IsGenOrthogonal k₂ C) :
    (Matrix.fromBlocks A 0 B C)⁻¹ = Matrix.fromBlocks A⁻¹ 0 (-C⁻¹ * B * A⁻¹) C⁻¹ := by
  rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff A B C (iff_of_true hA.isUnit hC.isUnit)]
  simp only [Matrix.neg_mul]

/-- At any degenerate parameter $k_m = 0$, every flag-invariant matrix has $M_{i j} = 0$ for
$i \le m < j$. -/
theorem IsFlagInvariant.apply_eq_zero_of_cut (hM : IsFlagInvariant k M)
    {m : Fin n} (hm : k m = 0) {i j : Fin (n + 1)} (hi : i.val ≤ m.val) (hj : m.val < j.val) :
    M i j = 0 :=
  hM i j (Nat.lt_of_le_of_lt hi hj) ((relWeight_eq_zero_iff k i j).mpr ⟨m, hi, hj, hm⟩)

/-- **Preservation of the Cayley–Klein bilinear form** for all $k$ and all $x, y$. -/
theorem IsGenOrthogonal.ckDot_mulVec (hM : IsGenOrthogonal k M) (x y : Fin (n + 1) → ℝ) :
    ckDot k (M *ᵥ x) (M *ᵥ y) = ckDot k x y := by
  have hflag := (isFlagInvariant_iff_blockStart k M).mp hM.isFlagInvariant
  have hblk0 := ((isUpperOrthogonal_iff_diagWeightBlock k M).mp hM).2 0
  have hrestrict (u v : Fin (n + 1) → ℝ) : ckDot k u v =
      ∑ i : {i : Fin (n + 1) // blockStart k i = 0}, relWeight k 0 i.val * u i.val * v i.val := by
    rw [ckDot_def, ← sum_filter_eq_sum_subtype (fun i ↦ blockStart k i = 0)
      (fun i ↦ relWeight k 0 i * u i * v i)]
    symm; refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [relWeight_zero_left])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hz : cumWeight k i = 0 := by
      by_contra hne; exact hi ((cumWeight_ne_zero_iff_blockStart_eq_zero k i).mp hne)
    simp [hz]
  have hmulVec_top (u : Fin (n + 1) → ℝ) (i : {x : Fin (n + 1) // blockStart k x = 0}) :
      (M *ᵥ u) i.val = (sqBlk k M 0 *ᵥ fun j ↦ u j.val) i := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    simp only [sqBlk, toSquareBlock_apply']
    rw [← sum_filter_eq_sum_subtype (fun j ↦ blockStart k j = 0) (fun j ↦ M i.val j * u j)]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hflag i.val j (i.2.symm ▸ lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj)), zero_mul]
  rw [hrestrict (M *ᵥ x) (M *ᵥ y), hrestrict x y]
  set x₀ : {i : Fin (n + 1) // blockStart k i = 0} → ℝ := fun i ↦ x i.val
  set y₀ : {i : Fin (n + 1) // blockStart k i = 0} → ℝ := fun i ↦ y i.val
  set M₀ := sqBlk k M 0; set D₀ := diagWeightBlock k 0
  have hdiag_mul : M₀ᵀ * D₀ = Matrix.of fun j i ↦ M₀ i j * relWeight k 0 i.val := by
    ext j i; dsimp only [D₀, diagWeightBlock]
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
  calc (∑ i : {i : Fin (n + 1) // blockStart k i = 0},
        relWeight k 0 i.val * (M *ᵥ x) i.val * (M *ᵥ y) i.val)
      = x₀ ⬝ᵥ ((M₀ᵀ * D₀ * M₀) *ᵥ y₀) := by
        simp_rw [hmulVec_top, hdiag_mul]
        simp only [M₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = x₀ ⬝ᵥ (D₀ *ᵥ y₀) := by rw [hblk0]
    _ = ∑ i : {i : Fin (n + 1) // blockStart k i = 0}, relWeight k 0 i.val * x i.val * y i.val := by
        simp only [D₀, diagWeightBlock, Matrix.mulVec_diagonal, dotProduct, x₀, y₀]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Injectivity of `Matrix.mulVecLin M` for generalized Cayley–Klein orthogonal $M$. -/
theorem IsGenOrthogonal.mulVecLin_injective (hM : IsGenOrthogonal k M) :
    Function.Injective (Matrix.mulVecLin M) := by
  intro u v huv; rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at huv
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM.isUnit_det
  calc u = (M⁻¹ * M) *ᵥ u := by rw [hinv, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ u) := (Matrix.mulVec_mulVec u M⁻¹ M).symm
    _ = M⁻¹ *ᵥ (M *ᵥ v) := by rw [huv]
    _ = (M⁻¹ * M) *ᵥ v := Matrix.mulVec_mulVec v M⁻¹ M
    _ = v := by rw [hinv, Matrix.one_mulVec]

/-- Induced projective transformation on $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^{n+1})$. -/
noncomputable def IsGenOrthogonal.projMap (hM : IsGenOrthogonal k M) :
    ℙ ℝ (Fin (n + 1) → ℝ) → ℙ ℝ (Fin (n + 1) → ℝ) :=
  Projectivization.map (Matrix.mulVecLin M) hM.mulVecLin_injective

lemma IsGenOrthogonal.projMap_def (hM : IsGenOrthogonal k M) :
    hM.projMap = Projectivization.map (Matrix.mulVecLin M) hM.mulVecLin_injective := by rfl

@[simp, grind =] theorem IsGenOrthogonal.projMap_mk (hM : IsGenOrthogonal k M)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) : hM.projMap (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (M *ᵥ v)
        (map_zero (Matrix.mulVecLin M) ▸ hM.mulVecLin_injective.ne hv) := by rfl

@[simp] theorem isGenOrthogonal_one_projMap (k : Fin n → ℝ) :
    (isGenOrthogonal_one k).projMap = id := by
  ext P; induction P using Projectivization.ind with | h v hv => simp [Matrix.one_mulVec]

/-- Functoriality of `IsGenOrthogonal.projMap` under matrix multiplication. -/
theorem IsGenOrthogonal.mul_projMap {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : IsGenOrthogonal k X) (hY : IsGenOrthogonal k Y) :
    (hX.mul hY).projMap = hX.projMap ∘ hY.projMap := by
  ext P; induction P using Projectivization.ind with | h v hv => simp [Matrix.mulVec_mulVec]

@[simp] theorem IsGenOrthogonal.inv_projMap_comp (hM : IsGenOrthogonal k M) :
    hM.inv.projMap ∘ hM.projMap = id := by
  rw [← hM.inv.mul_projMap hM]; ext P; induction P using Projectivization.ind with
  | h v hv => simp [Matrix.nonsing_inv_mul M hM.isUnit_det]

@[simp] theorem IsGenOrthogonal.projMap_comp_inv (hM : IsGenOrthogonal k M) :
    hM.projMap ∘ hM.inv.projMap = id := by
  rw [← hM.mul_projMap hM.inv]; ext P; induction P using Projectivization.ind with
  | h v hv => simp [Matrix.mul_nonsing_inv M hM.isUnit_det]

/-- Every generalized Cayley–Klein orthogonal projective map is bijective. -/
theorem IsGenOrthogonal.projMap_bijective (hM : IsGenOrthogonal k M) :
    Function.Bijective hM.projMap :=
  Function.bijective_iff_has_inverse.mpr
    ⟨hM.inv.projMap, congrFun hM.inv_projMap_comp, congrFun hM.projMap_comp_inv⟩

/-- `IsGenOrthogonal.projMap` preserves and reflects membership in `ckSpace k`. -/
@[simp, grind =] theorem IsGenOrthogonal.projMap_mem_ckSpace_iff (hM : IsGenOrthogonal k M)
    (P : ℙ ℝ (Fin (n + 1) → ℝ)) : hM.projMap P ∈ ckSpace k ↔ P ∈ ckSpace k := by
  induction P using Projectivization.ind with | h v hv => simp [hM.ckDot_mulVec]

/-- `IsGenOrthogonal.projMap` maps `ckSpace k` into itself. -/
theorem IsGenOrthogonal.mapsTo_ckSpace (hM : IsGenOrthogonal k M) :
    Set.MapsTo hM.projMap (ckSpace k) (ckSpace k) :=
  fun _ hP ↦ (hM.projMap_mem_ckSpace_iff _).mpr hP

/-- `IsGenOrthogonal.projMap` preserves and reflects `AreCKOrthogonal k`. -/
@[simp, grind =] theorem IsGenOrthogonal.areCKOrthogonal_projMap_iff (hM : IsGenOrthogonal k M)
    (P Q : ℙ ℝ (Fin (n + 1) → ℝ)) :
    AreCKOrthogonal k (hM.projMap P) (hM.projMap Q) ↔ AreCKOrthogonal k P Q := by
  induction P using Projectivization.ind with | h u hu =>
    induction Q using Projectivization.ind with | h v hv => simp [hM.ckDot_mulVec]

/-- Forward preservation of `AreCKOrthogonal k` under `IsGenOrthogonal.projMap`. -/
theorem IsGenOrthogonal.areCKOrthogonal_projMap (hM : IsGenOrthogonal k M)
    {P Q : ℙ ℝ (Fin (n + 1) → ℝ)} (hPQ : AreCKOrthogonal k P Q) :
    AreCKOrthogonal k (hM.projMap P) (hM.projMap Q) :=
  (hM.areCKOrthogonal_projMap_iff P Q).mpr hPQ

end GenOrthogonalGroup

end PaperLib.CayleyKlein
