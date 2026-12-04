module

public import PaperLib.Analysis.Approximation.CoordinateSum.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Kernel Vectors, Navada Conformal Decomposition, and Finite Attainment

This module develops the linear-algebraic and polyhedral-conical machinery underlying projection
cycles and coordinate-sum uniform approximation under standard Lean axioms: the Szalkai–Dósa
minimal-support kernel equivalence, rationality of $\ell^1$-normalized minimal kernel vectors,
matrix-level and `Finsupp`-level Rockafellar–Navada conformal decomposition into sign-concordant
minimal vectors, and attainment of the supremal Golomb ratio on finite weak projection cycles.

## Main declarations

* `Matrix.IsMinimalKernelVec`, `Matrix.IsMinimalLinearlyDependentCols`: minimal-support kernel
  vectors, the Szalkai–Dósa equivalence with minimal linearly dependent column sets, one-dimensional
  kernel uniqueness, rationality of $\ell^1$-normalized minimal kernel vectors over
  $\mathbb{Q} \hookrightarrow \mathbb{R}$, and matrix-level conformal minimal-kernel decomposition
  (`Matrix.exists_conformal_minimal_kernel_sum`).
* `Finsupp.IsMinimalProjectionCycle.exists_orthonormal_rat`,
  `Finsupp.IsProjCycleVec.exists_conformal_minimal_sum`,
  `Finsupp.IsProjCycleVec.exists_isMinimalProjCycleVec_golombRatio_le`,
  `Finsupp.IsWeakProjectionCycle.exists_isMinimalProjCycleVec_max_golombRatio`: Navada's uniqueness
  and rationality of minimal orthonormal projection cycle-vectors, conformal decomposition into
  sign-concordant minimal projection cycle-vectors, and attainment of the supremal Golomb ratio on
  every finite point set supporting a projection cycle.
-/

public section

private theorem abs_add_eq_of_mul_nonneg_aux {a b : ℝ} (hab : 0 ≤ a * b) :
    |a + b| = |a| + |b| := by
  have hsq : |a + b| ^ 2 = (|a| + |b|) ^ 2 := by
    rw [sq_abs]
    have hab' : |a| * |b| = a * b := by
      rw [← abs_mul, abs_of_nonneg hab]
    nlinarith [sq_abs a, sq_abs b]
  nlinarith [abs_nonneg (a + b), abs_nonneg a, abs_nonneg b]

/-! ### 1. Szalkai–Dósa minimal-support kernel lemma and matrix conformal decomposition -/

namespace Matrix

/-- A nonzero vector $v \in \ker M$ has minimal support in $\ker M$ if no nonzero kernel vector of
$M$ is supported on a proper subset of $\{j \mid v_j \neq 0\}$. -/
def IsMinimalKernelVec {m n R : Type*} [Fintype n] [Semiring R]
    (M : Matrix m n R) (v : n → R) : Prop :=
  v ≠ 0 ∧ M.mulVec v = 0 ∧
    ∀ u : n → R, u ≠ 0 → M.mulVec u = 0 →
      {j | u j ≠ 0} ⊆ {j | v j ≠ 0} → {j | u j ≠ 0} = {j | v j ≠ 0}

theorem isMinimalKernelVec_def {m n R : Type*} [Fintype n] [Semiring R]
    (M : Matrix m n R) (v : n → R) :
    IsMinimalKernelVec M v ↔
      v ≠ 0 ∧ M.mulVec v = 0 ∧
        ∀ u : n → R, u ≠ 0 → M.mulVec u = 0 →
          {j | u j ≠ 0} ⊆ {j | v j ≠ 0} → {j | u j ≠ 0} = {j | v j ≠ 0} := by
  rfl

/-- Negating a minimal-support kernel vector preserves minimal-support kernel membership. -/
theorem IsMinimalKernelVec.neg {m n R : Type*} [Fintype n] [Ring R]
    {M : Matrix m n R} {v : n → R} (hv : M.IsMinimalKernelVec v) :
    M.IsMinimalKernelVec (-v) := by
  have hsupp : {j | (-v) j ≠ 0} = {j | v j ≠ 0} := by
    ext j
    simp
  refine ⟨neg_ne_zero.mpr hv.1, by rw [mulVec_neg, hv.2.1, neg_zero], fun u hu0 huM husupp ↦ ?_⟩
  rw [hsupp] at husupp ⊢
  exact hv.2.2 u hu0 huM husupp

/-- Scaling a minimal-support kernel vector over a field by a nonzero scalar preserves
minimal-support kernel membership. -/
theorem IsMinimalKernelVec.smul {m n K : Type*} [Fintype n] [Field K]
    {M : Matrix m n K} {c : K} (hc : c ≠ 0) {v : n → K} (hv : M.IsMinimalKernelVec v) :
    M.IsMinimalKernelVec (c • v) := by
  have hsupp : {j | (c • v) j ≠ 0} = {j | v j ≠ 0} := by
    ext j
    simp [hc]
  refine ⟨smul_ne_zero hc hv.1, by rw [mulVec_smul, hv.2.1, smul_zero], fun u hu0 huM husupp ↦ ?_⟩
  rw [hsupp] at husupp ⊢
  exact hv.2.2 u hu0 huM husupp

/-- A subset $s \subseteq n$ of column indices of a matrix $M$ is minimally linearly dependent if
the columns indexed by $s$ are linearly dependent while every proper subset $t \subsetneq s$ indexes
linearly independent columns. -/
def IsMinimalLinearlyDependentCols {m n K : Type*} [Semiring K]
    (M : Matrix m n K) (s : Set n) : Prop :=
  ¬ LinearIndependent K (fun j : s ↦ fun i ↦ M i j) ∧
    ∀ t : Set n, t ⊂ s → LinearIndependent K (fun j : t ↦ fun i ↦ M i j)

theorem isMinimalLinearlyDependentCols_def {m n K : Type*} [Semiring K]
    (M : Matrix m n K) (s : Set n) :
    IsMinimalLinearlyDependentCols M s ↔
      ¬ LinearIndependent K (fun j : s ↦ fun i ↦ M i j) ∧
        ∀ t : Set n, t ⊂ s → LinearIndependent K (fun j : t ↦ fun i ↦ M i j) := by
  rfl

private theorem mulVec_eq_zero_iff_subtype_sum {m n K : Type*} [Fintype n] [CommRing K]
    (M : Matrix m n K) {s : Set n} [Fintype s] {v : n → K} (hv : {j | v j ≠ 0} ⊆ s) :
    M.mulVec v = 0 ↔ ∑ j : s, v j.1 • (fun i ↦ M i j.1) = 0 := by
  classical
  have hsum : (∑ j : s, v j.1 • (fun i ↦ M i j.1)) = ∑ j : n, v j • (fun i ↦ M i j) := by
    let e : s ≃ {j // j ∈ s.toFinset} := Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm
    have he : (∑ j : s, v j.1 • (fun i ↦ M i j.1)) =
        ∑ j : {j // j ∈ s.toFinset}, v j.1 • (fun i ↦ M i j.1) :=
      e.sum_comp (fun j : {j // j ∈ s.toFinset} ↦ v j.1 • (fun i ↦ M i j.1))
    rw [he, Finset.sum_coe_sort s.toFinset (fun j ↦ v j • (fun i ↦ M i j))]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [Set.mem_toFinset] at hj
    have hvj : v j = 0 := by
      by_contra hne
      exact hj (hv hne)
    simp [hvj]
  rw [hsum, funext_iff, funext_iff]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Szalkai–Dósa equivalence (vector form): a vector $v$ is a minimal-support kernel vector of $M$
if and only if $M v = 0$ and its support $\{j \mid v_j \neq 0\}$ is a minimal linearly dependent
column set of $M$. -/
theorem isMinimalKernelVec_iff_isMinimalLinearlyDependentCols {m n K : Type*}
    [Fintype n] [Field K] (M : Matrix m n K) (v : n → K) :
    IsMinimalKernelVec M v ↔
      M.mulVec v = 0 ∧ IsMinimalLinearlyDependentCols M {j | v j ≠ 0} := by
  classical
  refine ⟨fun ⟨hv0, hMv, hmin⟩ ↦ ⟨hMv, ?_, ?_⟩, fun ⟨hMv, hdep, hmin⟩ ↦ ⟨?_, hMv, ?_⟩⟩
  · let _ : Fintype {j | v j ≠ 0} := Fintype.ofFinite _
    rw [Fintype.linearIndependent_iff]
    push Not
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    refine ⟨fun j ↦ v j.1, ?_, ⟨j₀, hj₀⟩, hj₀⟩
    exact (mulVec_eq_zero_iff_subtype_sum M Set.Subset.rfl).mp hMv
  · intro t hts
    let _ : Fintype t := Fintype.ofFinite _
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hg0
    push Not at hg0
    rcases hg0 with ⟨j₀, hj₀⟩
    let u : n → K := fun j ↦ if hj : j ∈ t then g ⟨j, hj⟩ else 0
    have hu0 : u ≠ 0 := fun h ↦ hj₀ (by simpa [u, j₀.2] using congr_fun h j₀.1)
    have husupp : {j | u j ≠ 0} ⊆ t := fun j hj ↦ by
      by_contra hjt
      exact hj (by simp [u, hjt])
    have huM : M.mulVec u = 0 := by
      rw [mulVec_eq_zero_iff_subtype_sum M husupp]
      simpa [u] using hg
    have heq := hmin u hu0 huM (husupp.trans hts.1)
    exact hts.2 (heq ▸ husupp)
  · rintro rfl
    apply hdep
    have hempty : IsEmpty {j : n | (0 : n → K) j ≠ 0} := ⟨fun ⟨_, h⟩ ↦ h rfl⟩
    exact linearIndependent_empty_type
  · intro u hu0 huM husupp
    by_contra hne
    have hssub : {j | u j ≠ 0} ⊂ {j | v j ≠ 0} := lt_of_le_of_ne husupp hne
    have hli := hmin {j | u j ≠ 0} hssub
    let _ : Fintype {j | u j ≠ 0} := Fintype.ofFinite _
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ j : {j | u j ≠ 0}, u j.1 • (fun i ↦ M i j.1) = 0 :=
      (mulVec_eq_zero_iff_subtype_sum M Set.Subset.rfl).mp huM
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu0
    exact hj₀ (hli (fun j ↦ u j.1) hsum ⟨j₀, hj₀⟩)

/-- Szalkai–Dósa equivalence (column-set form): $s$ is a minimal linearly dependent column set of
$M$ if and only if $s$ is the exact support of a minimal-support kernel vector of $M$. -/
theorem isMinimalLinearlyDependentCols_iff_exists_isMinimalKernelVec {m n K : Type*}
    [Fintype n] [Field K] (M : Matrix m n K) (s : Set n) :
    IsMinimalLinearlyDependentCols M s ↔
      ∃ v : n → K, IsMinimalKernelVec M v ∧ {j | v j ≠ 0} = s := by
  classical
  refine ⟨fun ⟨hdep, hmin⟩ ↦ ?_, fun ⟨v, hv, hsupp⟩ ↦ ?_⟩
  · let _ : Fintype s := Fintype.ofFinite s
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨g, hg, j₀, hj₀⟩
    let v : n → K := fun j ↦ if hj : j ∈ s then g ⟨j, hj⟩ else 0
    have hvsupp : {j | v j ≠ 0} ⊆ s := fun j hj ↦ by
      by_contra hjs
      exact hj (by simp [v, hjs])
    have hvM : M.mulVec v = 0 := by
      rw [mulVec_eq_zero_iff_subtype_sum M hvsupp]
      simpa [v] using hg
    have hv0 : v ≠ 0 := fun h ↦ hj₀ (by simpa [v, j₀.2] using congr_fun h j₀.1)
    have hveq : {j | v j ≠ 0} = s := by
      by_contra hne
      have hssub : {j | v j ≠ 0} ⊂ s := lt_of_le_of_ne hvsupp hne
      have hli := hmin {j | v j ≠ 0} hssub
      let _ : Fintype {j | v j ≠ 0} := Fintype.ofFinite _
      rw [Fintype.linearIndependent_iff] at hli
      have hsum : ∑ j : {j | v j ≠ 0}, v j.1 • (fun i ↦ M i j.1) = 0 :=
        (mulVec_eq_zero_iff_subtype_sum M Set.Subset.rfl).mp hvM
      obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv0
      exact hj₁ (hli (fun j ↦ v j.1) hsum ⟨j₁, hj₁⟩)
    refine ⟨v, ?_, hveq⟩
    rw [isMinimalKernelVec_iff_isMinimalLinearlyDependentCols, hveq]
    exact ⟨hvM, ⟨by rw [Fintype.linearIndependent_iff]; push Not; exact ⟨g, hg, j₀, hj₀⟩, hmin⟩⟩
  · subst hsupp
    exact ((isMinimalKernelVec_iff_isMinimalLinearlyDependentCols M v).mp hv).2

/-- One-dimensional kernel uniqueness: if $v$ is a minimal-support kernel vector of $M$, then any
kernel vector $u$ whose support is contained in the support of $v$ is a scalar multiple of $v$. -/
theorem IsMinimalKernelVec.eq_smul_of_mulVec_eq_zero {m n K : Type*} [Fintype n] [Field K]
    {M : Matrix m n K} {v u : n → K} (hv : IsMinimalKernelVec M v)
    (hu : M.mulVec u = 0) (hsupp : {j | u j ≠ 0} ⊆ {j | v j ≠ 0}) :
    ∃ c : K, u = c • v := by
  rcases hv with ⟨hv0, hvM, hmin⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
  let c : K := u j₀ / v j₀
  refine ⟨c, ?_⟩
  suffices hzero : u - c • v = 0 by exact sub_eq_zero.mp hzero
  by_contra hw0
  have hwM : M.mulVec (u - c • v) = 0 := by
    rw [mulVec_sub, mulVec_smul, hu, hvM, smul_zero, sub_zero]
  have hwsupp : {j | (u - c • v) j ≠ 0} ⊆ {j | v j ≠ 0} := fun j hj ↦ by
    by_contra hvj
    have hvj0 : v j = 0 := not_not.mp hvj
    have huj : u j = 0 := by
      by_contra hne
      exact hvj (hsupp hne)
    exact hj (by simp [huj, hvj0])
  have heq := hmin (u - c • v) hw0 hwM hwsupp
  have hj₀not : j₀ ∉ {j | (u - c • v) j ≠ 0} := by
    simp [c, div_mul_cancel₀ _ hj₀]
  exact hj₀not (heq.symm ▸ hj₀)

/-- Rationality of $\ell^1$-normalized minimal kernel vectors: if $M$ has entries in $\mathbb{Q}$
and $v \in \mathbb{R}^n$ is a minimal-support kernel vector of $M$ over $\mathbb{R}$ with
$\sum_j |v_j| = 1$, then every entry of $v$ lies in $\mathbb{Q}$. -/
theorem IsMinimalKernelVec.exists_rat_of_sum_abs_eq_one {m n : Type*} [Finite m] [Fintype n]
    {M : Matrix m n ℚ} {v : n → ℝ}
    (hv : IsMinimalKernelVec (M.map (Rat.cast : ℚ → ℝ)) v)
    (hnorm : ∑ j, |v j| = 1) :
    ∀ j, ∃ q : ℚ, v j = q := by
  have hcolsR := ((isMinimalKernelVec_iff_isMinimalLinearlyDependentCols _ v).mp hv).2
  have hli_iff : ∀ t : Set n,
      LinearIndependent ℝ (fun j : t ↦ fun i ↦ (M.map (Rat.cast : ℚ → ℝ)) i j) ↔
        LinearIndependent ℚ (fun j : t ↦ fun i ↦ M i j) := fun t ↦ by
    have heq : (fun j : t ↦ fun i ↦ (M.map (Rat.cast : ℚ → ℝ)) i j) =
        (fun j : t ↦ algebraMap ℚ ℝ ∘ fun i ↦ M i j) := by
      ext j i
      simp
    rw [heq, linearIndependent_algebraMap_comp_iff]
  have hcolsQ : IsMinimalLinearlyDependentCols M {j | v j ≠ 0} :=
    ⟨fun h ↦ hcolsR.1 ((hli_iff _).mpr h), fun t ht ↦ (hli_iff t).mp (hcolsR.2 t ht)⟩
  obtain ⟨v₀, hv₀, hsupp₀⟩ :=
    (isMinimalLinearlyDependentCols_iff_exists_isMinimalKernelVec M {j | v j ≠ 0}).mp hcolsQ
  let v₀R : n → ℝ := fun j ↦ (v₀ j : ℝ)
  have hv₀RM : (M.map (Rat.cast : ℚ → ℝ)).mulVec v₀R = 0 := by
    ext i
    have hi : (M.mulVec v₀) i = 0 := congr_fun hv₀.2.1 i
    simp only [mulVec, dotProduct] at hi
    simp only [mulVec, dotProduct, map_apply, Pi.zero_apply, v₀R]
    rw [← Rat.cast_zero, ← hi]
    push_cast
    rfl
  have hv₀Rsupp : {j | v₀R j ≠ 0} ⊆ {j | v j ≠ 0} := by
    rw [← hsupp₀]
    intro j hj
    exact Rat.cast_ne_zero.mp hj
  obtain ⟨c, hc⟩ := hv.eq_smul_of_mulVec_eq_zero hv₀RM hv₀Rsupp
  let S : ℚ := ∑ j, |v₀ j|
  have hSpos : 0 < S := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv₀.1
    exact lt_of_lt_of_le (abs_pos.mpr hj₀)
      (Finset.single_le_sum (f := fun j ↦ |v₀ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀))
  have hSR : (S : ℝ) = ∑ j, |v₀R j| := by
    simp [S, v₀R, Rat.cast_sum, Rat.cast_abs]
  have habsc : |c| = (S : ℝ) := by
    rw [hSR, hc]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, hnorm, mul_one]
  have hc_rat : ∃ c₀ : ℚ, c₀ ≠ 0 ∧ c = c₀ := by
    rcases eq_or_eq_neg_of_abs_eq habsc with rfl | rfl
    · exact ⟨S, hSpos.ne', rfl⟩
    · exact ⟨-S, neg_ne_zero.mpr hSpos.ne', (Rat.cast_neg S).symm⟩
  rcases hc_rat with ⟨c₀, hc₀, rfl⟩
  have hc₀R : (c₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc₀
  intro j
  refine ⟨v₀ j / c₀, ?_⟩
  have hj := congr_fun hc j
  simp only [v₀R, Pi.smul_apply, smul_eq_mul] at hj
  rw [Rat.cast_div, eq_div_iff hc₀R]
  linarith

/-- Rockafellar's conformal existence lemma for matrix kernels: every nonzero vector
$v \in \ker M$ over $\mathbb{R}$ admits a minimal-support kernel vector $u$ with support contained
in $\{j \mid v_j \neq 0\}$ that is strictly sign-concordant with $v$ on $\{j \mid u_j \neq 0\}$. -/
theorem exists_isMinimalKernelVec_sign_concordant {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) {v : n → ℝ} (hv0 : v ≠ 0) (hvM : M *ᵥ v = 0) :
    ∃ u : n → ℝ,
      M.IsMinimalKernelVec u ∧
        {j | u j ≠ 0} ⊆ {j | v j ≠ 0} ∧
        ∀ j, u j ≠ 0 → 0 < u j * v j := by
  classical
  suffices h : ∀ s : ℕ, ∀ v : n → ℝ,
      (Finset.univ.filter fun j ↦ v j ≠ 0).card = s → v ≠ 0 → M.mulVec v = 0 →
      ∃ u : n → ℝ,
        M.IsMinimalKernelVec u ∧
          {j | u j ≠ 0} ⊆ {j | v j ≠ 0} ∧
          ∀ j, u j ≠ 0 → 0 < u j * v j from
    h (Finset.univ.filter fun j ↦ v j ≠ 0).card v rfl hv0 hvM
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    classical
    intro v hs hv0 hvM
    by_cases hmin : M.IsMinimalKernelVec v
    · exact ⟨v, hmin, Set.Subset.rfl, fun j hj ↦ mul_self_pos.mpr hj⟩
    · rw [isMinimalKernelVec_def, not_and, not_and] at hmin
      have hnot := hmin hv0 hvM
      push Not at hnot
      rcases hnot with ⟨w₀, hw₀0, hw₀M, hw₀_sub, hw₀_ne⟩
      obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hw₀0
      have hvj₁ : v j₁ ≠ 0 := hw₀_sub hj₁
      let w : n → ℝ := if 0 < w₀ j₁ * v j₁ then w₀ else -w₀
      have hwM : M.mulVec w = 0 := by
        dsimp [w]
        split_ifs
        · exact hw₀M
        · rw [mulVec_neg, hw₀M, neg_zero]
      have hwsupp : {j | w j ≠ 0} = {j | w₀ j ≠ 0} := by
        dsimp [w]
        split_ifs <;> ext j <;> simp
      have hj₁pos : 0 < w j₁ * v j₁ := by
        dsimp [w]
        split_ifs with hpos
        · exact hpos
        · have hne : w₀ j₁ * v j₁ ≠ 0 := mul_ne_zero hj₁ hvj₁
          have hlt : w₀ j₁ * v j₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
          simp only [Pi.neg_apply, neg_mul]
          linarith
      let P : Finset n := Finset.univ.filter fun j ↦ 0 < w j * v j
      have hPne : P.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁pos⟩⟩
      let t : ℝ := (P.image fun j ↦ v j / w j).min' (hPne.image _)
      obtain ⟨jstar, hjstarP, htjstar⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (P.image fun j ↦ v j / w j) (hPne.image _))
      have htjstar' : t = v jstar / w jstar := htjstar.symm
      have hjstar_pos : 0 < w jstar * v jstar := (Finset.mem_filter.mp hjstarP).2
      have hwjstar : w jstar ≠ 0 := fun h ↦ by simp [h] at hjstar_pos
      have hvjstar : v jstar ≠ 0 := fun h ↦ by simp [h] at hjstar_pos
      have htpos : 0 < t := by
        rw [htjstar']
        have hmul : 0 < (v jstar / w jstar) * (w jstar * w jstar) := by
          have heq : (v jstar / w jstar) * (w jstar * w jstar) = w jstar * v jstar := by
            field_simp [hwjstar]
          rwa [heq]
        exact (pos_iff_pos_of_mul_pos hmul).mpr (mul_self_pos.mpr hwjstar)
      let v₁ : n → ℝ := v - t • w
      have hv₁_apply (j : n) : v₁ j = v j - t * w j := rfl
      have hv₁M : M.mulVec v₁ = 0 := by
        change M.mulVec (v - t • w) = 0
        rw [mulVec_sub, mulVec_smul, hvM, hwM, smul_zero, sub_zero]
      have hv₁_sub : {j | v₁ j ≠ 0} ⊆ {j | v j ≠ 0} := fun j hj ↦ by
        by_contra hvj
        have hvj0 : v j = 0 := not_not.mp hvj
        have hwj0 : w j = 0 := by
          by_contra hwj
          have hwj' : j ∈ {j | w₀ j ≠ 0} := hwsupp ▸ hwj
          exact hvj (hw₀_sub hwj')
        exact hj (by rw [hv₁_apply, hvj0, hwj0]; ring)
      have hjstar_zero : v₁ jstar = 0 := by
        rw [hv₁_apply, htjstar', div_mul_cancel₀ _ hwjstar, sub_self]
      have hv₁_ne : v₁ ≠ 0 := by
        have hex : ∃ y, v y ≠ 0 ∧ w₀ y = 0 := by
          by_contra! hall
          exact hw₀_ne (Set.Subset.antisymm hw₀_sub fun y hy ↦ hall y hy)
        rcases hex with ⟨y, hvy, hw₀y⟩
        have hwy : w y = 0 := by
          by_contra hne
          have hne' : y ∈ {j | w₀ j ≠ 0} := hwsupp ▸ hne
          exact hne' hw₀y
        intro h0
        have hv₁y : v₁ y = 0 := congr_fun h0 y
        rw [hv₁_apply, hwy, mul_zero, sub_zero] at hv₁y
        exact hvy hv₁y
      have hv₁_sign : ∀ j, v₁ j ≠ 0 → 0 < v₁ j * v j := by
        intro j hv₁j
        have hvj : v j ≠ 0 := hv₁_sub hv₁j
        have hid : v₁ j * v j = v j * v j - t * (w j * v j) := by
          rw [hv₁_apply]
          ring
        by_cases hwpos : 0 < w j * v j
        · have htle : t ≤ v j / w j :=
            Finset.min'_le _ _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwpos⟩))
          have hwj0 : w j ≠ 0 := fun h ↦ by simp [h] at hwpos
          have hmul : t * (w j * v j) ≤ (v j / w j) * (w j * v j) :=
            mul_le_mul_of_nonneg_right htle hwpos.le
          have hrhs : (v j / w j) * (w j * v j) = v j * v j := by
            field_simp [hwj0]
          have hnn : 0 ≤ v₁ j * v j := by linarith
          exact lt_of_le_of_ne hnn (mul_ne_zero hv₁j hvj).symm
        · have hle : w j * v j ≤ 0 := le_of_not_gt hwpos
          have h1 : 0 < v j * v j := mul_self_pos.mpr hvj
          have h2 : t * (w j * v j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hle
          linarith
      have hcard_lt : (Finset.univ.filter fun j ↦ v₁ j ≠ 0).card < s := by
        rw [← hs]
        refine Finset.card_lt_card (lt_of_le_of_ne ?_ ?_)
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv₁_sub (Finset.mem_filter.mp hj).2⟩
        · intro heq
          have hjmem : jstar ∈ Finset.univ.filter (fun j ↦ v₁ j ≠ 0) := by
            rw [heq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hvjstar⟩
          exact (Finset.mem_filter.mp hjmem).2 hjstar_zero
      obtain ⟨u, hu_min, hu_sub, hu_sign⟩ :=
        ih (Finset.univ.filter fun j ↦ v₁ j ≠ 0).card hcard_lt v₁ rfl hv₁_ne hv₁M
      refine ⟨u, hu_min, hu_sub.trans hv₁_sub, fun j huj ↦ ?_⟩
      have hv₁j : v₁ j ≠ 0 := hu_sub huj
      have hp1 : 0 < u j * v₁ j := hu_sign j huj
      have hp2 : 0 < v₁ j * v j := hv₁_sign j hv₁j
      have hprod : 0 < (u j * v j) * (v₁ j * v₁ j) := by
        have heq : (u j * v j) * (v₁ j * v₁ j) = (u j * v₁ j) * (v₁ j * v j) := by ring
        rw [heq]
        exact mul_pos hp1 hp2
      exact (pos_iff_pos_of_mul_pos hprod).mpr (mul_self_pos.mpr hv₁j)

/-- Conformal decomposition of a nonzero matrix kernel vector over $\mathbb{R}$: every nonzero
$v \in \ker M$ decomposes as a nonempty finite sum $v = \sum_{r=1}^k u_r$ of minimal-support kernel
vectors strictly sign-concordant with $v$ and satisfying $\sum_r |(u_r)_j| = |v_j|$ for each $j$.
-/
theorem exists_conformal_minimal_kernel_sum {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) {v : n → ℝ} (hv0 : v ≠ 0) (hvM : M *ᵥ v = 0) :
    ∃ (k : ℕ) (_ : 0 < k) (u : Fin k → (n → ℝ)),
      (∀ r, M.IsMinimalKernelVec (u r)) ∧
      (∀ r j, u r j ≠ 0 → 0 < u r j * v j) ∧
      (∑ r, u r) = v ∧
      (∀ j, ∑ r, |u r j| = |v j|) := by
  classical
  suffices h : ∀ s : ℕ, ∀ v : n → ℝ,
      (Finset.univ.filter fun j ↦ v j ≠ 0).card = s → v ≠ 0 → M.mulVec v = 0 →
      ∃ (k : ℕ) (_ : 0 < k) (u : Fin k → (n → ℝ)),
        (∀ r, M.IsMinimalKernelVec (u r)) ∧
        (∀ r j, u r j ≠ 0 → 0 < u r j * v j) ∧
        (∑ r, u r) = v ∧
        (∀ j, ∑ r, |u r j| = |v j|) from
    h (Finset.univ.filter fun j ↦ v j ≠ 0).card v rfl hv0 hvM
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    classical
    intro v hs hv0 hvM
    obtain ⟨u₀, hu₀_min, hu₀_sub, hu₀_sign⟩ :=
      exists_isMinimalKernelVec_sign_concordant M hv0 hvM
    let P : Finset n := Finset.univ.filter fun j ↦ u₀ j ≠ 0
    have hPne : P.Nonempty := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu₀_min.1
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    let t : ℝ := (P.image fun j ↦ v j / u₀ j).min' (hPne.image _)
    obtain ⟨jstar, hjstarP, htjstar⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (P.image fun j ↦ v j / u₀ j) (hPne.image _))
    have htjstar' : t = v jstar / u₀ jstar := htjstar.symm
    have hu₀jstar : u₀ jstar ≠ 0 := (Finset.mem_filter.mp hjstarP).2
    have htpos : 0 < t := by
      rw [htjstar']
      have hmul : 0 < (v jstar / u₀ jstar) * (u₀ jstar * u₀ jstar) := by
        have heq : (v jstar / u₀ jstar) * (u₀ jstar * u₀ jstar) = u₀ jstar * v jstar := by
          field_simp [hu₀jstar]
        rw [heq]
        exact hu₀_sign jstar hu₀jstar
      exact (pos_iff_pos_of_mul_pos hmul).mpr (mul_self_pos.mpr hu₀jstar)
    let c₁ : n → ℝ := t • u₀
    let v' : n → ℝ := v - c₁
    have hc₁_apply (j : n) : c₁ j = t * u₀ j := rfl
    have hv'_apply (j : n) : v' j = v j - c₁ j := rfl
    have hc₁_min : M.IsMinimalKernelVec c₁ := hu₀_min.smul htpos.ne'
    have hc₁_sign : ∀ j, c₁ j ≠ 0 → 0 < c₁ j * v j := fun j hcj ↦ by
      rw [hc₁_apply] at hcj ⊢
      have hu₀j : u₀ j ≠ 0 := right_ne_zero_of_mul hcj
      have hpos := hu₀_sign j hu₀j
      nlinarith
    have hv'_sub : ∀ j, v' j ≠ 0 → v j ≠ 0 := fun j hv'j hvj ↦ by
      have hcj : c₁ j = 0 := by
        by_contra hne
        have hpos := hc₁_sign j hne
        simp [hvj] at hpos
      exact hv'j (by rw [hv'_apply, hvj, hcj, sub_zero])
    have hv'_nonneg : ∀ j, 0 ≤ v' j * v j := fun j ↦ by
      by_cases hu₀j : u₀ j = 0
      · rw [hv'_apply, hc₁_apply, hu₀j, mul_zero, sub_zero]
        exact mul_self_nonneg (v j)
      · have htle : t ≤ v j / u₀ j :=
          Finset.min'_le _ _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu₀j⟩))
        have hpos : 0 < u₀ j * v j := hu₀_sign j hu₀j
        have hmul : t * (u₀ j * v j) ≤ (v j / u₀ j) * (u₀ j * v j) :=
          mul_le_mul_of_nonneg_right htle hpos.le
        have hrhs : (v j / u₀ j) * (u₀ j * v j) = v j * v j := by field_simp [hu₀j]
        have hid : v' j * v j = v j * v j - t * (u₀ j * v j) := by
          rw [hv'_apply, hc₁_apply]
          ring
        linarith
    have hl1_split : ∀ j, |c₁ j| + |v' j| = |v j| := fun j ↦ by
      by_cases hvj : v j = 0
      · have hcj : c₁ j = 0 := by
          by_contra hne
          have hpos := hc₁_sign j hne
          simp [hvj] at hpos
        have hv'j : v' j = 0 := by rw [hv'_apply, hvj, hcj, sub_zero]
        simp [hvj, hcj, hv'j]
      · have hcv : 0 ≤ c₁ j * v j := by
          by_cases hcj : c₁ j = 0
          · simp [hcj]
          · exact (hc₁_sign j hcj).le
        have hprod : 0 ≤ (c₁ j * v' j) * (v j * v j) := by
          have heq : (c₁ j * v' j) * (v j * v j) = (c₁ j * v j) * (v' j * v j) := by ring
          rw [heq]
          exact mul_nonneg hcv (hv'_nonneg j)
        have hcv' : 0 ≤ c₁ j * v' j :=
          nonneg_of_mul_nonneg_left hprod (mul_self_pos.mpr hvj)
        have hsumj : c₁ j + v' j = v j := by rw [hv'_apply]; ring
        rw [← hsumj, abs_add_eq_of_mul_nonneg_aux hcv']
    by_cases hv'0 : v' = 0
    · have hc₁_eq : c₁ = v := by
        ext j
        have hj : v j - c₁ j = 0 := congr_fun hv'0 j
        linarith
      refine ⟨1, Nat.zero_lt_one, fun _ ↦ v, ?_, ?_, ?_, ?_⟩
      · intro _; exact hc₁_eq ▸ hc₁_min
      · intro _ j hj; exact mul_self_pos.mpr hj
      · simp
      · intro j; simp
    · have hjstar_zero : v' jstar = 0 := by
        rw [hv'_apply, hc₁_apply, htjstar', div_mul_cancel₀ _ hu₀jstar, sub_self]
      have hvjstar : v jstar ≠ 0 := hu₀_sub hu₀jstar
      have hcard_lt : (Finset.univ.filter fun j ↦ v' j ≠ 0).card < s := by
        rw [← hs]
        refine Finset.card_lt_card (lt_of_le_of_ne ?_ ?_)
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv'_sub j (Finset.mem_filter.mp hj).2⟩
        · intro heq
          have hjmem : jstar ∈ Finset.univ.filter (fun j ↦ v' j ≠ 0) := by
            rw [heq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hvjstar⟩
          exact (Finset.mem_filter.mp hjmem).2 hjstar_zero
      have hv'M : M.mulVec v' = 0 := by
        change M.mulVec (v - c₁) = 0
        rw [mulVec_sub, hvM, hc₁_min.2.1, sub_zero]
      obtain ⟨k', hk', u', hu'_min, hu'_sign, hu'_sum, hu'_l1⟩ :=
        ih (Finset.univ.filter fun j ↦ v' j ≠ 0).card hcard_lt v' rfl hv'0 hv'M
      refine ⟨k' + 1, Nat.succ_pos k', Fin.cons c₁ u', ?_, ?_, ?_, ?_⟩
      · intro r
        exact Fin.cases hc₁_min (fun i ↦ hu'_min i) r
      · intro r
        refine Fin.cases hc₁_sign (fun i j hij ↦ ?_) r
        have hp1 : 0 < u' i j * v' j := hu'_sign i j hij
        have hv'j0 : v' j ≠ 0 := fun h ↦ by simp [h] at hp1
        have hvj0 : v j ≠ 0 := hv'_sub j hv'j0
        have hp2 : 0 < v' j * v j :=
          lt_of_le_of_ne (hv'_nonneg j) (mul_ne_zero hv'j0 hvj0).symm
        have hprod : 0 < (u' i j * v j) * (v' j * v' j) := by
          have heq : (u' i j * v j) * (v' j * v' j) = (u' i j * v' j) * (v' j * v j) := by ring
          rw [heq]
          exact mul_pos hp1 hp2
        exact (pos_iff_pos_of_mul_pos hprod).mpr (mul_self_pos.mpr hv'j0)
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hu'_sum, v', add_sub_cancel]
      · intro j
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hu'_l1 j, hl1_split j]

end Matrix

/-! ### 2. Navada's uniqueness, conformal decomposition, and finite attainment -/

namespace Finsupp

section NavadaDecomposition

variable {n : ℕ} {X : Fin n → Type*}

private def cycleIncidenceMatrix [∀ i, DecidableEq (X i)] (p : Finset (∀ i, X i)) :
    Matrix (Σ i : Fin n, {ξ : X i // ξ ∈ p.image (fun x ↦ x i)}) p ℚ :=
  fun r x ↦ if x.1 r.1 = r.2.1 then 1 else 0

private theorem isMinimalKernelVec_cycleIncidenceMatrix [∀ i, DecidableEq (X i)]
    {p : Finset (∀ i, X i)} (hp : IsMinimalProjectionCycle p)
    {w₀ : (∀ i, X i) →₀ ℝ} (hw₀ : IsMarginalZero w₀) (hsupp₀ : w₀.support = p) :
    Matrix.IsMinimalKernelVec
      ((cycleIncidenceMatrix p).map (Rat.cast : ℚ → ℝ)) (fun x : p ↦ w₀ x.1) ∧
    ∀ w : (∀ i, X i) →₀ ℝ, IsMarginalZero w →
      (w.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) →
      ((cycleIncidenceMatrix p).map (Rat.cast : ℚ → ℝ)).mulVec (fun x : p ↦ w x.1) = 0 := by
  classical
  have hM_apply (r : Σ i : Fin n, {ξ : X i // ξ ∈ p.image (fun x ↦ x i)}) (x : p) :
      ((cycleIncidenceMatrix p).map (Rat.cast : ℚ → ℝ)) r x = if x.1 r.1 = r.2.1 then 1 else 0 := by
    change Rat.cast (if x.1 r.1 = r.2.1 then (1 : ℚ) else 0) = _
    split_ifs <;> simp
  have hmul_of_marg (w : (∀ i, X i) →₀ ℝ) (hw : IsMarginalZero w)
      (hsupp : (w.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i))) :
      ((cycleIncidenceMatrix p).map (Rat.cast : ℚ → ℝ)).mulVec (fun x : p ↦ w x.1) = 0 := by
    ext ⟨i, ⟨ξ, _⟩⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hM_apply]
    have hsum := hw.sum_filter_eq_zero i p hsupp ξ
    rw [Finset.univ_eq_attach]
    refine Eq.trans ?_ hsum
    rw [Finset.sum_filter, ← Finset.sum_attach p]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  refine ⟨⟨?_, hmul_of_marg w₀ hw₀ (by rw [hsupp₀]), ?_⟩, hmul_of_marg⟩
  · intro hv0
    have hw₀0 : w₀ = 0 := by
      ext y
      by_cases hy : y ∈ p
      · exact congr_fun hv0 ⟨y, hy⟩
      · exact notMem_support_iff.mp (by rw [hsupp₀]; exact hy)
    rw [hw₀0, support_zero] at hsupp₀
    exact not_isProjectionCycle_empty (hsupp₀ ▸ hp.isProjectionCycle)
  · intro u hu0 huM _
    let fu : (∀ i, X i) →₀ ℝ := ∑ x ∈ p.attach, single x.1 (u x)
    have hcoe (y : ∀ i, X i) : fu y = if hy : y ∈ p then u ⟨y, hy⟩ else 0 := by
      have hsum_apply (s : Finset p) :
          (∑ x ∈ s, single x.1 (u x)) y = ∑ x ∈ s, single x.1 (u x) y := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      change (∑ x ∈ p.attach, single x.1 (u x)) y = _
      rw [hsum_apply]
      split_ifs with hy
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_attach p ⟨y, hy⟩)]
        have hhead : single y (u ⟨y, hy⟩) y = u ⟨y, hy⟩ := by simp
        have htail : ∑ x ∈ p.attach.erase ⟨y, hy⟩, single x.1 (u x) y = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [single_apply]
          split_ifs with hxy
          · exact False.elim ((Finset.ne_of_mem_erase hx) (Subtype.ext hxy))
          · rfl
        rw [hhead, htail, add_zero]
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [single_apply]
        split_ifs with hxy
        · exact False.elim (hy (hxy ▸ x.2))
        · rfl
    have hfu_supp : (fu.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) := fun y hy ↦ by
      rw [Finset.mem_coe]
      by_contra hyp
      have h0 : fu y = 0 := by simp [hcoe, hyp]
      exact (mem_support_iff.mp hy) h0
    have hfu_marg : IsMarginalZero fu := by
      rw [isMarginalZero_iff_sum_filter p hfu_supp]
      intro i ξ
      by_cases hξ : ξ ∈ p.image (fun x ↦ x i)
      · have hr := congr_fun huM ⟨i, ⟨ξ, hξ⟩⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hM_apply] at hr
        rw [← hr, Finset.sum_filter, ← Finset.sum_attach p, Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hcoe]
        simp only [x.2, ↓reduceDIte]
        split_ifs <;> simp
      · refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        exact False.elim (hξ (Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩))
    have hfu0 : fu ≠ 0 := by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu0
      intro h
      have h0 : fu x₀.1 = 0 := by simp [h]
      rw [hcoe] at h0
      simp only [x₀.2, ↓reduceDIte] at h0
      exact hx₀ h0
    have hfu_cyc : IsProjectionCycle fu.support :=
      (isProjectionCycle_def _).mpr ⟨fu, (isProjCycleVec_def _).mpr ⟨hfu0, hfu_marg⟩, rfl⟩
    have heqp : fu.support = p := ((isMinimalProjectionCycle_def _).mp hp).2 _ hfu_cyc hfu_supp
    ext x
    simp only [Set.mem_ofPred_eq]
    have hx₀ : w₀ x.1 ≠ 0 := mem_support_iff.mp (by rw [hsupp₀]; exact x.2)
    have hxu : u x ≠ 0 := by
      have hmem : x.1 ∈ fu.support := by rw [heqp]; exact x.2
      have hne := mem_support_iff.mp hmem
      rw [hcoe] at hne
      simpa [x.2] using hne
    exact iff_of_true hxu hx₀

/-- On a minimal projection cycle $p$, every marginal-zero weight vector supported in $p$ is a
scalar multiple of any fixed projection cycle-vector with exact support $p$. -/
theorem IsMinimalProjectionCycle.eq_smul_of_subset {p : Finset (∀ i, X i)}
    (hp : IsMinimalProjectionCycle p) {w₀ w : (∀ i, X i) →₀ ℝ}
    (hw₀ : IsMarginalZero w₀) (hsupp₀ : w₀.support = p)
    (hw : IsMarginalZero w) (hsupp : (w.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i))) :
    ∃ c : ℝ, w = c • w₀ := by
  classical
  obtain ⟨hv₀_min, hmul⟩ := isMinimalKernelVec_cycleIncidenceMatrix hp hw₀ hsupp₀
  have hvM := hmul w hw hsupp
  have hvsupp : {x : p | w x.1 ≠ 0} ⊆ {x : p | w₀ x.1 ≠ 0} := fun x _ ↦
    mem_support_iff.mp (by rw [hsupp₀]; exact x.2)
  obtain ⟨c, hc⟩ := hv₀_min.eq_smul_of_mulVec_eq_zero hvM hvsupp
  refine ⟨c, ?_⟩
  ext y
  by_cases hy : y ∈ p
  · exact congr_fun hc ⟨y, hy⟩
  · have hwy : w y = 0 := by
      by_contra hne
      exact hy (hsupp (mem_support_iff.mpr hne))
    have hw₀y : w₀ y = 0 := notMem_support_iff.mp (by rw [hsupp₀]; exact hy)
    simp [hwy, hw₀y]

/-- Any two orthonormal projection cycle-vectors supported inside a minimal projection cycle
agree up to sign whenever one has full support on that cycle. -/
theorem IsMinimalProjectionCycle.eq_or_eq_neg_of_isOrthonormal {p : Finset (∀ i, X i)}
    (hp : IsMinimalProjectionCycle p) {u₀ u₁ : (∀ i, X i) →₀ ℝ}
    (hu₀ : IsOrthonormalProjCycleVec u₀) (hsupp₀ : u₀.support = p)
    (hu₁ : IsOrthonormalProjCycleVec u₁)
    (hsupp₁ : (u₁.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i))) :
    u₁ = u₀ ∨ u₁ = -u₀ := by
  obtain ⟨c, rfl⟩ :=
    hp.eq_smul_of_subset hu₀.isProjCycleVec.isMarginalZero hsupp₀
      hu₁.isProjCycleVec.isMarginalZero hsupp₁
  have hnorm : |c| = 1 := by
    have h := hu₁.projCycleL1Norm_eq_one
    rwa [projCycleL1Norm_smul, hu₀.projCycleL1Norm_eq_one, mul_one] at h
  rcases eq_or_eq_neg_of_abs_eq hnorm with rfl | rfl
  · exact Or.inl (one_smul ℝ u₀)
  · exact Or.inr (neg_one_smul ℝ u₀)

/-- Every minimal projection cycle $p$ admits an orthonormal projection cycle-vector $u_0$ with
exact support $p$ whose weights all belong to $\mathbb{Q}$, and any orthonormal projection
cycle-vector supported in $p$ equals $u_0$ or $-u_0$. -/
theorem IsMinimalProjectionCycle.exists_orthonormal_rat {p : Finset (∀ i, X i)}
    (hp : IsMinimalProjectionCycle p) :
    ∃ u₀ : (∀ i, X i) →₀ ℝ,
      IsOrthonormalProjCycleVec u₀ ∧ u₀.support = p ∧ (∀ x, ∃ q : ℚ, u₀ x = q) ∧
        ∀ u₁, IsOrthonormalProjCycleVec u₁ →
          (u₁.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) → u₁ = u₀ ∨ u₁ = -u₀ := by
  classical
  obtain ⟨w, hw, hsupp⟩ := (isProjectionCycle_def _).mp hp.isProjectionCycle
  let u₀ := (projCycleL1Norm w)⁻¹ • w
  have hpos : 0 < projCycleL1Norm w := projCycleL1Norm_pos_iff.mpr hw.ne_zero
  have hu₀_orth : IsOrthonormalProjCycleVec u₀ := hw.isOrthonormalProjCycleVec_normalize
  have hu₀_supp : u₀.support = p := by
    rw [support_smul_eq (inv_ne_zero hpos.ne'), hsupp]
  refine ⟨u₀, hu₀_orth, hu₀_supp, ?_, fun u₁ hu₁ hsub ↦
    hp.eq_or_eq_neg_of_isOrthonormal hu₀_orth hu₀_supp hu₁ hsub⟩
  obtain ⟨hv_min, _⟩ :=
    isMinimalKernelVec_cycleIncidenceMatrix hp hu₀_orth.isProjCycleVec.isMarginalZero hu₀_supp
  have hv_norm : ∑ x : p, |u₀ x.1| = 1 := by
    have h := hu₀_orth.projCycleL1Norm_eq_one
    rw [projCycleL1Norm_eq_sum_support, hu₀_supp, ← Finset.sum_attach p] at h
    exact h
  have hrat := hv_min.exists_rat_of_sum_abs_eq_one hv_norm
  intro y
  by_cases hy : y ∈ p
  · exact hrat ⟨y, hy⟩
  · have hu₀y : u₀ y = 0 := notMem_support_iff.mp (by rw [hu₀_supp]; exact hy)
    exact ⟨0, by simp [hu₀y]⟩

/-- Rockafellar's conformal existence lemma for projection cycle-vectors: every projection
cycle-vector $w$ admits a minimal projection cycle-vector $u$ with $\mathrm{supp}(u) \subseteq
\mathrm{supp}(w)$ that is strictly sign-concordant with $w$ on $\mathrm{supp}(u)$. -/
theorem IsProjCycleVec.exists_isMinimalProjCycleVec_sign_concordant {w : (∀ i, X i) →₀ ℝ}
    (hw : IsProjCycleVec w) :
    ∃ u : (∀ i, X i) →₀ ℝ,
      IsMinimalProjCycleVec u ∧
        (u.support : Set (∀ i, X i)) ⊆ (w.support : Set (∀ i, X i)) ∧
        ∀ x ∈ u.support, 0 < u x * w x := by
  classical
  suffices h : ∀ k : ℕ, ∀ w : (∀ i, X i) →₀ ℝ, w.support.card = k → IsProjCycleVec w →
      ∃ u : (∀ i, X i) →₀ ℝ,
        IsMinimalProjCycleVec u ∧
          (u.support : Set (∀ i, X i)) ⊆ (w.support : Set (∀ i, X i)) ∧
          ∀ x ∈ u.support, 0 < u x * w x from
    h w.support.card w rfl hw
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    classical
    intro w hk hw
    by_cases hmin : IsMinimalProjectionCycle w.support
    · exact ⟨w, (isMinimalProjCycleVec_def _).mpr ⟨hw, hmin⟩, Set.Subset.rfl,
        fun x hx ↦ mul_self_pos.mpr (mem_support_iff.mp hx)⟩
    · rw [isMinimalProjectionCycle_def, not_and] at hmin
      have hnot := hmin hw.isProjectionCycle_support
      push Not at hnot
      rcases hnot with ⟨q, hq_cyc, hqsub, hqne⟩
      obtain ⟨v₀, hv₀, rfl⟩ := (isProjectionCycle_def _).mp hq_cyc
      obtain ⟨x₁, hx₁⟩ := support_nonempty_iff.mpr hv₀.ne_zero
      have hwx₁ : w x₁ ≠ 0 := mem_support_iff.mp (hqsub hx₁)
      have hvx₁ : v₀ x₁ ≠ 0 := mem_support_iff.mp hx₁
      let v : (∀ i, X i) →₀ ℝ := if 0 < v₀ x₁ * w x₁ then v₀ else -v₀
      have hv : IsProjCycleVec v := by
        dsimp [v]
        split_ifs
        · exact hv₀
        · exact hv₀.neg
      have hvsupp : v.support = v₀.support := by
        dsimp [v]
        split_ifs <;> simp
      have hx₁pos : 0 < v x₁ * w x₁ := by
        dsimp [v]
        split_ifs with hpos
        · exact hpos
        · have hne : v₀ x₁ * w x₁ ≠ 0 := mul_ne_zero hvx₁ hwx₁
          have hlt : v₀ x₁ * w x₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
          simp only [coe_neg, Pi.neg_apply, neg_mul]
          linarith
      let P := v.support.filter (fun x ↦ 0 < v x * w x)
      have hPne : P.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨hvsupp ▸ hx₁, hx₁pos⟩⟩
      let t : ℝ := (P.image (fun x ↦ w x / v x)).min' (hPne.image _)
      obtain ⟨xstar, hxstarP, htxstar⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (P.image (fun x ↦ w x / v x)) (hPne.image _))
      have htxstar' : t = w xstar / v xstar := htxstar.symm
      have hxstar_pos : 0 < v xstar * w xstar := (Finset.mem_filter.mp hxstarP).2
      have hvxstar : v xstar ≠ 0 := mem_support_iff.mp (Finset.mem_filter.mp hxstarP).1
      have htpos : 0 < t := by
        rw [htxstar']
        have hmul : 0 < (w xstar / v xstar) * (v xstar * v xstar) := by
          have heq : (w xstar / v xstar) * (v xstar * v xstar) = v xstar * w xstar := by
            field_simp [hvxstar]
          rwa [heq]
        exact (pos_iff_pos_of_mul_pos hmul).mpr (mul_self_pos.mpr hvxstar)
      let w₁ := w - t • v
      have hw₁_apply (x : ∀ i, X i) : w₁ x = w x - t * v x := by
        change (w - t • v) x = w x - t * v x
        simp
      have hw₁_marg : IsMarginalZero w₁ := hw.isMarginalZero.sub (hv.isMarginalZero.smul t)
      have hw₁_sub : w₁.support ⊆ w.support := fun x hx ↦ by
        by_contra hxw
        have hwx : w x = 0 := notMem_support_iff.mp hxw
        have hvx : v x = 0 := by
          by_contra hvx0
          exact hxw (hqsub (hvsupp ▸ mem_support_iff.mpr hvx0))
        exact (mem_support_iff.mp hx) (by rw [hw₁_apply, hwx, hvx]; ring)
      have hxstar_not : xstar ∉ w₁.support := by
        rw [notMem_support_iff, hw₁_apply, htxstar', div_mul_cancel₀ _ hvxstar, sub_self]
      have hxstar_w : xstar ∈ w.support :=
        hqsub (hvsupp ▸ (Finset.mem_filter.mp hxstarP).1)
      have hw₁_ne : w₁ ≠ 0 := by
        have hssub : v₀.support ⊂ w.support :=
          lt_of_le_of_ne (Finset.coe_subset.mp hqsub) hqne
        obtain ⟨y, hyw, hyv⟩ := Finset.exists_of_ssubset hssub
        intro h0
        have hwy : w₁ y = 0 := by simp [h0]
        have hvy : v y = 0 := notMem_support_iff.mp (hvsupp ▸ hyv)
        rw [hw₁_apply, hvy, mul_zero, sub_zero] at hwy
        exact (mem_support_iff.mp hyw) hwy
      have hw₁_sign : ∀ x ∈ w₁.support, 0 < w₁ x * w x := by
        intro x hx
        have hw₁x : w₁ x ≠ 0 := mem_support_iff.mp hx
        have hwx : w x ≠ 0 := mem_support_iff.mp (hw₁_sub hx)
        have hid : w₁ x * w x = w x * w x - t * (v x * w x) := by
          rw [hw₁_apply]
          ring
        by_cases hvpos : 0 < v x * w x
        · have hvx0 : v x ≠ 0 := fun h ↦ by simp [h] at hvpos
          have htle : t ≤ w x / v x :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hvx0, hvpos⟩))
          have hmul : t * (v x * w x) ≤ (w x / v x) * (v x * w x) :=
            mul_le_mul_of_nonneg_right htle hvpos.le
          have hrhs : (w x / v x) * (v x * w x) = w x * w x := by
            field_simp [hvx0]
          have hnn : 0 ≤ w₁ x * w x := by linarith
          exact lt_of_le_of_ne hnn (mul_ne_zero hw₁x hwx).symm
        · have hle : v x * w x ≤ 0 := le_of_not_gt hvpos
          have h1 : 0 < w x * w x := mul_self_pos.mpr hwx
          have h2 : t * (v x * w x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hle
          linarith
      have hcard_lt : w₁.support.card < k := by
        rw [← hk]
        exact Finset.card_lt_card
          (lt_of_le_of_ne hw₁_sub fun heq ↦ hxstar_not (heq ▸ hxstar_w))
      obtain ⟨u, hu_min, hu_sub, hu_sign⟩ :=
        ih w₁.support.card hcard_lt w₁ rfl ((isProjCycleVec_def _).mpr ⟨hw₁_ne, hw₁_marg⟩)
      refine ⟨u, hu_min, hu_sub.trans (Finset.coe_subset.mpr hw₁_sub), fun x hx ↦ ?_⟩
      have hx₁ : x ∈ w₁.support := hu_sub hx
      have hp1 : 0 < u x * w₁ x := hu_sign x hx
      have hp2 : 0 < w₁ x * w x := hw₁_sign x hx₁
      have hw₁x0 : w₁ x ≠ 0 := mem_support_iff.mp hx₁
      have hprod : 0 < (u x * w x) * (w₁ x * w₁ x) := by
        have heq : (u x * w x) * (w₁ x * w₁ x) = (u x * w₁ x) * (w₁ x * w x) := by ring
        rw [heq]
        exact mul_pos hp1 hp2
      exact (pos_iff_pos_of_mul_pos hprod).mpr (mul_self_pos.mpr hw₁x0)

/-- Conformal decomposition of a projection cycle-vector: every projection cycle-vector $w$ is a
nonempty finite sum $w = \sum_{r=1}^m u_r$ of minimal projection cycle-vectors supported in
$\mathrm{supp}(w)$, strictly sign-concordant with $w$, and satisfying $\sum_r \|u_r\|_1 = \|w\|_1$.
-/
theorem IsProjCycleVec.exists_conformal_minimal_sum {w : (∀ i, X i) →₀ ℝ}
    (hw : IsProjCycleVec w) :
    ∃ (m : ℕ) (_ : 0 < m) (u : Fin m → ((∀ i, X i) →₀ ℝ)),
      (∀ r, IsMinimalProjCycleVec (u r)) ∧
      (∀ r, ((u r).support : Set (∀ i, X i)) ⊆ (w.support : Set (∀ i, X i))) ∧
      (∀ r, ∀ x ∈ (u r).support, 0 < u r x * w x) ∧
      (∑ r, u r) = w ∧
      (∑ r, projCycleL1Norm (u r)) = projCycleL1Norm w := by
  classical
  suffices h : ∀ k : ℕ, ∀ w : (∀ i, X i) →₀ ℝ, w.support.card = k → IsProjCycleVec w →
      ∃ (m : ℕ) (_ : 0 < m) (u : Fin m → ((∀ i, X i) →₀ ℝ)),
        (∀ r, IsMinimalProjCycleVec (u r)) ∧
        (∀ r, ((u r).support : Set (∀ i, X i)) ⊆ (w.support : Set (∀ i, X i))) ∧
        (∀ r, ∀ x ∈ (u r).support, 0 < u r x * w x) ∧
        (∑ r, u r) = w ∧
        (∑ r, projCycleL1Norm (u r)) = projCycleL1Norm w from
    h w.support.card w rfl hw
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    classical
    intro w hk hw
    obtain ⟨u₀, hu₀_min, hu₀_sub, hu₀_sign⟩ := hw.exists_isMinimalProjCycleVec_sign_concordant
    have hu₀_ne : u₀.support.Nonempty := support_nonempty_iff.mpr hu₀_min.isProjCycleVec.ne_zero
    let t : ℝ := (u₀.support.image (fun x ↦ w x / u₀ x)).min' (hu₀_ne.image _)
    obtain ⟨xstar, hxstar_u₀, htxstar⟩ := Finset.mem_image.mp
      (Finset.min'_mem (u₀.support.image (fun x ↦ w x / u₀ x)) (hu₀_ne.image _))
    have htxstar' : t = w xstar / u₀ xstar := htxstar.symm
    have hu₀xstar : u₀ xstar ≠ 0 := mem_support_iff.mp hxstar_u₀
    have htpos : 0 < t := by
      rw [htxstar']
      have hmul : 0 < (w xstar / u₀ xstar) * (u₀ xstar * u₀ xstar) := by
        have heq : (w xstar / u₀ xstar) * (u₀ xstar * u₀ xstar) = u₀ xstar * w xstar := by
          field_simp [hu₀xstar]
        rw [heq]
        exact hu₀_sign xstar hxstar_u₀
      exact (pos_iff_pos_of_mul_pos hmul).mpr (mul_self_pos.mpr hu₀xstar)
    let c₁ := t • u₀
    let w' := w - c₁
    have hc₁_apply (x : ∀ i, X i) : c₁ x = t * u₀ x := by
      change (t • u₀) x = t * u₀ x
      simp
    have hw'_apply (x : ∀ i, X i) : w' x = w x - c₁ x := by
      change (w - c₁) x = w x - c₁ x
      simp
    have hc₁_min : IsMinimalProjCycleVec c₁ := hu₀_min.smul htpos.ne'
    have hc₁_supp : c₁.support = u₀.support := support_smul_eq htpos.ne'
    have hc₁_sub : (c₁.support : Set (∀ i, X i)) ⊆ (w.support : Set (∀ i, X i)) :=
      hc₁_supp ▸ hu₀_sub
    have hc₁_sign : ∀ x ∈ c₁.support, 0 < c₁ x * w x := fun x hx ↦ by
      rw [hc₁_apply]
      have hpos := hu₀_sign x (hc₁_supp ▸ hx)
      nlinarith
    have hw'_sub : w'.support ⊆ w.support := fun x hx ↦ by
      by_contra hxw
      have hwx : w x = 0 := notMem_support_iff.mp hxw
      have hc₁x : c₁ x = 0 := notMem_support_iff.mp fun hc ↦ hxw (hc₁_sub hc)
      exact (mem_support_iff.mp hx) (by rw [hw'_apply, hwx, hc₁x, sub_zero])
    have hw'_nonneg : ∀ x, 0 ≤ w' x * w x := fun x ↦ by
      by_cases hxu : x ∈ u₀.support
      · have htle : t ≤ w x / u₀ x :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxu)
        have hpos : 0 < u₀ x * w x := hu₀_sign x hxu
        have hu₀x : u₀ x ≠ 0 := mem_support_iff.mp hxu
        have hmul : t * (u₀ x * w x) ≤ (w x / u₀ x) * (u₀ x * w x) :=
          mul_le_mul_of_nonneg_right htle hpos.le
        have hrhs : (w x / u₀ x) * (u₀ x * w x) = w x * w x := by field_simp [hu₀x]
        have hid : w' x * w x = w x * w x - t * (u₀ x * w x) := by
          rw [hw'_apply, hc₁_apply]
          ring
        linarith
      · have hu₀x : u₀ x = 0 := notMem_support_iff.mp hxu
        rw [hw'_apply, hc₁_apply, hu₀x, mul_zero, sub_zero]
        exact mul_self_nonneg (w x)
    have hl1_split : projCycleL1Norm c₁ + projCycleL1Norm w' = projCycleL1Norm w := by
      have hsum_eq (v : (∀ i, X i) →₀ ℝ) (hv : v.support ⊆ w.support) :
          projCycleL1Norm v = ∑ x ∈ w.support, |v x| := by
        rw [projCycleL1Norm_eq_sum_support]
        exact Finset.sum_subset hv fun x _ hnot ↦ by simp [notMem_support_iff.mp hnot]
      rw [hsum_eq c₁ (Finset.coe_subset.mp hc₁_sub), hsum_eq w' hw'_sub,
        projCycleL1Norm_eq_sum_support, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hxw ↦ ?_
      have hwx : w x ≠ 0 := mem_support_iff.mp hxw
      have hc₁w : 0 ≤ c₁ x * w x := by
        by_cases hxc : x ∈ c₁.support
        · exact (hc₁_sign x hxc).le
        · simp [notMem_support_iff.mp hxc]
      have hprod : 0 ≤ (c₁ x * w' x) * (w x * w x) := by
        have heq : (c₁ x * w' x) * (w x * w x) = (c₁ x * w x) * (w' x * w x) := by ring
        rw [heq]
        exact mul_nonneg hc₁w (hw'_nonneg x)
      have hcw' : 0 ≤ c₁ x * w' x :=
        nonneg_of_mul_nonneg_left hprod (mul_self_pos.mpr hwx)
      have hsumx : c₁ x + w' x = w x := by rw [hw'_apply]; ring
      rw [← hsumx, abs_add_eq_of_mul_nonneg_aux hcw']
    by_cases hw'0 : w' = 0
    · have hc₁_eq : c₁ = w := by
        ext x
        have hx : w x - c₁ x = 0 := by rw [← hw'_apply, hw'0, zero_apply]
        linarith
      refine ⟨1, Nat.zero_lt_one, fun _ ↦ w, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact hc₁_eq ▸ hc₁_min
      · intro _; exact Set.Subset.rfl
      · intro _ x hx; exact mul_self_pos.mpr (mem_support_iff.mp hx)
      · simp
      · simp
    · have hxstar_not : xstar ∉ w'.support := by
        rw [notMem_support_iff, hw'_apply, hc₁_apply, htxstar', div_mul_cancel₀ _ hu₀xstar,
          sub_self]
      have hcard_lt : w'.support.card < k := by
        rw [← hk]
        exact Finset.card_lt_card
          (lt_of_le_of_ne hw'_sub fun heq ↦ hxstar_not (heq ▸ hu₀_sub hxstar_u₀))
      have hw'_cyc : IsProjCycleVec w' :=
        (isProjCycleVec_def _).mpr
          ⟨hw'0, hw.isMarginalZero.sub hc₁_min.isProjCycleVec.isMarginalZero⟩
      obtain ⟨m', hm', u', hu'_min, hu'_sub, hu'_sign, hu'_sum, hu'_l1⟩ :=
        ih w'.support.card hcard_lt w' rfl hw'_cyc
      refine ⟨m' + 1, Nat.succ_pos m', Fin.cons c₁ u', ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        exact Fin.cases hc₁_min (fun i ↦ hu'_min i) r
      · intro r
        exact Fin.cases hc₁_sub (fun i ↦ (hu'_sub i).trans (Finset.coe_subset.mpr hw'_sub)) r
      · intro r
        refine Fin.cases hc₁_sign (fun i x hx ↦ ?_) r
        have hxw' : x ∈ w'.support := hu'_sub i hx
        have hp1 : 0 < u' i x * w' x := hu'_sign i x hx
        have hw'x0 : w' x ≠ 0 := mem_support_iff.mp hxw'
        have hwx0 : w x ≠ 0 := mem_support_iff.mp (hw'_sub hxw')
        have hp2 : 0 < w' x * w x :=
          lt_of_le_of_ne (hw'_nonneg x) (mul_ne_zero hw'x0 hwx0).symm
        have hprod : 0 < (u' i x * w x) * (w' x * w' x) := by
          have heq : (u' i x * w x) * (w' x * w' x) = (u' i x * w' x) * (w' x * w x) := by ring
          rw [heq]
          exact mul_pos hp1 hp2
        exact (pos_iff_pos_of_mul_pos hprod).mpr (mul_self_pos.mpr hw'x0)
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hu'_sum, w', add_sub_cancel]
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hu'_l1, hl1_split]

/-- Navada's conical reduction theorem: for every projection cycle-vector $w$ and real-valued
function $f$, there exists a minimal projection cycle-vector $u$ with $\mathrm{supp}(u) \subseteq
\mathrm{supp}(w)$ that is sign-concordant with $w$ and satisfies
$\mathrm{golombRatio}(w, f) \le \mathrm{golombRatio}(u, f)$. -/
theorem IsProjCycleVec.exists_isMinimalProjCycleVec_golombRatio_le {w : (∀ i, X i) →₀ ℝ}
    (hw : IsProjCycleVec w) (f : (∀ i, X i) → ℝ) :
    ∃ u : (∀ i, X i) →₀ ℝ,
      IsMinimalProjCycleVec u ∧
        (u.support : Set (∀ i, X i)) ⊆ (w.support : Set (∀ i, X i)) ∧
        (∀ x ∈ u.support, 0 < u x * w x) ∧
        golombRatio w f ≤ golombRatio u f := by
  obtain ⟨m, hm, u, hu_min, hu_sub, hu_sign, hu_sum, hu_l1⟩ := hw.exists_conformal_minimal_sum
  by_contra! hall
  have hlt : ∀ r : Fin m, projCyclePairing (u r) f < golombRatio w f * projCycleL1Norm (u r) := by
    intro r
    have hpos : 0 < projCycleL1Norm (u r) :=
      projCycleL1Norm_pos_iff.mpr (hu_min r).isProjCycleVec.ne_zero
    have hr := hall (u r) (hu_min r) (hu_sub r) (hu_sign r)
    rwa [golombRatio_def (u r) f, div_lt_iff₀ hpos] at hr
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ r : Fin m, projCyclePairing (u r) f <
      ∑ r : Fin m, golombRatio w f * projCycleL1Norm (u r) :=
    Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ hlt r
  rw [← projCyclePairing_sum_left, hu_sum, ← Finset.mul_sum, hu_l1] at hsum_lt
  have hw_pos : 0 < projCycleL1Norm w := projCycleL1Norm_pos_iff.mpr hw.ne_zero
  rw [golombRatio_def w f, div_mul_cancel₀ _ hw_pos.ne'] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- On any finite set $S \subseteq \prod_{i=1}^n X_i$, there exists a finite set $F$ of rational
orthonormal minimal projection cycle-vectors supported in $S$ containing every orthonormal minimal
projection cycle-vector supported in $S$. -/
theorem exists_finset_orthonormal_minimal_supported (S : Finset (∀ i, X i)) :
    ∃ F : Finset ((∀ i, X i) →₀ ℝ),
      (∀ u ∈ F, IsMinimalProjCycleVec u ∧ IsOrthonormalProjCycleVec u ∧
        (u.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧ ∀ x, ∃ q : ℚ, u x = q) ∧
      ∀ v, IsMinimalProjCycleVec v → IsOrthonormalProjCycleVec v →
        (v.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) → v ∈ F := by
  classical
  let P0 : Finset (Finset (∀ i, X i)) := S.powerset.filter fun p ↦ IsMinimalProjectionCycle p
  let P := P0.attach
  let rep (q : {p // p ∈ P0}) : (∀ i, X i) →₀ ℝ :=
    (Finset.mem_filter.mp q.2).2.exists_orthonormal_rat.choose
  have hrep (q : {p // p ∈ P0}) :
      IsOrthonormalProjCycleVec (rep q) ∧ (rep q).support = q.1 ∧
        (∀ x, ∃ r : ℚ, rep q x = r) ∧
        ∀ u₁, IsOrthonormalProjCycleVec u₁ →
          (u₁.support : Set (∀ i, X i)) ⊆ (q.1 : Set (∀ i, X i)) →
          u₁ = rep q ∨ u₁ = -rep q :=
    (Finset.mem_filter.mp q.2).2.exists_orthonormal_rat.choose_spec
  let F : Finset ((∀ i, X i) →₀ ℝ) := P.image rep ∪ P.image (fun q ↦ -rep q)
  refine ⟨F, ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hu
    rcases hu with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩
    · obtain ⟨hq_pow, hq_min⟩ := Finset.mem_filter.mp q.2
      obtain ⟨horth, hsupp, hrat, _⟩ := hrep q
      have hmin : IsMinimalProjCycleVec (rep q) :=
        (isMinimalProjCycleVec_def _).mpr ⟨horth.isProjCycleVec, hsupp ▸ hq_min⟩
      exact ⟨hmin, horth, hsupp ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hq_pow), hrat⟩
    · obtain ⟨hq_pow, hq_min⟩ := Finset.mem_filter.mp q.2
      obtain ⟨horth, hsupp, hrat, _⟩ := hrep q
      have hmin0 : IsMinimalProjCycleVec (rep q) :=
        (isMinimalProjCycleVec_def _).mpr ⟨horth.isProjCycleVec, hsupp ▸ hq_min⟩
      refine ⟨hmin0.neg, horth.neg, ?_, fun x ↦ ?_⟩
      · rw [support_neg, hsupp]
        exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hq_pow)
      · obtain ⟨r, hr⟩ := hrat x
        refine ⟨-r, ?_⟩
        rw [coe_neg, Pi.neg_apply, hr, Rat.cast_neg]
  · intro v hv_min hv_orth hv_sub
    have hq_mem : v.support ∈ P0 :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.coe_subset.mp hv_sub),
          hv_min.isMinimalProjectionCycle_support⟩
    let q : {p // p ∈ P0} := ⟨v.support, hq_mem⟩
    obtain ⟨_, _, _, huniq⟩ := hrep q
    rcases huniq v hv_orth Set.Subset.rfl with hv_eq | hv_eq
    · rw [hv_eq]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem rep (Finset.mem_attach P0 q))
    · rw [hv_eq]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun q ↦ -rep q) (Finset.mem_attach P0 q))

/-- On any finite set $S$, the set of Golomb ratios over all projection cycle-vectors supported in
$S$ is bounded above. -/
theorem bddAbove_golombRatio_supported (S : Finset (∀ i, X i)) (f : (∀ i, X i) → ℝ) :
    BddAbove {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      IsProjCycleVec w ∧ (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧
        r = golombRatio w f} := by
  classical
  obtain ⟨F, _, hF_all⟩ := exists_finset_orthonormal_minimal_supported S
  by_cases hFne : F.Nonempty
  · obtain ⟨w₀, hw₀F, hw₀max⟩ := F.exists_max_image (fun u ↦ golombRatio u f) hFne
    refine ⟨golombRatio w₀ f, ?_⟩
    rintro r ⟨w, hw, hw_sub, rfl⟩
    obtain ⟨u, hu_min, hu_sub, _, hle⟩ := hw.exists_isMinimalProjCycleVec_golombRatio_le f
    let u' := (projCycleL1Norm u)⁻¹ • u
    have hpos : 0 < projCycleL1Norm u :=
      projCycleL1Norm_pos_iff.mpr hu_min.isProjCycleVec.ne_zero
    have hu'_min : IsMinimalProjCycleVec u' := hu_min.smul (inv_ne_zero hpos.ne')
    have hu'_orth : IsOrthonormalProjCycleVec u' :=
      hu_min.isProjCycleVec.isOrthonormalProjCycleVec_normalize
    have hu'_sub : (u'.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) := by
      rw [support_smul_eq (inv_ne_zero hpos.ne')]
      exact hu_sub.trans hw_sub
    have hu'F : u' ∈ F := hF_all u' hu'_min hu'_orth hu'_sub
    have hscale : golombRatio u' f = golombRatio u f :=
      golombRatio_smul_pos (inv_pos.mpr hpos) u f
    exact hle.trans (hscale ▸ hw₀max u' hu'F)
  · refine ⟨0, ?_⟩
    rintro r ⟨w, hw, hw_sub, rfl⟩
    obtain ⟨u, hu_min, hu_sub, _⟩ := hw.exists_isMinimalProjCycleVec_sign_concordant
    have hpos : 0 < projCycleL1Norm u :=
      projCycleL1Norm_pos_iff.mpr hu_min.isProjCycleVec.ne_zero
    let u' := (projCycleL1Norm u)⁻¹ • u
    have hu'F : u' ∈ F := hF_all u' (hu_min.smul (inv_ne_zero hpos.ne'))
      hu_min.isProjCycleVec.isOrthonormalProjCycleVec_normalize
      (by rw [support_smul_eq (inv_ne_zero hpos.ne')]; exact hu_sub.trans hw_sub)
    exact False.elim (hFne ⟨u', hu'F⟩)

/-- If $S$ is a weak projection cycle, the supremum of Golomb ratios over all projection
cycle-vectors supported in $S$ is attained at a rational orthonormal minimal projection
cycle-vector $w_0$ supported in $S$ with $\mathrm{golombRatio}(w_0, f) \ge 0$. -/
theorem IsWeakProjectionCycle.exists_isMinimalProjCycleVec_max_golombRatio
    {S : Finset (∀ i, X i)} (hS : IsWeakProjectionCycle S) (f : (∀ i, X i) → ℝ) :
    ∃ w₀ : (∀ i, X i) →₀ ℝ,
      IsMinimalProjCycleVec w₀ ∧ IsOrthonormalProjCycleVec w₀ ∧
        (w₀.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧
        (∀ x, ∃ q : ℚ, w₀ x = q) ∧
        0 ≤ golombRatio w₀ f ∧
        ∀ w : (∀ i, X i) →₀ ℝ, IsProjCycleVec w →
          (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) →
          golombRatio w f ≤ golombRatio w₀ f := by
  classical
  obtain ⟨F, hF_mem, hF_all⟩ := exists_finset_orthonormal_minimal_supported S
  obtain ⟨w₁, hw₁, hw₁_sub⟩ := (isWeakProjectionCycle_def _).mp hS
  obtain ⟨u₁, hu₁_min, hu₁_sub, _⟩ := hw₁.exists_isMinimalProjCycleVec_sign_concordant
  have hpos₁ : 0 < projCycleL1Norm u₁ :=
    projCycleL1Norm_pos_iff.mpr hu₁_min.isProjCycleVec.ne_zero
  have hFne : F.Nonempty :=
    ⟨(projCycleL1Norm u₁)⁻¹ • u₁,
      hF_all _ (hu₁_min.smul (inv_ne_zero hpos₁.ne'))
        hu₁_min.isProjCycleVec.isOrthonormalProjCycleVec_normalize
        (by rw [support_smul_eq (inv_ne_zero hpos₁.ne')]; exact hu₁_sub.trans hw₁_sub)⟩
  obtain ⟨w₀, hw₀F, hw₀max⟩ := F.exists_max_image (fun u ↦ golombRatio u f) hFne
  obtain ⟨hw₀_min, hw₀_orth, hw₀_sub, hw₀_rat⟩ := hF_mem w₀ hw₀F
  have hw₀_negF : -w₀ ∈ F :=
    hF_all (-w₀) hw₀_min.neg hw₀_orth.neg (by simpa using hw₀_sub)
  have hw₀_nonneg : 0 ≤ golombRatio w₀ f := by
    have h := hw₀max (-w₀) hw₀_negF
    rw [golombRatio_neg_left] at h
    linarith
  refine ⟨w₀, hw₀_min, hw₀_orth, hw₀_sub, hw₀_rat, hw₀_nonneg, fun w hw hw_sub ↦ ?_⟩
  obtain ⟨u, hu_min, hu_sub, _, hle⟩ := hw.exists_isMinimalProjCycleVec_golombRatio_le f
  have hpos : 0 < projCycleL1Norm u :=
    projCycleL1Norm_pos_iff.mpr hu_min.isProjCycleVec.ne_zero
  let u' := (projCycleL1Norm u)⁻¹ • u
  have hu'F : u' ∈ F := hF_all u' (hu_min.smul (inv_ne_zero hpos.ne'))
    hu_min.isProjCycleVec.isOrthonormalProjCycleVec_normalize
    (by rw [support_smul_eq (inv_ne_zero hpos.ne')]; exact hu_sub.trans hw_sub)
  have hscale : golombRatio u' f = golombRatio u f :=
    golombRatio_smul_pos (inv_pos.mpr hpos) u f
  exact hle.trans (hscale ▸ hw₀max u' hu'F)

/-- On any finite set $S$, the supremum of Golomb ratios over minimal projection cycle-vectors
supported in $S$ equals the supremum over all projection cycle-vectors supported in $S$. -/
theorem sSup_golombRatio_minimal_eq_sSup_golombRatio_supported
    (S : Finset (∀ i, X i)) (f : (∀ i, X i) → ℝ) :
    sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      IsMinimalProjCycleVec w ∧ (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧
        r = golombRatio w f} =
    sSup {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
      IsProjCycleVec w ∧ (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧
        r = golombRatio w f} := by
  by_cases hS : IsWeakProjectionCycle S
  · obtain ⟨w₀, hw₀_min, _, hw₀_sub, _, _, hw₀_max⟩ :=
      hS.exists_isMinimalProjCycleVec_max_golombRatio f
    have hbdd_all := bddAbove_golombRatio_supported S f
    have hsub :
        {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
          IsMinimalProjCycleVec w ∧
            (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧ r = golombRatio w f} ⊆
        {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
          IsProjCycleVec w ∧
            (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧ r = golombRatio w f} := by
      rintro r ⟨w, hw, hsub, rfl⟩
      exact ⟨w, hw.isProjCycleVec, hsub, rfl⟩
    apply le_antisymm
    · exact csSup_le_csSup hbdd_all ⟨golombRatio w₀ f, w₀, hw₀_min, hw₀_sub, rfl⟩ hsub
    · refine csSup_le ⟨golombRatio w₀ f, w₀, hw₀_min.isProjCycleVec, hw₀_sub, rfl⟩ ?_
      rintro r ⟨w, hw, hw_sub, rfl⟩
      exact (hw₀_max w hw hw_sub).trans
        (le_csSup (hbdd_all.mono hsub) ⟨w₀, hw₀_min, hw₀_sub, rfl⟩)
  · have hemp₁ : {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        IsMinimalProjCycleVec w ∧
          (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧ r = golombRatio w f} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, hw_sub, _⟩
      exact hS ((isWeakProjectionCycle_def _).mpr ⟨w, hw.isProjCycleVec, hw_sub⟩)
    have hemp₂ : {r : ℝ | ∃ w : (∀ i, X i) →₀ ℝ,
        IsProjCycleVec w ∧
          (w.support : Set (∀ i, X i)) ⊆ (S : Set (∀ i, X i)) ∧ r = golombRatio w f} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, hw_sub, _⟩
      exact hS ((isWeakProjectionCycle_def _).mpr ⟨w, hw, hw_sub⟩)
    rw [hemp₁, hemp₂]

end NavadaDecomposition

end Finsupp
