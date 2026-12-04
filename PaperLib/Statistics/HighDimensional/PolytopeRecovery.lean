module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Infimum RIP Constant, Sparse Polytope Decomposition, and Improved $\ell_1$ Recovery

This module develops the infimum Restricted Isometry Property (RIP) constant, the constructive
sparse polytope representation lemma of Cai and Zhang, deterministic noisy $\ell_1$ recovery up to
$\delta_{2s} < 2 / 3$ (covering the Mo–Li threshold $\delta_{2s} < 0.4931$), and concrete
compressive and degenerate matrix witnesses on arbitrary finite index types:

1. **Infimum RIP constant**: `Matrix.ripConstant`, nonnegativity (`Matrix.ripConstant_nonneg`),
   attainment of the infimum (`Matrix.isRestrictedIsometry_ripConstant`), sublevel
   characterization (`Matrix.ripConstant_le_iff`), monotonicity in sparsity order
   (`Matrix.ripConstant_mono`), and vanishing for order `0` and orthonormal columns.
2. **Constructive sparse polytope representation**:
   `Matrix.exists_convex_comb_isSparseVec_of_l1_le`, expressing any vector satisfying
   $\|v\|_\infty \le \alpha$ and $\|v\|_1 \le s\alpha$ ($s \in \mathbb{N}$, $\alpha \ge 0$) as a
   finite convex combination of $s$-sparse vectors bounded in $\ell_\infty$ by $\alpha$ and in
   $\ell_2^2$ by $s\alpha^2$.
3. **Improved noisy $\ell_1$ recovery**: `Matrix.moLiRecoveryConst`, its positivity and
   monotonicity, and deterministic $\ell_1$ error bounds up to $\delta_{2s} < 2 / 3$
   (`Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_of_lt_two_thirds`), specialized to
   $\delta_{2s} < 0.4931$ (`Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_moLi`,
   `Matrix.vecL2Norm_sub_le_of_ripConstant_lt`).
4. **Nontrivial positive and negative witnesses**: the scaled $3 \times 4$ Walsh–Hadamard
   compressive frame `Matrix.hadamardFrame3x4` satisfying $\delta_2 = 1 / 3 < 0.4931$ and
   $1$-sparse noisy $\ell_1$ recovery, alongside the rank-one design `Matrix.coordProj1x2`
   satisfying $1 \le \delta_2$ where noiseless $\ell_1$ recovery fails.

## Main declarations

- `Matrix.ripConstant`, `Matrix.ripConstant_nonneg`, `Matrix.isRestrictedIsometry_ripConstant`,
  `Matrix.ripConstant_le_iff`, `Matrix.ripConstant_mono`, `Matrix.ripConstant_zero`,
  `Matrix.IsOrthonormalCols.ripConstant_eq_zero`.
- `Matrix.exists_convex_comb_isSparseVec_of_l1_le`.
- `Matrix.moLiRecoveryConst`, `Matrix.moLiRecoveryConst_pos`, `Matrix.moLiRecoveryConst_mono`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_of_lt_two_thirds`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_moLi`, `Matrix.vecL2Norm_sub_le_of_ripConstant_lt`.
- `Matrix.hadamardFrame3x4`, `Matrix.hadamardFrame3x4_isRestrictedIsometry`,
  `Matrix.hadamardFrame3x4_ripConstant_le`, `Matrix.hadamardFrame3x4_ripConstant_eq`,
  `Matrix.hadamardFrame3x4_l1_recovery`, `Matrix.hadamardFrame3x4_l1_recovery_concrete`,
  `Matrix.coordProj1x2`, `Matrix.one_le_coordProj1x2_ripConstant`,
  `Matrix.exists_coordProj1x2_l1_recovery_failure`.
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Infimum RIP constant -/

section RipConstant

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Infimum Restricted Isometry Property constant
$\delta_s(A) := \inf\{\delta \ge 0 : A \text{ satisfies RIP}(s, \delta)\}$ of order $s$ for a matrix
$A \in \mathbb{R}^{m \times n}$. -/
noncomputable def ripConstant (A : Matrix m n ℝ) (s : ℕ) : ℝ :=
  sInf {δ : ℝ | 0 ≤ δ ∧ A.IsRestrictedIsometry s δ}

/-- Definitional unfolding of `Matrix.ripConstant`. -/
lemma ripConstant_def (A : Matrix m n ℝ) (s : ℕ) :
    A.ripConstant s = sInf {δ : ℝ | 0 ≤ δ ∧ A.IsRestrictedIsometry s δ} := rfl

private lemma ripConstant_set_bddBelow (A : Matrix m n ℝ) (s : ℕ) :
    BddBelow {δ : ℝ | 0 ≤ δ ∧ A.IsRestrictedIsometry s δ} :=
  ⟨0, fun _ h ↦ h.1⟩

private lemma ripConstant_set_nonempty (A : Matrix m n ℝ) (s : ℕ) :
    {δ : ℝ | 0 ≤ δ ∧ A.IsRestrictedIsometry s δ}.Nonempty := by
  let δ₀ : ℝ := 1 + ∑ i : m, ∑ j : n, A i j ^ 2
  have hδ₀ : 0 ≤ δ₀ := by positivity
  refine ⟨δ₀, hδ₀, isRestrictedIsometry_iff.mpr ⟨hδ₀, fun v _ ↦ ?_⟩⟩
  have hlower : (1 - δ₀) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) := by
    have h1 : 1 - δ₀ ≤ 0 := by
      dsimp only [δ₀]
      linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun i : m ↦ ∑ j : n, A i j ^ 2) fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)]
    exact (mul_nonpos_of_nonpos_of_nonneg h1 (vecL2NormSq_nonneg v)).trans
      (vecL2NormSq_nonneg _)
  have hupper : vecL2NormSq (A *ᵥ v) ≤ (1 + δ₀) * vecL2NormSq v := calc
    vecL2NormSq (A *ᵥ v)
      = ∑ i : m, (∑ j : n, A i j * v j) ^ 2 := by
          rw [vecL2NormSq_def]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec, dotProduct]
    _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * ∑ j : n, v j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * vecL2NormSq v := by
          rw [← Finset.sum_mul, vecL2NormSq_def]
    _ ≤ (1 + δ₀) * vecL2NormSq v :=
          mul_le_mul_of_nonneg_right (by dsimp only [δ₀]; linarith) (vecL2NormSq_nonneg v)
  exact ⟨hlower, hupper⟩

/-- The infimum RIP constant `Matrix.ripConstant A s` is nonnegative. -/
theorem ripConstant_nonneg (A : Matrix m n ℝ) (s : ℕ) : 0 ≤ A.ripConstant s :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Attainment of the infimum RIP constant: `A` satisfies `Matrix.IsRestrictedIsometry` of order
`s` with constant `A.ripConstant s`. -/
theorem isRestrictedIsometry_ripConstant (A : Matrix m n ℝ) (s : ℕ) :
    A.IsRestrictedIsometry s (A.ripConstant s) := by
  rw [isRestrictedIsometry_iff]
  refine ⟨ripConstant_nonneg A s, fun v hv ↦ ?_⟩
  rcases eq_or_lt_of_le (vecL2NormSq_nonneg v) with hv0 | hv_pos
  · have hvz : v = 0 := vecL2NormSq_eq_zero_iff.mp hv0.symm
    simp only [hvz, mulVec_zero, vecL2NormSq_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · let q : ℝ := vecL2NormSq (A *ᵥ v) / vecL2NormSq v
    have hq_mul : q * vecL2NormSq v = vecL2NormSq (A *ᵥ v) :=
      div_mul_cancel₀ _ hv_pos.ne'
    have hlow : 1 - q ≤ A.ripConstant s := by
      refine le_csInf (ripConstant_set_nonempty A s) fun δ hδ ↦ ?_
      have h1 : (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) := hδ.2.lower_bound hv
      have h2 : 1 - δ ≤ q := (le_div_iff₀ hv_pos).mpr h1
      linarith
    have hup : q - 1 ≤ A.ripConstant s := by
      refine le_csInf (ripConstant_set_nonempty A s) fun δ hδ ↦ ?_
      have h1 : vecL2NormSq (A *ᵥ v) ≤ (1 + δ) * vecL2NormSq v := hδ.2.upper_bound hv
      have h2 : q ≤ 1 + δ := (div_le_iff₀ hv_pos).mpr h1
      linarith
    refine ⟨?_, ?_⟩
    · calc (1 - A.ripConstant s) * vecL2NormSq v
        _ ≤ q * vecL2NormSq v := mul_le_mul_of_nonneg_right (by linarith) hv_pos.le
        _ = vecL2NormSq (A *ᵥ v) := hq_mul
    · calc vecL2NormSq (A *ᵥ v)
        _ = q * vecL2NormSq v := hq_mul.symm
        _ ≤ (1 + A.ripConstant s) * vecL2NormSq v :=
            mul_le_mul_of_nonneg_right (by linarith) hv_pos.le

/-- Sublevel characterization of the infimum RIP constant:
`A.ripConstant s ≤ δ ↔ 0 ≤ δ ∧ A.IsRestrictedIsometry s δ`. -/
theorem ripConstant_le_iff (A : Matrix m n ℝ) (s : ℕ) (δ : ℝ) :
    A.ripConstant s ≤ δ ↔ 0 ≤ δ ∧ A.IsRestrictedIsometry s δ :=
  ⟨fun h ↦ ⟨(ripConstant_nonneg A s).trans h,
      (isRestrictedIsometry_ripConstant A s).mono le_rfl h⟩,
    fun h ↦ csInf_le (ripConstant_set_bddBelow A s) h⟩

/-- Monotonicity of `Matrix.ripConstant` in the sparsity order:
if `s₁ ≤ s₂`, then `A.ripConstant s₁ ≤ A.ripConstant s₂`. -/
theorem ripConstant_mono (A : Matrix m n ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    A.ripConstant s₁ ≤ A.ripConstant s₂ :=
  (ripConstant_le_iff A s₁ (A.ripConstant s₂)).mpr
    ⟨ripConstant_nonneg A s₂, (isRestrictedIsometry_ripConstant A s₂).mono hs le_rfl⟩

/-- The order-`0` infimum RIP constant of any matrix is `0`. -/
@[simp, grind =] lemma ripConstant_zero (A : Matrix m n ℝ) : A.ripConstant 0 = 0 := by
  refine le_antisymm ((ripConstant_le_iff A 0 0).mpr ⟨le_rfl, ?_⟩) (ripConstant_nonneg A 0)
  rw [isRestrictedIsometry_iff]
  refine ⟨le_rfl, fun v ⟨T, hT, hv⟩ ↦ ?_⟩
  have hT_empty : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
  have hv0 : v = 0 := funext fun j ↦ hv j (hT_empty ▸ Finset.notMem_empty j)
  simp only [hv0, mulVec_zero, vecL2NormSq_zero, mul_zero]
  exact ⟨le_rfl, le_rfl⟩

/-- Any matrix with orthonormal columns has vanishing infimum RIP constant of every order. -/
theorem IsOrthonormalCols.ripConstant_eq_zero [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (s : ℕ) : W.ripConstant s = 0 :=
  le_antisymm ((ripConstant_le_iff W s 0).mpr ⟨le_rfl, hW.isRestrictedIsometry s le_rfl⟩)
    (ripConstant_nonneg W s)

end RipConstant

/-! ### 2. Constructive sparse polytope representation lemma -/

section SparsePolytopeRepresentation

private noncomputable def midCoords {n : Type*} (S : Finset n) (α : ℝ)
    (v : n → ℝ) : Finset n :=
  S.filter fun j ↦ 0 < |v j| ∧ |v j| < α

private lemma mem_midCoords_iff {n : Type*} {S : Finset n} {α : ℝ} {v : n → ℝ}
    {j : n} : j ∈ midCoords S α v ↔ j ∈ S ∧ 0 < |v j| ∧ |v j| < α := by
  simp [midCoords]

private lemma vecL2NormSq_le_of_l1_le {n : Type*} [Fintype n] {s : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {v : n → ℝ} (hv_inf : ∀ j, |v j| ≤ α) (hv_l1 : vecL1Norm v ≤ s * α) :
    vecL2NormSq v ≤ s * α ^ 2 := by
  calc vecL2NormSq v
    _ = ∑ j : n, |v j| * |v j| := by
        rw [vecL2NormSq_def]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← sq_abs (v j), sq]
    _ ≤ ∑ j : n, α * |v j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hv_inf j) (abs_nonneg _)
    _ = α * vecL1Norm v := by rw [← Finset.mul_sum, vecL1Norm_def]
    _ ≤ α * (s * α) := mul_le_mul_of_nonneg_left hv_l1 hα
    _ = s * α ^ 2 := by ring

private lemma isSparseVec_of_midCoords_card_le_one {n : Type*} [Fintype n] {s : ℕ}
    {α : ℝ} (hα : 0 ≤ α) {S : Finset n} {v : n → ℝ} (hv_supp : ∀ j ∉ S, v j = 0)
    (hv_inf : ∀ j, |v j| ≤ α) (hv_l1 : vecL1Norm v ≤ s * α)
    (hcard : (midCoords S α v).card ≤ 1) : IsSparseVec s v := by
  classical
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hv0 : v = 0 := funext fun j ↦ abs_nonpos_iff.mp (hv_inf j)
    rw [hv0]; exact isSparseVec_zero s
  · let F_eq : Finset n := S.filter fun j ↦ |v j| = α
    let F_mid : Finset n := midCoords S α v
    let T : Finset n := S.filter fun j ↦ v j ≠ 0
    have hcard' : F_mid.card ≤ 1 := hcard
    have hT_sub : T ⊆ F_eq ∪ F_mid := by
      intro j hj
      obtain ⟨hjS, hjne⟩ := Finset.mem_filter.mp hj
      have hj_pos : 0 < |v j| := abs_pos.mpr hjne
      rcases eq_or_lt_of_le (hv_inf j) with hjeq | hjlt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS, hjeq⟩)
      · exact Finset.mem_union_right _ (mem_midCoords_iff.mpr ⟨hjS, hj_pos, hjlt⟩)
    have hdisj : Disjoint F_eq F_mid := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      have h1 : |v j| = α := (Finset.mem_filter.mp hj1).2
      have h2 : |v j| < α := (mem_midCoords_iff.mp hj2).2.2
      linarith
    have hunion_sub : F_eq ∪ F_mid ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le : (F_eq.card : ℝ) * α + ∑ j ∈ F_mid, |v j| ≤ s * α := by
      have hFeq : ∑ j ∈ F_eq, |v j| = (F_eq.card : ℝ) * α := by
        calc ∑ j ∈ F_eq, |v j|
          _ = ∑ _j ∈ F_eq, α := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = (F_eq.card : ℝ) * α := by simp
      calc (F_eq.card : ℝ) * α + ∑ j ∈ F_mid, |v j|
        _ = (∑ j ∈ F_eq, |v j|) + ∑ j ∈ F_mid, |v j| := by rw [hFeq]
        _ = ∑ j ∈ F_eq ∪ F_mid, |v j| := (Finset.sum_union hdisj).symm
        _ ≤ ∑ j ∈ S, |v j| := Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
            fun _ _ _ ↦ abs_nonneg _
        _ = vecL1Norm v := by
            rw [← vecL1NormOn_def, vecL1Norm_eq_vecL1NormOn_of_support_subset hv_supp]
        _ ≤ s * α := hv_l1
    have hT_le_sum : T.card ≤ F_eq.card + F_mid.card :=
      (Finset.card_le_card hT_sub).trans (Finset.card_union_le F_eq F_mid)
    have hT_card : T.card ≤ s := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard' with h0 | h1
      · have hFeq_le : (F_eq.card : ℝ) * α ≤ s * α := by
          have hmid0 : ∑ j ∈ F_mid, |v j| = 0 := by
            rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
          linarith
        have hFeq_nat : F_eq.card ≤ s := Nat.cast_le.mp ((mul_le_mul_iff_left₀ hα_pos).mp hFeq_le)
        omega
      · obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp h1
        have hj₀_mem : j₀ ∈ F_mid := by rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
        have hj₀_pos : 0 < |v j₀| := (mem_midCoords_iff.mp hj₀_mem).2.1
        have hsum_mid : ∑ j ∈ F_mid, |v j| = |v j₀| := by rw [hj₀_eq, Finset.sum_singleton]
        have hFeq_lt : (F_eq.card : ℝ) * α < s * α := by linarith
        have hFeq_nat : F_eq.card < s := Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ hα_pos).mp hFeq_lt)
        omega
    refine ⟨T, hT_card, fun j hjT ↦ ?_⟩
    by_cases hjS : j ∈ S
    · exact not_not.mp fun hne ↦ hjT (Finset.mem_filter.mpr ⟨hjS, hne⟩)
    · exact hv_supp j hjS

private noncomputable def shiftPairVec {n : Type*} [DecidableEq n] (v : n → ℝ) (α : ℝ)
    (j₁ j₂ : n) : n → ℝ :=
  let s₁ : ℝ := if 0 ≤ v j₁ then 1 else -1
  let s₂ : ℝ := if 0 ≤ v j₂ then 1 else -1
  let t : ℝ := min (α - |v j₁|) |v j₂|
  fun j ↦ if j = j₁ then v j₁ + s₁ * t else if j = j₂ then v j₂ - s₂ * t else v j

private lemma shiftPairVec_props {n : Type*} [Fintype n] [DecidableEq n] {S : Finset n} {α : ℝ}
    {v : n → ℝ} {j₁ j₂ : n} (hj₁ : j₁ ∈ midCoords S α v) (hj₂ : j₂ ∈ midCoords S α v)
    (hne : j₁ ≠ j₂) (hv_supp : ∀ j ∉ S, v j = 0) (hv_inf : ∀ j, |v j| ≤ α) :
    (∀ j ∉ S, shiftPairVec v α j₁ j₂ j = 0) ∧
    (∀ j, |shiftPairVec v α j₁ j₂ j| ≤ α) ∧
    vecL1Norm (shiftPairVec v α j₁ j₂) = vecL1Norm v ∧
    (midCoords S α (shiftPairVec v α j₁ j₂)).card < (midCoords S α v).card := by
  obtain ⟨hj₁S, hj₁_pos, hj₁_lt⟩ := mem_midCoords_iff.mp hj₁
  obtain ⟨hj₂S, hj₂_pos, hj₂_lt⟩ := mem_midCoords_iff.mp hj₂
  let s₁ : ℝ := if 0 ≤ v j₁ then 1 else -1
  let s₂ : ℝ := if 0 ≤ v j₂ then 1 else -1
  let t : ℝ := min (α - |v j₁|) |v j₂|
  let w : n → ℝ := shiftPairVec v α j₁ j₂
  have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hs₂_abs : |s₂| = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
  have hv₁_eq : v j₁ = s₁ * |v j₁| := by
    dsimp only [s₁]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hv₂_eq : v j₂ = s₂ * |v j₂| := by
    dsimp only [s₂]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have ht_pos : 0 < t := lt_min (by linarith) hj₂_pos
  have hw₁_abs : |w j₁| = |v j₁| + t := by
    have hw₁_def : w j₁ = v j₁ + s₁ * t := by simp [w, shiftPairVec, s₁, t]
    have hw₁ : w j₁ = s₁ * (|v j₁| + t) := by
      rw [hw₁_def]
      calc v j₁ + s₁ * t = s₁ * |v j₁| + s₁ * t := congrArg (· + s₁ * t) hv₁_eq
        _ = s₁ * (|v j₁| + t) := by ring
    rw [hw₁, abs_mul, hs₁_abs, one_mul, abs_of_nonneg (by linarith [abs_nonneg (v j₁), ht_pos])]
  have hw₂_abs : |w j₂| = |v j₂| - t := by
    have hw₂_def : w j₂ = v j₂ - s₂ * t := by simp [w, shiftPairVec, hne.symm, s₂, t]
    have hw₂ : w j₂ = s₂ * (|v j₂| - t) := by
      rw [hw₂_def]
      calc v j₂ - s₂ * t = s₂ * |v j₂| - s₂ * t := congrArg (· - s₂ * t) hv₂_eq
        _ = s₂ * (|v j₂| - t) := by ring
    have hnonneg : 0 ≤ |v j₂| - t := sub_nonneg.mpr (min_le_right _ _)
    rw [hw₂, abs_mul, hs₂_abs, one_mul, abs_of_nonneg hnonneg]
  have hw_other : ∀ j, j ≠ j₁ → j ≠ j₂ → w j = v j := fun j h1 h2 ↦ by
    simp [w, shiftPairVec, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hjS
    change w j = 0
    by_cases h1 : j = j₁
    · exact absurd (h1 ▸ hj₁S) hjS
    · by_cases h2 : j = j₂
      · exact absurd (h2 ▸ hj₂S) hjS
      · rw [hw_other j h1 h2, hv_supp j hjS]
  · intro j
    change |w j| ≤ α
    by_cases h1 : j = j₁
    · rw [h1, hw₁_abs]; linarith [min_le_left (α - |v j₁|) |v j₂|]
    · by_cases h2 : j = j₂
      · rw [h2, hw₂_abs]; linarith
      · rw [hw_other j h1 h2]; exact hv_inf j
  · change vecL1Norm w = vecL1Norm v
    have hdiff : vecL1Norm w - vecL1Norm v = 0 := by
      rw [vecL1Norm_def, vecL1Norm_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : n, |w j| - |v j| =
          (if j = j₁ then t else 0) + (if j = j₂ then -t else 0) := fun j ↦ by
        by_cases h1 : j = j₁
        · rw [h1, hw₁_abs]; simp [hne]
        · by_cases h2 : j = j₂
          · rw [h2, hw₂_abs]; simp [hne.symm]
          · rw [hw_other j h1 h2]; simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    linarith
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ ?_).mpr ?_)
    · obtain ⟨hjS, hj_pos, hj_lt⟩ := mem_midCoords_iff.mp hj
      by_cases h1 : j = j₁
      · exact h1 ▸ hj₁
      · by_cases h2 : j = j₂
        · exact h2 ▸ hj₂
        · have hweq : shiftPairVec v α j₁ j₂ j = v j := hw_other j h1 h2
          rw [hweq] at hj_pos hj_lt
          exact mem_midCoords_iff.mpr ⟨hjS, hj_pos, hj_lt⟩
    · rcases le_total (α - |v j₁|) |v j₂| with hmin | hmin
      · refine ⟨j₁, hj₁, fun hmem ↦ ?_⟩
        have hlt : |w j₁| < α := (mem_midCoords_iff.mp hmem).2.2
        have ht_eq : t = α - |v j₁| := min_eq_left hmin
        linarith [hw₁_abs, ht_eq]
      · refine ⟨j₂, hj₂, fun hmem ↦ ?_⟩
        have hpos : 0 < |w j₂| := (mem_midCoords_iff.mp hmem).2.1
        have ht_eq : t = |v j₂| := min_eq_right hmin
        linarith [hw₂_abs, ht_eq]

/-- **Constructive Sparse Polytope Representation Lemma** (Cai–Zhang): any vector `v` supported
on `S` with $\|v\|_\infty \le \alpha$ and $\|v\|_1 \le s\alpha$ ($s \in \mathbb{N}$, $\alpha \ge 0$)
is a finite convex combination of $s$-sparse vectors supported on `S` whose entries are bounded by
$\alpha$ in magnitude and whose squared $\ell_2$ norms are at most $s\alpha^2$. -/
theorem exists_convex_comb_isSparseVec_of_l1_le {n : Type*} [Fintype n] {s : ℕ}
    {α : ℝ} (hα : 0 ≤ α) {S : Finset n} {v : n → ℝ} (hv_supp : ∀ j ∉ S, v j = 0)
    (hv_inf : ∀ j, |v j| ≤ α) (hv_l1 : vecL1Norm v ≤ s * α) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (u : Fin k → (n → ℝ)),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (v = ∑ i, lam i • u i) ∧
      (∀ i j, j ∉ S → u i j = 0) ∧ (∀ i, IsSparseVec s (u i)) ∧
      (∀ i j, |u i j| ≤ α) ∧ (∀ i, vecL2NormSq (u i) ≤ s * α ^ 2) := by
  classical
  induction hm : (midCoords S α v).card using Nat.strong_induction_on generalizing v with
  | ind m ih =>
      by_cases hm_le : m ≤ 1
      · refine ⟨1, fun _ ↦ 1, fun _ ↦ v, fun _ ↦ zero_le_one, by simp, by simp,
          fun _ ↦ hv_supp, fun _ ↦ isSparseVec_of_midCoords_card_le_one hα hv_supp hv_inf hv_l1
            (hm ▸ hm_le),
          fun _ ↦ hv_inf, fun _ ↦ vecL2NormSq_le_of_l1_le hα hv_inf hv_l1⟩
      · have hgt : 1 < (midCoords S α v).card := by omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
        let v₁ : n → ℝ := shiftPairVec v α j₁ j₂
        let v₂ : n → ℝ := shiftPairVec v α j₂ j₁
        obtain ⟨hv₁_supp, hv₁_inf, hv₁_l1, hv₁_card⟩ :=
          shiftPairVec_props hj₁ hj₂ hne hv_supp hv_inf
        obtain ⟨hv₂_supp, hv₂_inf, hv₂_l1, hv₂_card⟩ :=
          shiftPairVec_props hj₂ hj₁ hne.symm hv_supp hv_inf
        obtain ⟨k₁, lam₁, u₁, hlam₁0, hlam₁1, hv₁_eq, hu₁_supp, hu₁_sp, hu₁_inf, hu₁_l2⟩ :=
          ih (midCoords S α v₁).card (hm ▸ hv₁_card) hv₁_supp hv₁_inf (hv₁_l1.symm ▸ hv_l1) rfl
        obtain ⟨k₂, lam₂, u₂, hlam₂0, hlam₂1, hv₂_eq, hu₂_supp, hu₂_sp, hu₂_inf, hu₂_l2⟩ :=
          ih (midCoords S α v₂).card (hm ▸ hv₂_card) hv₂_supp hv₂_inf (hv₂_l1.symm ▸ hv_l1) rfl
        obtain ⟨_, hj₁_pos, hj₁_lt⟩ := mem_midCoords_iff.mp hj₁
        obtain ⟨_, hj₂_pos, hj₂_lt⟩ := mem_midCoords_iff.mp hj₂
        let t₁ : ℝ := min (α - |v j₁|) |v j₂|
        let t₂ : ℝ := min (α - |v j₂|) |v j₁|
        have ht₁ : 0 < t₁ := lt_min (by linarith) hj₂_pos
        have ht₂ : 0 < t₂ := lt_min (by linarith) hj₁_pos
        have ht_sum : 0 < t₁ + t₂ := add_pos ht₁ ht₂
        let c₁ : ℝ := t₂ / (t₁ + t₂)
        let c₂ : ℝ := t₁ / (t₁ + t₂)
        have hc₁ : 0 ≤ c₁ := div_nonneg ht₂.le ht_sum.le
        have hc₂ : 0 ≤ c₂ := div_nonneg ht₁.le ht_sum.le
        have hc_sum : c₁ + c₂ = 1 := by
          dsimp only [c₁, c₂]; rw [← add_div, add_comm t₂ t₁, div_self ht_sum.ne']
        have hv_comb : v = c₁ • v₁ + c₂ • v₂ := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁, v₂, shiftPairVec]
          by_cases h1 : j = j₁
          · rw [h1]
            simp only [hne, ite_true, ite_false]
            dsimp only [c₁, c₂, t₁, t₂]
            field_simp [ht_sum.ne']
            ring
          · by_cases h2 : j = j₂
            · rw [h2]
              simp only [hne.symm, ite_true, ite_false]
              dsimp only [c₁, c₂, t₁, t₂]
              field_simp [ht_sum.ne']
              ring
            · simp only [h1, h2, ite_false]
              calc v j = (c₁ + c₂) * v j := by rw [hc_sum, one_mul]
                _ = c₁ * v j + c₂ * v j := by ring
        let lam : Fin (k₁ + k₂) → ℝ := Fin.addCases (fun i ↦ c₁ * lam₁ i) (fun i ↦ c₂ * lam₂ i)
        let u : Fin (k₁ + k₂) → (n → ℝ) := Fin.addCases u₁ u₂
        refine ⟨k₁ + k₂, lam, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; cases i using Fin.addCases with
          | left i => simpa [lam] using mul_nonneg hc₁ (hlam₁0 i)
          | right i => simpa [lam] using mul_nonneg hc₂ (hlam₂0 i)
        · rw [Fin.sum_univ_add]
          have hL : (∑ i : Fin k₁, lam (Fin.castAdd k₂ i)) = c₁ := by
            calc ∑ i : Fin k₁, lam (Fin.castAdd k₂ i)
              _ = ∑ i : Fin k₁, c₁ * lam₁ i := Finset.sum_congr rfl fun i _ ↦ by simp [lam]
              _ = c₁ * ∑ i : Fin k₁, lam₁ i := (Finset.mul_sum _ _ _).symm
              _ = c₁ := by rw [hlam₁1, mul_one]
          have hR : (∑ i : Fin k₂, lam (Fin.natAdd k₁ i)) = c₂ := by
            calc ∑ i : Fin k₂, lam (Fin.natAdd k₁ i)
              _ = ∑ i : Fin k₂, c₂ * lam₂ i := Finset.sum_congr rfl fun i _ ↦ by simp [lam]
              _ = c₂ * ∑ i : Fin k₂, lam₂ i := (Finset.mul_sum _ _ _).symm
              _ = c₂ := by rw [hlam₂1, mul_one]
          rw [hL, hR, hc_sum]
        · rw [hv_comb]
          have hv₁_eq' : v₁ = ∑ i, lam₁ i • u₁ i := hv₁_eq
          have hv₂_eq' : v₂ = ∑ i, lam₂ i • u₂ i := hv₂_eq
          rw [hv₁_eq', hv₂_eq', Fin.sum_univ_add]
          have hL : (∑ i : Fin k₁, lam (Fin.castAdd k₂ i) • u (Fin.castAdd k₂ i)) =
              c₁ • ∑ i : Fin k₁, lam₁ i • u₁ i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [lam, u, mul_smul]
          have hR : (∑ i : Fin k₂, lam (Fin.natAdd k₁ i) • u (Fin.natAdd k₁ i)) =
              c₂ • ∑ i : Fin k₂, lam₂ i • u₂ i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [lam, u, mul_smul]
          rw [hL, hR]
        · intro i; cases i using Fin.addCases with
          | left i => simpa [u] using hu₁_supp i
          | right i => simpa [u] using hu₂_supp i
        · intro i; cases i using Fin.addCases with
          | left i => simpa [u] using hu₁_sp i
          | right i => simpa [u] using hu₂_sp i
        · intro i; cases i using Fin.addCases with
          | left i => simpa [u] using hu₁_inf i
          | right i => simpa [u] using hu₂_inf i
        · intro i; cases i using Fin.addCases with
          | left i => simpa [u] using hu₁_l2 i
          | right i => simpa [u] using hu₂_l2 i

end SparsePolytopeRepresentation

/-! ### 3. Improved noisy $\ell_1$ recovery up to $\delta_{2s} < 2 / 3$ -/

section ImprovedL1Recovery

/-- Deterministic noisy $\ell_1$ recovery amplification constant
$\frac{2\sqrt{2}\sqrt{1 + \delta}}{1 - \frac{3}{2}\delta}$ for $\delta < 2 / 3$. -/
noncomputable def moLiRecoveryConst (δ : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ)

/-- Definitional unfolding of `Matrix.moLiRecoveryConst`. -/
lemma moLiRecoveryConst_def (δ : ℝ) :
    moLiRecoveryConst δ = 2 * Real.sqrt 2 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ) := rfl

/-- Positivity of `Matrix.moLiRecoveryConst` for $0 \le \delta < 2 / 3$. -/
lemma moLiRecoveryConst_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 2 / 3) :
    0 < moLiRecoveryConst δ := by
  rw [moLiRecoveryConst_def]
  exact div_pos (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two))
    (Real.sqrt_pos.mpr (by linarith))) (by linarith)

/-- Monotonicity of `Matrix.moLiRecoveryConst` on $[0, 2 / 3)$. -/
lemma moLiRecoveryConst_mono {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ ≤ δ₂) (h₂ : δ₂ < 2 / 3) :
    moLiRecoveryConst δ₁ ≤ moLiRecoveryConst δ₂ := by
  rw [moLiRecoveryConst_def, moLiRecoveryConst_def]
  have h1_pos : 0 < 1 + δ₁ := by linarith
  refine div_le_div₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_
    (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [h1_pos])) (by positivity)

private lemma cone_of_isSparseVec {n : Type*} [Fintype n] {T₀ : Finset n}
    {z zHat : n → ℝ} (hz_supp : ∀ j ∉ T₀, z j = 0) (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL1NormCompl T₀ (zHat - z) ≤ vecL1NormOn T₀ (zHat - z) := by
  classical
  have hz_eq : vecL1Norm z = vecL1NormOn T₀ z := vecL1Norm_eq_vecL1NormOn_of_support_subset hz_supp
  have h1 : vecL1NormOn T₀ z - vecL1NormOn T₀ (zHat - z) ≤ vecL1NormOn T₀ zHat := by
    have hsub := vecL1NormOn_sub_le T₀ z zHat
    have hneg : z - zHat = -(zHat - z) := by abel
    rw [hneg, vecL1NormOn_neg] at hsub; linarith
  have h2 : vecL1NormCompl T₀ (zHat - z) = vecL1NormCompl T₀ zHat := by
    rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormCompl_eq_vecL1NormOn_compl,
      vecL1NormOn_def, vecL1NormOn_def]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [hz_supp j (Finset.mem_compl.mp hj)]
  linarith [vecL1NormOn_add_vecL1NormCompl T₀ zHat]

private lemma mulVec_finset_sum {m n ι : Type*} [Fintype n] (A : Matrix m n ℝ)
    (s : Finset ι) (f : ι → (n → ℝ)) :
    A *ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, A *ᵥ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, mulVec_add, ih, Finset.sum_cons]

private lemma dotProduct_finset_sum {m ι : Type*} [Fintype m] (x : m → ℝ)
    (s : Finset ι) (f : ι → (m → ℝ)) :
    dotProduct x (∑ i ∈ s, f i) = ∑ i ∈ s, dotProduct x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, dotProduct_add, ih, Finset.sum_cons]

private lemma cai_zhang_atom_inner_lower {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {s r : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (2 * s) δ)
    {T₀₁ : Finset n} (hT₀₁ : T₀₁.card ≤ s + r) (hrs : r ≤ s)
    {w u : n → ℝ} (hw_supp : ∀ j ∉ T₀₁, w j = 0)
    (hu_sp : IsSparseVec (s - r) u) (hu_disj : ∀ j ∈ T₀₁, u j = 0)
    (hu_l2 : vecL2NormSq u ≤ vecL2NormSq w) :
    (1 - (3 / 2 : ℝ) * δ) * vecL2NormSq w ≤ dotProduct (A *ᵥ w) (A *ᵥ (w + u)) := by
  classical
  have hu_sp2 : IsSparseVec (2 * s) u := hu_sp.mono (by omega)
  obtain ⟨U, hU_card, hU_supp⟩ := hu_sp
  have hcomb_sp : IsSparseVec (2 * s) ((2 : ℝ) • w + u) := by
    refine ⟨T₀₁ ∪ U, (Finset.card_union_le T₀₁ U).trans (by omega), fun j hj ↦ ?_⟩
    have hj1 : j ∉ T₀₁ := fun hm ↦ hj (Finset.mem_union_left _ hm)
    have hj2 : j ∉ U := fun hm ↦ hj (Finset.mem_union_right _ hm)
    simp [hw_supp j hj1, hU_supp j hj2]
  have hdot_wu : dotProduct w u = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j ∈ T₀₁
    · simp [hu_disj j hj]
    · simp [hw_supp j hj]
  have hsq_comb : vecL2NormSq ((2 : ℝ) • w + u) = 4 * vecL2NormSq w + vecL2NormSq u := by
    rw [vecL2NormSq_add, vecL2NormSq_smul, smul_dotProduct, hdot_wu]
    ring
  have h4 : 4 * dotProduct (A *ᵥ w) (A *ᵥ (w + u)) =
      vecL2NormSq (A *ᵥ ((2 : ℝ) • w + u)) - vecL2NormSq (A *ᵥ u) := by
    simp only [vecL2NormSq_eq_dotProduct, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (A *ᵥ u) (A *ᵥ w)]
    ring
  have hlow := hA.lower_bound hcomb_sp
  have hup := hA.upper_bound hu_sp2
  rw [hsq_comb] at hlow
  nlinarith [hA.delta_nonneg]

private lemma threshold_split_of_cone {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
    (hs : 0 < s) {T₀ : Finset n} (hT₀_card : T₀.card ≤ s) {h : n → ℝ}
    (hT₀_pos : 0 < vecL1NormOn T₀ h) (hcone : vecL1NormCompl T₀ h ≤ vecL1NormOn T₀ h) :
    ∃ (T₀₁ S : Finset n) (r : ℕ) (α : ℝ), r < s ∧ T₀₁.card ≤ s + r ∧ Disjoint T₀₁ S ∧
      (T₀₁ ∪ S = Finset.univ) ∧ 0 ≤ α ∧ (s : ℝ) * α ^ 2 ≤ vecL2NormSq (vecRestrict T₀₁ h) ∧
      (∀ j, |vecRestrict S h j| ≤ α) ∧
      vecL1Norm (vecRestrict S h) ≤ ((s - r : ℕ) : ℝ) * α := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let α : ℝ := vecL1NormOn T₀ h / (s : ℝ)
  have hα : 0 < α := div_pos hT₀_pos hs_pos
  have hT₀_eq_sa : vecL1NormOn T₀ h = (s : ℝ) * α := by
    dsimp only [α]; exact (mul_div_cancel₀ _ hs_pos.ne').symm
  let T₁ : Finset n := T₀ᶜ.filter fun j ↦ α < |h j|
  let S : Finset n := T₀ᶜ \ T₁
  let r : ℕ := T₁.card
  have hdisj_wS : Disjoint (T₀ ∪ T₁) S := by
    refine Finset.disjoint_left.mpr fun j hj01 hjS ↦ ?_
    rcases Finset.mem_sdiff.mp hjS with ⟨hj0c, hj1⟩
    rcases Finset.mem_union.mp hj01 with hj0 | hj1'
    · exact Finset.mem_compl.mp hj0c hj0
    · exact hj1 hj1'
  have hunion_univ : (T₀ ∪ T₁) ∪ S = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hj0 : j ∈ T₀
    · exact Or.inl (Or.inl hj0)
    · by_cases hj1 : j ∈ T₁
      · exact Or.inl (Or.inr hj1)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hj0, hj1⟩)
  have hsplit_compl : vecL1NormOn T₁ h + vecL1NormOn S h = vecL1NormCompl T₀ h := by
    rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
      ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hT₁_lower : (r : ℝ) * α ≤ vecL1NormOn T₁ h := by
    calc (r : ℝ) * α = ∑ _j ∈ T₁, α := by simp [r]
      _ ≤ ∑ j ∈ T₁, |h j| :=
          Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2.le
      _ = vecL1NormOn T₁ h := rfl
  have hr_lt : r < s := by
    by_cases hr0 : r = 0
    · exact hr0 ▸ hs
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hr0)
      have hj₀_lt : α < |h j₀| := (Finset.mem_filter.mp hj₀).2
      have hstrict : (r : ℝ) * α < vecL1NormOn T₁ h := by
        have hsum_er : vecL1NormOn T₁ h = |h j₀| + ∑ j ∈ T₁.erase j₀, |h j| := by
          rw [vecL1NormOn_def, ← Finset.add_sum_erase T₁ (fun j ↦ |h j|) hj₀]
        have her_le : ((T₁.erase j₀).card : ℝ) * α ≤ ∑ j ∈ T₁.erase j₀, |h j| := by
          calc ((T₁.erase j₀).card : ℝ) * α = ∑ _j ∈ T₁.erase j₀, α := by simp
            _ ≤ ∑ j ∈ T₁.erase j₀, |h j| :=
                Finset.sum_le_sum fun j hj ↦
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.le
        have hcard_er : ((T₁.erase j₀).card : ℝ) + 1 = (r : ℝ) := by
          have := Finset.card_erase_add_one hj₀
          exact_mod_cast this
        nlinarith
      have hlt_sa : (r : ℝ) * α < (s : ℝ) * α := by
        have h1 : vecL1NormOn T₁ h ≤ vecL1NormCompl T₀ h := by linarith [vecL1NormOn_nonneg S h]
        linarith
      exact Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ hα).mp hlt_sa)
  have hT₀₁_card : (T₀ ∪ T₁).card ≤ s + r :=
    (Finset.card_union_le T₀ T₁).trans (Nat.add_le_add_right hT₀_card r)
  have hsa2_le : (s : ℝ) * α ^ 2 ≤ vecL2NormSq (vecRestrict (T₀ ∪ T₁) h) := by
    have hcs1 : vecL1NormOn T₀ h ≤ Real.sqrt T₀.card * vecL2Norm (vecRestrict T₀ h) := by
      simpa only [vecL1NormOn_vecRestrict] using
        vecL1NormOn_le_sqrt_card_mul_vecL2Norm T₀ (vecRestrict T₀ h)
    have hcs2 : Real.sqrt T₀.card * vecL2Norm (vecRestrict T₀ h) ≤
        Real.sqrt s * vecL2Norm (vecRestrict (T₀ ∪ T₁) h) :=
      mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hT₀_card))
        (by
          rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
          exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
            Finset.subset_union_left fun _ _ _ ↦ sq_nonneg _))
        (vecL2Norm_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (vecL1NormOn T₀ h) ^ 2 ≤ (s : ℝ) * vecL2NormSq (vecRestrict (T₀ ∪ T₁) h) := by
      calc (vecL1NormOn T₀ h) ^ 2
        _ ≤ (Real.sqrt s * vecL2Norm (vecRestrict (T₀ ∪ T₁) h)) ^ 2 :=
            pow_le_pow_left₀ (vecL1NormOn_nonneg T₀ h) (hcs1.trans hcs2) 2
        _ = (s : ℝ) * vecL2NormSq (vecRestrict (T₀ ∪ T₁) h) := by
            rw [mul_pow, Real.sq_sqrt hs_pos.le, sq_vecL2Norm]
    have hsa2 : (s : ℝ) * α ^ 2 = (vecL1NormOn T₀ h) ^ 2 / (s : ℝ) := by
      dsimp only [α]; field_simp [hs_pos.ne']
    rw [hsa2]
    exact (div_le_iff₀ hs_pos).mpr (by linarith)
  have hv_inf : ∀ j, |vecRestrict S h j| ≤ α := fun j ↦ by
    by_cases hjS : j ∈ S
    · obtain ⟨hj0c, hj1⟩ := Finset.mem_sdiff.mp hjS
      have hle : |h j| ≤ α := not_lt.mp fun hlt ↦ hj1 (Finset.mem_filter.mpr ⟨hj0c, hlt⟩)
      simpa [hjS] using hle
    · simp [hjS, hα.le]
  have hv_l1 : vecL1Norm (vecRestrict S h) ≤ ((s - r : ℕ) : ℝ) * α := by
    rw [Nat.cast_sub hr_lt.le, vecL1Norm_vecRestrict]
    linarith
  exact ⟨T₀ ∪ T₁, S, r, α, hr_lt, hT₀₁_card, hdisj_wS, hunion_univ, hα.le, hsa2_le, hv_inf,
    hv_l1⟩

/-- **Cai–Zhang deterministic noisy $\ell_1$ recovery under $\delta_{2s} < 2 / 3$**:
if $A$ satisfies `Matrix.IsRestrictedIsometry A (2 * s) δ` with $s > 0$ and $\delta < 2 / 3$,
$z$ is $s$-sparse, $\|y - A z\|_2 \le \xi$, $\|y - A \hat{z}\|_2 \le \xi$, and
$\|\hat{z}\|_1 \le \|z\|_1$, then
$$\|\hat{z} - z\|_2 \le \frac{2\sqrt{2}\sqrt{1 + \delta}}{1 - \frac{3}{2}\delta}\,\xi.$$ -/
theorem IsRestrictedIsometry.vecL2Norm_sub_le_of_lt_two_thirds {m n : Type*} [Fintype m]
    [Fintype n] {A : Matrix m n ℝ} {s : ℕ} {δ ξ : ℝ} {y : m → ℝ}
    {z zHat : n → ℝ} (hA : A.IsRestrictedIsometry (2 * s) δ) (hs : 0 < s) (hδ : δ < 2 / 3)
    (hz_sparse : IsSparseVec s z) (hz : vecL2Norm (y - A *ᵥ z) ≤ ξ)
    (hzHat : vecL2Norm (y - A *ᵥ zHat) ≤ ξ) (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL2Norm (zHat - z) ≤ moLiRecoveryConst δ * ξ := by
  classical
  obtain ⟨T₀, hT₀_card, hz_supp⟩ := hz_sparse
  let h : n → ℝ := zHat - z
  have hξ : 0 ≤ ξ := (vecL2Norm_nonneg _).trans hz
  have hconst_pos : 0 < moLiRecoveryConst δ := moLiRecoveryConst_pos hA.delta_nonneg hδ
  have hcone : vecL1NormCompl T₀ h ≤ vecL1NormOn T₀ h := cone_of_isSparseVec hz_supp hl1
  rcases eq_or_lt_of_le (vecL1NormOn_nonneg T₀ h) with hT₀_zero | hT₀_pos
  · have hc0 : vecL1NormCompl T₀ h = 0 :=
      le_antisymm (hcone.trans_eq hT₀_zero.symm) (vecL1NormCompl_nonneg T₀ h)
    have hl1_0 : vecL1Norm h = 0 := by
      rw [← vecL1NormOn_add_vecL1NormCompl T₀ h, ← hT₀_zero, hc0, add_zero]
    have hh0 : h = 0 := vecL1Norm_eq_zero_iff.mp hl1_0
    change vecL2Norm h ≤ moLiRecoveryConst δ * ξ
    rw [hh0, vecL2Norm_zero]
    exact mul_nonneg hconst_pos.le hξ
  · obtain ⟨T₀₁, S, r, α, hr_lt, hT₀₁_card, hdisj_wS, hunion_univ, hα, hsa2_le, hv_inf, hv_l1⟩ :=
      threshold_split_of_cone hs hT₀_card hT₀_pos hcone
    let w : n → ℝ := vecRestrict T₀₁ h
    let v : n → ℝ := vecRestrict S h
    have hw_add_v : h = w + v := by
      ext j
      have hj_all : j ∈ T₀₁ ∪ S := hunion_univ ▸ Finset.mem_univ j
      by_cases hjw : j ∈ T₀₁
      · simp [w, v, hjw, Finset.disjoint_left.mp hdisj_wS hjw]
      · simp [w, v, hjw, (Finset.mem_union.mp hj_all).resolve_left hjw]
    have hv_supp : ∀ j ∉ S, v j = 0 := fun j hj ↦ by simp [v, hj]
    obtain ⟨k, lam, u, hlam0, hlam1, hv_comb, hu_supp, hu_sp, _, hu_l2⟩ :=
      exists_convex_comb_isSparseVec_of_l1_le hα hv_supp hv_inf hv_l1
    have hle_sr : ((s - r : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Nat.sub_le s r)
    have hu_l2_le_w : ∀ i, vecL2NormSq (u i) ≤ vecL2NormSq w := fun i ↦
      (hu_l2 i).trans ((mul_le_mul_of_nonneg_right hle_sr (sq_nonneg α)).trans hsa2_le)
    have hv_l2_le_w : vecL2NormSq v ≤ vecL2NormSq w :=
      (vecL2NormSq_le_of_l1_le hα hv_inf hv_l1).trans
        ((mul_le_mul_of_nonneg_right hle_sr (sq_nonneg α)).trans hsa2_le)
    have hh_le_sqrt2_w : vecL2Norm h ≤ Real.sqrt 2 * vecL2Norm w := by
      have hdot0 : dotProduct w v = 0 := Finset.sum_eq_zero fun j _ ↦ by
        by_cases hjw : j ∈ T₀₁
        · simp [v, Finset.disjoint_left.mp hdisj_wS hjw]
        · simp [w, hjw]
      have hh_sq : vecL2NormSq h ≤ 2 * vecL2NormSq w := by
        rw [hw_add_v, vecL2NormSq_add, hdot0]; linarith
      rw [vecL2Norm_def, vecL2Norm_def, ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hh_sq
    have hw_sp : IsSparseVec (2 * s) w :=
      ⟨T₀₁, hT₀₁_card.trans (by omega), fun j hj ↦ by simp [w, hj]⟩
    have hterm : ∀ i, (1 - (3 / 2 : ℝ) * δ) * vecL2NormSq w ≤
        dotProduct (A *ᵥ w) (A *ᵥ (w + u i)) := fun i ↦
      cai_zhang_atom_inner_lower hA hT₀₁_card hr_lt.le (fun j hj ↦ by simp [w, hj])
        (hu_sp i) (fun j hj ↦ hu_supp i j (Finset.disjoint_left.mp hdisj_wS hj)) (hu_l2_le_w i)
    have hcomb_h : h = ∑ i : Fin k, lam i • (w + u i) := by
      calc h = (1 : ℝ) • w + v := by rw [hw_add_v, one_smul]
        _ = (∑ i : Fin k, lam i) • w + ∑ i : Fin k, lam i • u i := by rw [hlam1, hv_comb]
        _ = (∑ i : Fin k, lam i • w) + ∑ i : Fin k, lam i • u i := by rw [Finset.sum_smul]
        _ = ∑ i : Fin k, (lam i • w + lam i • u i) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin k, lam i • (w + u i) :=
            Finset.sum_congr rfl fun i _ ↦ (smul_add (lam i) w (u i)).symm
    have hlower_dot : (1 - (3 / 2 : ℝ) * δ) * vecL2NormSq w ≤ dotProduct (A *ᵥ w) (A *ᵥ h) := by
      have hdot_sum : dotProduct (A *ᵥ w) (A *ᵥ h) =
          ∑ i : Fin k, lam i * dotProduct (A *ᵥ w) (A *ᵥ (w + u i)) := by
        rw [hcomb_h, mulVec_finset_sum, dotProduct_finset_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [hdot_sum]
      calc (1 - (3 / 2 : ℝ) * δ) * vecL2NormSq w
        _ = (∑ i : Fin k, lam i) * ((1 - (3 / 2 : ℝ) * δ) * vecL2NormSq w) := by
            rw [hlam1, one_mul]
        _ = ∑ i : Fin k, lam i * ((1 - (3 / 2 : ℝ) * δ) * vecL2NormSq w) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin k, lam i * dotProduct (A *ᵥ w) (A *ᵥ (w + u i)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (hlam0 i)
    have hAh : vecL2Norm (A *ᵥ h) ≤ 2 * ξ := by
      have hdiff : A *ᵥ h = (y - A *ᵥ z) - (y - A *ᵥ zHat) := by
        simp only [h, mulVec_sub]; abel
      rw [hdiff]
      linarith [vecL2Norm_sub_le (y - A *ᵥ z) (y - A *ᵥ zHat)]
    have hupper_dot : dotProduct (A *ᵥ w) (A *ᵥ h) ≤
        2 * Real.sqrt (1 + δ) * ξ * vecL2Norm w := calc
      dotProduct (A *ᵥ w) (A *ᵥ h)
        ≤ |dotProduct (A *ᵥ w) (A *ᵥ h)| := le_abs_self _
      _ ≤ vecL2Norm (A *ᵥ w) * vecL2Norm (A *ᵥ h) := abs_dotProduct_le_vecL2Norm_mul _ _
      _ ≤ (Real.sqrt (1 + δ) * vecL2Norm w) * (2 * ξ) :=
          mul_le_mul (hA.vecL2Norm_mulVec_le hw_sp) hAh (vecL2Norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))
      _ = 2 * Real.sqrt (1 + δ) * ξ * vecL2Norm w := by ring
    have hden : 0 < 1 - (3 / 2 : ℝ) * δ := by linarith
    have hw_bound : vecL2Norm w ≤ 2 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ) * ξ := by
      rcases eq_or_lt_of_le (vecL2Norm_nonneg w) with hw0 | hw_pos
      · rw [← hw0]
        exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hden.le) hξ
      · have hsq_in : (1 - (3 / 2 : ℝ) * δ) * (vecL2Norm w) ^ 2 ≤
            2 * Real.sqrt (1 + δ) * ξ * vecL2Norm w := by
          rw [sq_vecL2Norm]; exact hlower_dot.trans hupper_dot
        have hw_mul : (1 - (3 / 2 : ℝ) * δ) * vecL2Norm w ≤ 2 * Real.sqrt (1 + δ) * ξ := by
          nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
    calc vecL2Norm (zHat - z)
      _ = vecL2Norm h := rfl
      _ ≤ Real.sqrt 2 * vecL2Norm w := hh_le_sqrt2_w
      _ ≤ Real.sqrt 2 * (2 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ) * ξ) :=
          mul_le_mul_of_nonneg_left hw_bound (Real.sqrt_nonneg 2)
      _ = moLiRecoveryConst δ * ξ := by
          rw [moLiRecoveryConst_def]; ring

/-- Mo–Li regime specialization ($\delta_{2s} < 0.4931$) of
`Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_of_lt_two_thirds`. -/
theorem IsRestrictedIsometry.vecL2Norm_sub_le_moLi {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {s : ℕ} {δ ξ : ℝ} {y : m → ℝ} {z zHat : n → ℝ}
    (hA : A.IsRestrictedIsometry (2 * s) δ) (hs : 0 < s) (hδ : δ < 0.4931)
    (hz_sparse : IsSparseVec s z) (hz : vecL2Norm (y - A *ᵥ z) ≤ ξ)
    (hzHat : vecL2Norm (y - A *ᵥ zHat) ≤ ξ) (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL2Norm (zHat - z) ≤ moLiRecoveryConst δ * ξ :=
  hA.vecL2Norm_sub_le_of_lt_two_thirds hs (by norm_num at *; linarith) hz_sparse hz hzHat hl1

/-- Uniform noisy $\ell_1$ recovery bound stated directly in terms of the infimum RIP constant
`A.ripConstant (2 * s) < 0.4931`. -/
theorem vecL2Norm_sub_le_of_ripConstant_lt {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {s : ℕ} {ξ : ℝ} {y : m → ℝ} {z zHat : n → ℝ}
    (hrip : A.ripConstant (2 * s) < 0.4931) (hs : 0 < s) (hz_sparse : IsSparseVec s z)
    (hz : vecL2Norm (y - A *ᵥ z) ≤ ξ) (hzHat : vecL2Norm (y - A *ᵥ zHat) ≤ ξ)
    (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL2Norm (zHat - z) ≤ moLiRecoveryConst 0.4931 * ξ := by
  have h1 := (isRestrictedIsometry_ripConstant A (2 * s)).vecL2Norm_sub_le_moLi
    hs hrip hz_sparse hz hzHat hl1
  have hξ : 0 ≤ ξ := (vecL2Norm_nonneg _).trans hz
  have hc : moLiRecoveryConst (A.ripConstant (2 * s)) ≤ moLiRecoveryConst 0.4931 :=
    moLiRecoveryConst_mono (ripConstant_nonneg A (2 * s)) hrip.le (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_right hc hξ)

end ImprovedL1Recovery

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Scaled $3 \times 4$ Walsh–Hadamard compressive sensing frame obtained from rows
$[1, 1, 1, 1]$, $[1, -1, 1, -1]$, $[1, 1, -1, -1]$ scaled by $1 / \sqrt{3}$. -/
noncomputable def hadamardFrame3x4 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (1 / Real.sqrt 3) *
    if (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) then -1 else 1

/-- Definitional unfolding of `Matrix.hadamardFrame3x4`. -/
lemma hadamardFrame3x4_def :
    hadamardFrame3x4 = Matrix.of fun (i : Fin 3) (j : Fin 4) ↦ (1 / Real.sqrt 3) *
      if (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) then -1 else 1 := rfl

/-- Entrywise evaluation of `Matrix.hadamardFrame3x4`. -/
@[simp, grind =] lemma hadamardFrame3x4_apply (i : Fin 3) (j : Fin 4) :
    hadamardFrame3x4 i j = (1 / Real.sqrt 3) *
      if (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) then -1 else 1 := rfl

private lemma hadamardFrame3x4_vecL2NormSq (v : Fin 4 → ℝ) :
    3 * vecL2NormSq (hadamardFrame3x4 *ᵥ v) =
      4 * vecL2NormSq v - (v 0 - v 1 - v 2 + v 3) ^ 2 := by
  have hsq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [vecL2NormSq_def, vecL2NormSq_def, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [mulVec, dotProduct, Fin.isValue, hadamardFrame3x4_apply, one_div, zero_ne_one,
    false_and, Fin.reduceEq, or_self, ↓reduceIte, mul_one, Fin.sum_univ_four, true_and, or_false,
    mul_ite, mul_neg, ite_mul, neg_mul, or_true, false_or]
  calc _
    _ = 3 * (Real.sqrt 3)⁻¹ ^ 2 * ((v 0 + v 1 + v 2 + v 3) ^ 2 +
          (v 0 - v 1 + v 2 - v 3) ^ 2 + (v 0 + v 1 - v 2 - v 3) ^ 2) := by ring
    _ = 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 - v 1 - v 2 + v 3) ^ 2 := by
        rw [hsq]; ring

/-- `Matrix.hadamardFrame3x4` satisfies the order-$2$ Restricted Isometry Property with constant
$\delta = 1 / 3$. -/
theorem hadamardFrame3x4_isRestrictedIsometry :
    hadamardFrame3x4.IsRestrictedIsometry 2 (1 / 3) := by
  rw [isRestrictedIsometry_iff]
  refine ⟨by norm_num, fun v ⟨S, hS, hv⟩ ↦ ?_⟩
  have hid := hadamardFrame3x4_vecL2NormSq v
  have hup : vecL2NormSq (hadamardFrame3x4 *ᵥ v) ≤ (1 + 1 / 3 : ℝ) * vecL2NormSq v := by
    nlinarith [sq_nonneg (v 0 - v 1 - v 2 + v 3)]
  have hmissing : (v 0 - v 1 - v 2 + v 3) ^ 2 ≤ 2 * vecL2NormSq v := by
    let c : Fin 4 → ℝ := ![1, -1, -1, 1]
    have hsum_eq : v 0 - v 1 - v 2 + v 3 = ∑ j ∈ S, c j * v j := by
      have huniv : (∑ j : Fin 4, c j * v j) = ∑ j ∈ S, c j * v j := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro j _ hjS
        simp [hv j hjS]
      rw [← huniv, Fin.sum_univ_four]
      simp [c]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S c v
    have hc2 : ∑ j ∈ S, c j ^ 2 = (S.card : ℝ) := by
      calc ∑ j ∈ S, c j ^ 2 = ∑ _j ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ by fin_cases j <;> norm_num [c]
        _ = (S.card : ℝ) := by simp
    have hv2 : ∑ j ∈ S, v j ^ 2 = vecL2NormSq v := by
      rw [vecL2NormSq_def]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by simp [hv j hjS]
    rw [hsum_eq]
    calc (∑ j ∈ S, c j * v j) ^ 2
      _ ≤ (∑ j ∈ S, c j ^ 2) * ∑ j ∈ S, v j ^ 2 := hcs
      _ = (S.card : ℝ) * vecL2NormSq v := by rw [hc2, hv2]
      _ ≤ 2 * vecL2NormSq v :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (vecL2NormSq_nonneg v)
  have hlow : (1 - 1 / 3 : ℝ) * vecL2NormSq v ≤ vecL2NormSq (hadamardFrame3x4 *ᵥ v) := by
    linarith
  exact ⟨hlow, hup⟩

/-- The order-$2$ infimum RIP constant of `Matrix.hadamardFrame3x4` is at most $1 / 3$. -/
theorem hadamardFrame3x4_ripConstant_le : hadamardFrame3x4.ripConstant 2 ≤ 1 / 3 :=
  (ripConstant_le_iff hadamardFrame3x4 2 (1 / 3)).mpr
    ⟨by norm_num, hadamardFrame3x4_isRestrictedIsometry⟩

/-- The order-$2$ infimum RIP constant of `Matrix.hadamardFrame3x4` equals $1 / 3$. -/
theorem hadamardFrame3x4_ripConstant_eq : hadamardFrame3x4.ripConstant 2 = 1 / 3 := by
  refine le_antisymm hadamardFrame3x4_ripConstant_le ?_
  let v : Fin 4 → ℝ := ![1, -1, 0, 0]
  have hv_sp : IsSparseVec 2 v := ⟨{0, 1}, by decide, fun j hj ↦ by
    fin_cases j <;> simp_all [v]⟩
  have hv_sq : vecL2NormSq v = 2 := by
    rw [vecL2NormSq_def, Fin.sum_univ_four]; norm_num [v]
  have hRv_sq : vecL2NormSq (hadamardFrame3x4 *ᵥ v) = 4 / 3 := by
    have hid := hadamardFrame3x4_vecL2NormSq v
    rw [hv_sq] at hid
    norm_num [v] at hid
    linarith
  have hlow := (isRestrictedIsometry_ripConstant hadamardFrame3x4 2).lower_bound hv_sp
  rw [hv_sq, hRv_sq] at hlow
  linarith

/-- Positive $1$-sparse noisy $\ell_1$ recovery witness for `Matrix.hadamardFrame3x4`. -/
theorem hadamardFrame3x4_l1_recovery {ξ : ℝ} {y : Fin 3 → ℝ} {z zHat : Fin 4 → ℝ}
    (hz_sparse : IsSparseVec 1 z) (hz : vecL2Norm (y - hadamardFrame3x4 *ᵥ z) ≤ ξ)
    (hzHat : vecL2Norm (y - hadamardFrame3x4 *ᵥ zHat) ≤ ξ)
    (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL2Norm (zHat - z) ≤ moLiRecoveryConst 0.4931 * ξ :=
  vecL2Norm_sub_le_of_ripConstant_lt
    (hadamardFrame3x4_ripConstant_le.trans_lt (by norm_num))
    Nat.one_pos hz_sparse hz hzHat hl1

/-- Concrete inhabited recovery instance on `Matrix.hadamardFrame3x4` with nonzero $1$-sparse
signal $z = (1, 0, 0, 0)$ and nonzero noise budget $\xi = 1 / 4$. -/
theorem hadamardFrame3x4_l1_recovery_concrete :
    let z : Fin 4 → ℝ := ![1, 0, 0, 0]
    let zHat : Fin 4 → ℝ := ![3 / 4, 0, 0, 0]
    let y : Fin 3 → ℝ := hadamardFrame3x4 *ᵥ z
    IsSparseVec 1 z ∧ vecL2Norm (y - hadamardFrame3x4 *ᵥ z) ≤ (1 / 4 : ℝ) ∧
      vecL2Norm (y - hadamardFrame3x4 *ᵥ zHat) ≤ (1 / 4 : ℝ) ∧
      vecL1Norm zHat ≤ vecL1Norm z ∧
      vecL2Norm (zHat - z) ≤ moLiRecoveryConst 0.4931 * (1 / 4 : ℝ) := by
  intro z zHat y
  have hz_sp : IsSparseVec 1 z := ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [z]⟩
  have hz_err : vecL2Norm (y - hadamardFrame3x4 *ᵥ z) ≤ (1 / 4 : ℝ) := by
    simp only [y, sub_self, vecL2Norm_zero]; norm_num
  have hRz_sq : vecL2NormSq (hadamardFrame3x4 *ᵥ z) = 1 := by
    have hid := hadamardFrame3x4_vecL2NormSq z
    have hsq : vecL2NormSq z = 1 := by rw [vecL2NormSq_def, Fin.sum_univ_four]; norm_num [z]
    rw [hsq] at hid
    norm_num [z] at hid
    linarith
  have hzHat_err : vecL2Norm (y - hadamardFrame3x4 *ᵥ zHat) ≤ (1 / 4 : ℝ) := by
    have hdiff : y - hadamardFrame3x4 *ᵥ zHat = (1 / 4 : ℝ) • (hadamardFrame3x4 *ᵥ z) := by
      have hzdiff : z - zHat = (1 / 4 : ℝ) • z := by
        ext j; fin_cases j <;> norm_num [z, zHat]
      rw [← mulVec_sub, hzdiff, mulVec_smul]
    rw [hdiff, vecL2Norm_smul, vecL2Norm_def, hRz_sq, Real.sqrt_one, mul_one]
    norm_num
  have hl1 : vecL1Norm zHat ≤ vecL1Norm z := by
    rw [vecL1Norm_def, vecL1Norm_def, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [z, zHat]
  exact ⟨hz_sp, hz_err, hzHat_err, hl1,
    hadamardFrame3x4_l1_recovery hz_sp hz_err hzHat_err hl1⟩

/-- Rank-one $1 \times 2$ design matrix $\begin{pmatrix} 1 & 0 \end{pmatrix}$ annihilating the
second coordinate vector. -/
def coordProj1x2 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.coordProj1x2`. -/
lemma coordProj1x2_def :
    coordProj1x2 = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.coordProj1x2`. -/
@[simp, grind =] lemma coordProj1x2_apply (i : Fin 1) (j : Fin 2) :
    coordProj1x2 i j = if j = 0 then 1 else 0 := rfl

/-- The order-$2$ infimum RIP constant of `Matrix.coordProj1x2` is at least $1$, violating every
RIP recovery threshold $\delta_{2s} < 2 / 3$. -/
theorem one_le_coordProj1x2_ripConstant : 1 ≤ coordProj1x2.ripConstant 2 := by
  let v : Fin 2 → ℝ := ![0, 1]
  have hv_sp : IsSparseVec 2 v := ⟨{1}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [v]⟩
  have hv_sq : vecL2NormSq v = 1 := by
    rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num [v]
  have hNv : coordProj1x2 *ᵥ v = 0 := by
    ext i; fin_cases i; simp [mulVec, dotProduct, v]
  have hlow := (isRestrictedIsometry_ripConstant coordProj1x2 2).lower_bound hv_sp
  rw [hNv, vecL2NormSq_zero, hv_sq, mul_one] at hlow
  linarith

/-- Negative witness: for `Matrix.coordProj1x2`, noiseless $\ell_1$ recovery fails for the
$1$-sparse signal $z = (0, 1)$ and candidate $\hat{z} = (0, 0)$. -/
theorem exists_coordProj1x2_l1_recovery_failure :
    ∃ (y : Fin 1 → ℝ) (z zHat : Fin 2 → ℝ),
      IsSparseVec 1 z ∧ vecL2Norm (y - coordProj1x2 *ᵥ z) ≤ 0 ∧
      vecL2Norm (y - coordProj1x2 *ᵥ zHat) ≤ 0 ∧
      vecL1Norm zHat ≤ vecL1Norm z ∧ 0 < vecL2Norm (zHat - z) := by
  refine ⟨0, ![0, 1], 0, ⟨{1}, by simp, fun j hj ↦ by fin_cases j <;> simp_all⟩, ?_, ?_, ?_, ?_⟩
  · have hNz : coordProj1x2 *ᵥ (![0, 1] : Fin 2 → ℝ) = 0 := by
      ext i; fin_cases i; simp [mulVec, dotProduct]
    rw [hNz, sub_zero, vecL2Norm_zero]
  · rw [mulVec_zero, sub_zero, vecL2Norm_zero]
  · rw [vecL1Norm_zero]; exact vecL1Norm_nonneg _
  · rw [zero_sub, vecL2Norm_neg, vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]
    norm_num

end Witnesses

end Matrix
