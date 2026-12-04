module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering

/-!
# Polytope Decomposition and Cai–Zhang Complex Sparse Recovery under $\delta_{2s} < 1 / \sqrt{2}$

Sparse polytope decomposition over $\mathbb{R}$ and $\mathbb{C}$ and the Cai–Zhang deterministic
$\ell_2$ sparse recovery theorem for complex matrices satisfying `IsComplexRestrictedIsometry` of
order $2s$ with $\delta < 1 / \sqrt{2}$:

1. **Complex $\ell_1$ norms & best $s$-term approximation**: `Matrix.complexVecL1NormOn`,
   `Matrix.complexVecL1Norm`, `Matrix.complexVecL1NormCompl`, `Matrix.complexBestSparseApprox`,
   `Matrix.complexBestSparseError`, and $\ell_1$-optimality among $s$-sparse complex vectors.
2. **Polytope decomposition**: `Matrix.real_polytope_decomposition` and
   `Matrix.complex_polytope_decomposition`.
3. **Cai–Zhang $\ell_2$ recovery under $\delta_{2s} < 1 / \sqrt{2}$**: `Matrix.caiZhangC2`,
   `Matrix.caiZhangC3`, positivity/monotonicity, and
   `Matrix.IsComplexRestrictedIsometry.l2_sub_le_caiZhang` / `..._of_argmin`.
4. **Concrete witnesses (under standard Lean axioms)**: `Fin 2` positive identity witness,
   `Fin 2` zero-matrix failure witness, and `Fin 2 × Fin 3` $\ell_1$-cone sharpness witness.

 `\label{def:cz-complex-l1-best-sparse}`,
`\label{lem:cz-best-sparse-error}`, `\label{lem:cz-real-polytope}`,
`\label{lem:cz-complex-polytope}`, `\label{def:cz-constants}`,
`\label{lem:cz-constants-pos-mono}`, `\label{thm:cz-l2-recovery}`, and `\label{prop:cz-witnesses}`.
T. T. Cai and A. Zhang (2014), *IEEE Trans. Inform. Theory* 60(1), 122–132;
S. Foucart (2017), *Flavors of compressive sensing*, Springer PROMS 204, Section 2.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Matrix

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a]

private lemma norm_toLp_two_sq {n : Type*} [Fintype n] (z : n → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = ∑ j : n, ‖z j‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℂ) (WithLp.toLp 2 z)

/-! ### 1. Complex coordinate $\ell_1$ norms and best $s$-term sparse approximation -/

section ComplexBestSparse

variable {n : Type*}

/-- Active-set $\ell_1$ seminorm $\|x_S\|_1 = \sum_{j \in S} \|x_j\|$ for $x : n \to \mathbb{C}$. -/
noncomputable def complexVecL1NormOn (S : Finset n) (x : n → ℂ) : ℝ := ∑ j ∈ S, ‖x j‖

/-- Definitional unfolding of `Matrix.complexVecL1NormOn`. -/
lemma complexVecL1NormOn_def (S : Finset n) (x : n → ℂ) :
    complexVecL1NormOn S x = ∑ j ∈ S, ‖x j‖ := rfl

/-- The active-set $\ell_1$ seminorm on the empty finset is zero. -/
@[simp, grind =] lemma complexVecL1NormOn_empty (x : n → ℂ) :
    complexVecL1NormOn (∅ : Finset n) x = 0 := by simp [complexVecL1NormOn]

/-- The active-set $\ell_1$ seminorm of the zero vector is zero. -/
@[simp, grind =] lemma complexVecL1NormOn_zero (S : Finset n) :
    complexVecL1NormOn S (0 : n → ℂ) = 0 := by simp [complexVecL1NormOn]

/-- The active-set $\ell_1$ seminorm is invariant under negation. -/
@[simp, grind =] lemma complexVecL1NormOn_neg (S : Finset n) (x : n → ℂ) :
    complexVecL1NormOn S (-x) = complexVecL1NormOn S x := by simp [complexVecL1NormOn]

/-- Absolute homogeneity of `Matrix.complexVecL1NormOn` under complex scalar multiplication. -/
@[simp, grind =] lemma complexVecL1NormOn_smul (S : Finset n) (c : ℂ) (x : n → ℂ) :
    complexVecL1NormOn S (c • x) = ‖c‖ * complexVecL1NormOn S x := by
  simp [complexVecL1NormOn, Finset.mul_sum]

/-- Nonnegativity of `Matrix.complexVecL1NormOn`. -/
lemma complexVecL1NormOn_nonneg (S : Finset n) (x : n → ℂ) : 0 ≤ complexVecL1NormOn S x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma complexVecL1NormOn_sub_le (S : Finset n) (u v : n → ℂ) :
    complexVecL1NormOn S u - complexVecL1NormOn S v ≤ complexVecL1NormOn S (u - v) := by
  rw [complexVecL1NormOn, complexVecL1NormOn, complexVecL1NormOn, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ ↦ norm_sub_norm_le (u j) (v j)

private noncomputable def complexVecRestrict (S : Finset n) (x : n → ℂ) : n → ℂ := by
  classical exact fun j ↦ if j ∈ S then x j else 0

private lemma complexVecRestrict_apply [DecidableEq n] (S : Finset n) (x : n → ℂ) (j : n) :
    complexVecRestrict S x j = if j ∈ S then x j else 0 := by
  classical simp [complexVecRestrict]

variable [Fintype n]

/-- Coordinate $\ell_1$ norm $\|x\|_1 = \sum_{j \in n} \|x_j\|$ of a complex vector. -/
noncomputable def complexVecL1Norm (x : n → ℂ) : ℝ := ∑ j : n, ‖x j‖

/-- Definitional unfolding of `Matrix.complexVecL1Norm`. -/
lemma complexVecL1Norm_def (x : n → ℂ) : complexVecL1Norm x = ∑ j : n, ‖x j‖ := rfl

/-- The coordinate $\ell_1$ norm of the zero vector is zero. -/
@[simp, grind =] lemma complexVecL1Norm_zero : complexVecL1Norm (0 : n → ℂ) = 0 := by
  simp [complexVecL1Norm]

/-- The coordinate $\ell_1$ norm is invariant under negation. -/
@[simp, grind =] lemma complexVecL1Norm_neg (x : n → ℂ) :
    complexVecL1Norm (-x) = complexVecL1Norm x := by simp [complexVecL1Norm]

/-- Absolute homogeneity of `Matrix.complexVecL1Norm` under complex scalar multiplication. -/
@[simp, grind =] lemma complexVecL1Norm_smul (c : ℂ) (x : n → ℂ) :
    complexVecL1Norm (c • x) = ‖c‖ * complexVecL1Norm x := by
  simp [complexVecL1Norm, Finset.mul_sum]

/-- Nonnegativity of `Matrix.complexVecL1Norm`. -/
lemma complexVecL1Norm_nonneg (x : n → ℂ) : 0 ≤ complexVecL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The complex coordinate $\ell_1$ norm vanishes if and only if the vector is zero. -/
@[simp, grind =] lemma complexVecL1Norm_eq_zero_iff {x : n → ℂ} :
    complexVecL1Norm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ norm_eq_zero.mp ?_, fun h ↦ h ▸ complexVecL1Norm_zero⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg (x k)).mp h j (Finset.mem_univ j)

/-- Inactive-set $\ell_1$ seminorm $\|x_{S^c}\|_1 = \|x\|_1 - \|x_S\|_1$. -/
noncomputable def complexVecL1NormCompl (S : Finset n) (x : n → ℂ) : ℝ :=
  complexVecL1Norm x - complexVecL1NormOn S x

/-- Definitional unfolding of `Matrix.complexVecL1NormCompl`. -/
lemma complexVecL1NormCompl_def (S : Finset n) (x : n → ℂ) :
    complexVecL1NormCompl S x = complexVecL1Norm x - complexVecL1NormOn S x := rfl

/-- Splitting identity $\|x_S\|_1 + \|x_{S^c}\|_1 = \|x\|_1$. -/
@[simp, grind =] lemma complexVecL1NormOn_add_complexVecL1NormCompl (S : Finset n) (x : n → ℂ) :
    complexVecL1NormOn S x + complexVecL1NormCompl S x = complexVecL1Norm x := add_sub_cancel _ _

/-- Under `[DecidableEq n]`, `complexVecL1NormCompl S x` equals `complexVecL1NormOn Sᶜ x`. -/
lemma complexVecL1NormCompl_eq_complexVecL1NormOn_compl [DecidableEq n] (S : Finset n)
    (x : n → ℂ) : complexVecL1NormCompl S x = complexVecL1NormOn Sᶜ x := by
  rw [complexVecL1NormCompl, complexVecL1Norm, complexVecL1NormOn, complexVecL1NormOn,
    ← Finset.sum_add_sum_compl S fun j ↦ ‖x j‖]; ring

/-- Nonnegativity of `Matrix.complexVecL1NormCompl`. -/
lemma complexVecL1NormCompl_nonneg (S : Finset n) (x : n → ℂ) :
    0 ≤ complexVecL1NormCompl S x := by
  classical
  rw [complexVecL1NormCompl_eq_complexVecL1NormOn_compl]
  exact complexVecL1NormOn_nonneg Sᶜ x

private lemma complexVecRestrict_support (S : Finset n) (x : n → ℂ) :
    complexSparseSupport (complexVecRestrict S x) ⊆ S := by
  classical
  exact complexSparseSupport_subset_iff.mpr fun j hj ↦ by simp [complexVecRestrict_apply, hj]

private lemma complexVecL1NormOn_le_sqrt_card_mul_norm_toLp (S : Finset n) (x : n → ℂ) :
    complexVecL1NormOn S x ≤ Real.sqrt S.card * ‖WithLp.toLp 2 x‖ := by
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_toLp_two_sq]
  calc (complexVecL1NormOn S x) ^ 2
    _ = (∑ j ∈ S, (1 : ℝ) * ‖x j‖) ^ 2 := by simp [complexVecL1NormOn]
    _ ≤ (∑ _j ∈ S, (1 : ℝ) ^ 2) * ∑ j ∈ S, ‖x j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S _ _
    _ ≤ (S.card : ℝ) * ∑ j : n, ‖x j‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖x j‖) (Nat.cast_nonneg _)

/-- Best $s$-term complex coordinate approximation obtained by keeping a top-magnitude support of
size $\min(s, |n|)$. -/
noncomputable def complexBestSparseApprox (s : ℕ) (v : n → ℂ) : n → ℂ := by
  classical
  exact fun j ↦
    if j ∈ Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖)) then v j else 0

/-- Definitional unfolding of `Matrix.complexBestSparseApprox`. -/
lemma complexBestSparseApprox_def (s : ℕ) (v : n → ℂ) :
    complexBestSparseApprox s v = (by
      classical
      exact fun j ↦
        if j ∈ Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖))
        then v j else 0) := rfl

/-- Best $s$-term $\ell_1$ approximation error $\sigma_s(v)_1$ of a complex vector $v$. -/
noncomputable def complexBestSparseError (s : ℕ) (v : n → ℂ) : ℝ :=
  complexVecL1NormCompl (Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖))) v

/-- Definitional unfolding of `Matrix.complexBestSparseError`. -/
lemma complexBestSparseError_def (s : ℕ) (v : n → ℂ) :
    complexBestSparseError s v = complexVecL1NormCompl
      (Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖))) v := rfl

/-- The best $s$-term complex approximation `Matrix.complexBestSparseApprox s v` is $s$-sparse. -/
theorem isComplexSparseVec_complexBestSparseApprox (s : ℕ) (v : n → ℂ) :
    IsComplexSparseVec s (complexBestSparseApprox s v) := by
  classical
  set T₀ := Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖))
  have hT₀ := Classical.choose_spec (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖))
  exact isComplexSparseVec_of_support_subset (T := T₀)
    (complexSparseSupport_subset_iff.mpr fun j hj ↦ by simp [complexBestSparseApprox_def, T₀, hj])
    ((isTopMagnitudeSupport_iff.mp hT₀).1.le.trans (min_le_left s (Fintype.card n)))

/-- Nonnegativity of `Matrix.complexBestSparseError`. -/
theorem complexBestSparseError_nonneg (s : ℕ) (v : n → ℂ) : 0 ≤ complexBestSparseError s v :=
  complexVecL1NormCompl_nonneg _ v

/-- `Matrix.complexBestSparseError s v` equals $\|v - \mathrm{complexBestSparseApprox}\;s\;v\|_1$.
-/
theorem complexBestSparseError_eq_l1_sub (s : ℕ) (v : n → ℂ) :
    complexBestSparseError s v = ∑ j : n, ‖v j - complexBestSparseApprox s v j‖ := by
  classical
  set T₀ := Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖))
  rw [complexBestSparseError_def, complexVecL1NormCompl_eq_complexVecL1NormOn_compl,
    complexVecL1NormOn, ← Finset.sum_add_sum_compl T₀
      (fun j ↦ ‖v j - complexBestSparseApprox s v j‖)]
  have h1 : ∑ j ∈ T₀, ‖v j - complexBestSparseApprox s v j‖ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [complexBestSparseApprox_def, T₀, hj]
  have h2 : ∑ j ∈ T₀ᶜ, ‖v j - complexBestSparseApprox s v j‖ = ∑ j ∈ T₀ᶜ, ‖v j‖ :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [complexBestSparseApprox_def, T₀, Finset.mem_compl.mp hj]
  rw [h1, h2, zero_add]

/-- Best $s$-term $\ell_1$ optimality: $\sigma_s(v)_1 \le \|v - h\|_1$ for every $s$-sparse $h$. -/
theorem complexBestSparseError_le_l1_sub_of_isComplexSparseVec (s : ℕ) (v : n → ℂ)
    {h : n → ℂ} (hh : IsComplexSparseVec s h) :
    complexBestSparseError s v ≤ ∑ j : n, ‖v j - h j‖ := by
  classical
  set T₀ := Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖))
  have hT₀ := isTopMagnitudeSupport_iff.mp
    (Classical.choose_spec (exists_isTopMagnitudeSupport s (fun k ↦ ‖v k‖)))
  set T := complexSparseSupport h
  have hcard_sdiff : (T \ T₀).card ≤ (T₀ \ T).card := by
    have hT_le_T₀ : T.card ≤ T₀.card := hT₀.1 ▸ le_min hh (Finset.card_le_univ T)
    have h1 := Finset.card_sdiff_add_card_inter T T₀
    have h2 := Finset.card_sdiff_add_card_inter T₀ T; rw [Finset.inter_comm T₀ T] at h2; omega
  have hsdiff_le : ∑ i' ∈ T \ T₀, ‖v i'‖ ≤ ∑ i ∈ T₀ \ T, ‖v i‖ := by
    by_cases hemp : (T \ T₀) = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (T \ T₀) (fun i' ↦ ‖v i'‖)
      (Finset.nonempty_iff_ne_empty.mpr hemp)
    refine ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (norm_nonneg (v i₀)) hcard_sdiff)).trans
      (Finset.card_nsmul_le_sum (T₀ \ T) (fun i ↦ ‖v i‖) ‖v i₀‖ fun i hi ↦ ?_)
    simpa [abs_of_nonneg (norm_nonneg _)] using
      hT₀.2 i (Finset.mem_sdiff.mp hi).1 i₀ (Finset.mem_sdiff.mp hi₀).2
  have hsum_T_le : complexVecL1NormOn T v ≤ complexVecL1NormOn T₀ v := by
    rw [complexVecL1NormOn, complexVecL1NormOn]
    have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T T₀) (f := fun i ↦ ‖v i‖)).symm
    have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter T₀ T) (f := fun i ↦ ‖v i‖)).symm
    rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm T₀ T] at h2; linarith
  have hcompl : complexVecL1NormCompl T v ≤ ∑ j : n, ‖v j - h j‖ := by
    rw [complexVecL1NormCompl_eq_complexVecL1NormOn_compl, complexVecL1NormOn]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)
    have hj0 : h j = 0 := not_not.mp fun hne ↦
      (Finset.mem_compl.mp hj) (mem_complexSparseSupport_iff.mpr hne)
    simp [hj0]
  rw [complexBestSparseError_def, complexVecL1NormCompl_def]
  linarith [complexVecL1NormCompl_def T v]

end ComplexBestSparse

/-! ### 2. Sparse Polytope Decomposition Lemmas -/

section PolytopeDecomposition

private lemma real_polytope_shift {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {α : ℝ}
    {u : n → ℝ} (hu0 : ∀ j, 0 ≤ u j) (huα : ∀ j, u j ≤ α) (husum : ∑ j, u j ≤ (r : ℝ) * α)
    {a b : n} (hab : a ≠ b) (ha : 0 < u a ∧ u a < α) (hb : 0 < u b ∧ u b < α) :
    let t : ℝ := min (α - u a) (u b)
    let u' : n → ℝ := fun j ↦ u j + (if j = a then t else 0) - (if j = b then t else 0)
    0 < t ∧ (∀ j, 0 ≤ u' j ∧ u' j ≤ α) ∧ ∑ j, u' j ≤ (r : ℝ) * α ∧
      (Finset.univ.filter fun j ↦ 0 < u' j ∧ u' j < α).card <
        (Finset.univ.filter fun j ↦ 0 < u j ∧ u j < α).card := by
  classical
  intro t u'
  have ht : 0 < t := lt_min (sub_pos.mpr ha.2) hb.1
  have hu'_bnd : ∀ j, 0 ≤ u' j ∧ u' j ≤ α := fun j ↦ by
    dsimp only [u']; by_cases hja : j = a <;> by_cases hjb : j = b
    · exact False.elim (hab (hja.symm.trans hjb))
    · rw [hja]; simp only [↓reduceIte, hab]
      exact ⟨by linarith [ha.1, ht], by linarith [min_le_left (α - u a) (u b)]⟩
    · rw [hjb]; simp only [↓reduceIte, hab.symm]
      exact ⟨by linarith [min_le_right (α - u a) (u b)], by linarith [hb.2, ht]⟩
    · simp [hja, hjb, hu0 j, huα j]
  have hu'_sum : ∑ j, u' j ≤ (r : ℝ) * α := by
    have hsum : ∑ j, u' j = ∑ j, u j := by
      simp only [u', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; ring
    linarith
  have hlt : (Finset.univ.filter fun j ↦ 0 < u' j ∧ u' j < α).card <
      (Finset.univ.filter fun j ↦ 0 < u j ∧ u j < α).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
    · have hj' := (Finset.mem_filter.mp hj).2
      by_cases hja : j = a
      · exact hja ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
      by_cases hjb : j = b
      · exact hjb ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [u', hja, hjb] using hj'⟩
    · have ha_m : a ∈ Finset.univ.filter fun j ↦ 0 < u j ∧ u j < α :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
      have hb_m : b ∈ Finset.univ.filter fun j ↦ 0 < u j ∧ u j < α :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      rcases min_cases (α - u a) (u b) with ⟨_, _⟩ | ⟨_, _⟩
      · have hm := (Finset.mem_filter.mp (heq.symm ▸ ha_m)).2
        have hv : u' a = α := by simp [u', hab]; linarith
        linarith [hm.2]
      · have hm := (Finset.mem_filter.mp (heq.symm ▸ hb_m)).2
        have hv : u' b = 0 := by simp [u', hab.symm]; linarith
        linarith [hm.1]
  exact ⟨ht, hu'_bnd, hu'_sum, hlt⟩

private lemma real_polytope_pivot_step {n : Type*} [Fintype n] {r : ℕ} {α : ℝ} (hα : 0 < α)
    {u : n → ℝ} (hu0 : ∀ j, 0 ≤ u j) (huα : ∀ j, u j ≤ α) (husum : ∑ j, u j ≤ (r : ℝ) * α)
    (hr_lt : r < (Finset.univ.filter fun j ↦ 0 < u j).card) :
    ∃ (u₁ u₂ : n → ℝ) (w₁ w₂ : ℝ),
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ = 1 ∧
      (∀ j, 0 ≤ u₁ j ∧ u₁ j ≤ α) ∧ ∑ j, u₁ j ≤ (r : ℝ) * α ∧
      (Finset.univ.filter fun j ↦ 0 < u₁ j ∧ u₁ j < α).card <
        (Finset.univ.filter fun j ↦ 0 < u j ∧ u j < α).card ∧
      (∀ j, 0 ≤ u₂ j ∧ u₂ j ≤ α) ∧ ∑ j, u₂ j ≤ (r : ℝ) * α ∧
      (Finset.univ.filter fun j ↦ 0 < u₂ j ∧ u₂ j < α).card <
        (Finset.univ.filter fun j ↦ 0 < u j ∧ u j < α).card ∧
      (∀ j, w₁ * u₁ j + w₂ * u₂ j = u j) := by
  classical
  let Spos : Finset n := Finset.univ.filter fun j ↦ 0 < u j
  let Seq : Finset n := Finset.univ.filter fun j ↦ u j = α
  let Smid : Finset n := Finset.univ.filter fun j ↦ 0 < u j ∧ u j < α
  have hSpos_sub : Spos ⊆ Seq ∪ Smid := fun j hj ↦ by
    rcases lt_or_eq_of_le (huα j) with hlt | heq
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2, hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
  have hSeq_le : Seq.card ≤ r := by
    have hsum_eq : (Seq.card : ℝ) * α ≤ (r : ℝ) * α := calc
      (Seq.card : ℝ) * α = ∑ _j ∈ Seq, α := by simp
      _ = ∑ j ∈ Seq, u j := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.symm
      _ ≤ ∑ j : n, u j := Finset.sum_le_univ_sum_of_nonneg hu0
      _ ≤ (r : ℝ) * α := husum
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hsum_eq hα)
  have hSeq_ne : Seq.card ≠ r := fun hcard ↦ by
    have hsum_eq : ∑ j ∈ Seq, u j = (r : ℝ) * α := calc
      ∑ j ∈ Seq, u j = ∑ _j ∈ Seq, α := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
      _ = (r : ℝ) * α := by simp [hcard]
    have hcompl0 : ∑ j ∈ Seqᶜ, u j = 0 := by
      linarith [Finset.sum_add_sum_compl Seq u, Finset.sum_nonneg (s := Seqᶜ) fun j _ ↦ hu0 j]
    have hsub_Seq : Spos ⊆ Seq := fun j hj ↦ by
      by_contra hj_not
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hu0 k).mp hcompl0 j
        (Finset.mem_compl.mpr hj_not)
      exact (Finset.mem_filter.mp hj).2.ne' h0
    have hle := (Finset.card_le_card hsub_Seq).trans hcard.le
    have hr' : r < Spos.card := hr_lt
    omega
  have hSmid_ge2 : 1 < Smid.card := by
    have hcard := (Finset.card_le_card hSpos_sub).trans (Finset.card_union_le _ _)
    have hr' : r < Spos.card := hr_lt
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hSmid_ge2
  have ha_b := (Finset.mem_filter.mp ha).2; have hb_b := (Finset.mem_filter.mp hb).2
  let t₁ := min (α - u a) (u b); let t₂ := min (α - u b) (u a)
  let u₁ : n → ℝ := fun j ↦ u j + (if j = a then t₁ else 0) - (if j = b then t₁ else 0)
  let u₂ : n → ℝ := fun j ↦ u j + (if j = b then t₂ else 0) - (if j = a then t₂ else 0)
  obtain ⟨ht₁, hu₁_b, hu₁_s, hlt₁⟩ := real_polytope_shift hu0 huα husum hab ha_b hb_b
  obtain ⟨ht₂, hu₂_b, hu₂_s, hlt₂⟩ := real_polytope_shift hu0 huα husum hab.symm hb_b ha_b
  have hden : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  refine ⟨u₁, u₂, t₂ / (t₁ + t₂), t₁ / (t₁ + t₂), div_nonneg ht₂.le hden.le,
    div_nonneg ht₁.le hden.le, by field_simp [hden.ne']; ring,
    hu₁_b, hu₁_s, hlt₁, hu₂_b, hu₂_s, hlt₂, fun j ↦ ?_⟩
  dsimp only [u₁, u₂]; by_cases hja : j = a <;> by_cases hjb : j = b
  · exact False.elim (hab (hja.symm.trans hjb))
  · rw [hja]; simp only [↓reduceIte, hab]; field_simp [hden.ne']; ring
  · rw [hjb]; simp only [↓reduceIte, hab.symm]; field_simp [hden.ne']; ring
  · simp only [hja, ↓reduceIte, hjb]; field_simp [hden.ne']; ring

/-- **Real sparse polytope decomposition**: any vector $u : n \to \mathbb{R}$ satisfying
$0 \le u_j \le \alpha$ ($\alpha > 0$) and $\sum_j u_j \le r \alpha$ is a finite convex combination
of $r$-sparse nonnegative vectors bounded entrywise by $\alpha$ and in $\ell_2^2$ by $r\alpha^2$. -/
theorem real_polytope_decomposition {n : Type*} [Fintype n] {r : ℕ} {α : ℝ} (hα : 0 < α) :
    ∀ {u : n → ℝ}, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ α) → (∑ j, u j ≤ (r : ℝ) * α) →
      ∃ (k : ℕ) (_ : 1 ≤ k) (lam : Fin k → ℝ) (y : Fin k → (n → ℝ)),
        (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ i, IsSparseVec r (y i)) ∧
          (∀ i j, 0 ≤ y i j ∧ y i j ≤ α) ∧ (∀ i, ∑ j, y i j ^ 2 ≤ (r : ℝ) * α ^ 2) ∧
          (∀ j, u j = ∑ i, lam i * y i j) := by
  classical
  intro u hu0 huα husum
  induction hm : (Finset.univ.filter fun j : n ↦ 0 < u j ∧ u j < α).card
      using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    let Spos : Finset n := Finset.univ.filter fun j ↦ 0 < u j
    by_cases hle : Spos.card ≤ r
    · refine ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ u, fun _ ↦ zero_le_one, by simp,
        fun _ ↦ ⟨Spos, hle, fun j hj ↦ le_antisymm (not_lt.mp fun hpos ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)) (hu0 j)⟩,
        fun _ j ↦ ⟨hu0 j, huα j⟩, fun _ ↦ ?_, fun j ↦ by simp⟩
      calc ∑ j : n, u j ^ 2
        _ = ∑ j ∈ Spos, u j ^ 2 := (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
            have h0 := le_antisymm (not_lt.mp fun hpos ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)) (hu0 j)
            simp [h0]).symm
        _ ≤ ∑ _j ∈ Spos, α ^ 2 := Finset.sum_le_sum fun j _ ↦
            (sq_le_sq₀ (hu0 j) hα.le).mpr (huα j)
        _ ≤ (r : ℝ) * α ^ 2 := by
            simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (sq_nonneg α)
    · obtain ⟨u₁, u₂, w₁, w₂, hw₁, hw₂, hw_sum, hu₁_b, hu₁_s, hlt₁, hu₂_b, hu₂_s, hlt₂, hcomb⟩ :=
        real_polytope_pivot_step hα hu0 huα husum (Nat.lt_of_not_ge hle)
      obtain ⟨k₁, hk₁, lam₁, y₁, hl₁, hs₁, hsp₁, hb₁, hq₁, heq₁⟩ :=
        ih _ (hm ▸ hlt₁) (fun j ↦ (hu₁_b j).1) (fun j ↦ (hu₁_b j).2) hu₁_s rfl
      obtain ⟨k₂, hk₂, lam₂, y₂, hl₂, hs₂, hsp₂, hb₂, hq₂, heq₂⟩ :=
        ih _ (hm ▸ hlt₂) (fun j ↦ (hu₂_b j).1) (fun j ↦ (hu₂_b j).2) hu₂_s rfl
      let lam : Fin (k₁ + k₂) → ℝ := Fin.addCases (fun i ↦ w₁ * lam₁ i) (fun i ↦ w₂ * lam₂ i)
      let y : Fin (k₁ + k₂) → (n → ℝ) := Fin.addCases y₁ y₂
      have hadd : ∀ {P : Fin (k₁ + k₂) → Prop}, (∀ i₁, P (Fin.castAdd k₂ i₁)) →
          (∀ i₂, P (Fin.natAdd k₁ i₂)) → ∀ i, P i := by
        intro P h₁ h₂ i; exact Fin.addCases (motive := P) h₁ h₂ i
      refine ⟨k₁ + k₂, by omega, lam, y,
        hadd (fun i₁ ↦ by simpa [lam] using mul_nonneg hw₁ (hl₁ i₁))
             (fun i₂ ↦ by simpa [lam] using mul_nonneg hw₂ (hl₂ i₂)),
        ?_,
        hadd (fun i₁ ↦ by simpa [y] using hsp₁ i₁) (fun i₂ ↦ by simpa [y] using hsp₂ i₂),
        fun i j ↦ hadd (P := fun x ↦ 0 ≤ y x j ∧ y x j ≤ α)
          (fun i₁ ↦ by simpa [y] using hb₁ i₁ j) (fun i₂ ↦ by simpa [y] using hb₂ i₂ j) i,
        hadd (fun i₁ ↦ by simpa [y] using hq₁ i₁) (fun i₂ ↦ by simpa [y] using hq₂ i₂),
        fun j ↦ ?_⟩
      · rw [Fin.sum_univ_add]
        simp only [lam, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hs₁, hs₂]
        linarith
      · rw [Fin.sum_univ_add]
        simp only [lam, y, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum,
          ← heq₁ j, ← heq₂ j]
        exact (hcomb j).symm

/-- **Complex sparse polytope decomposition**: any vector $v : n \to \mathbb{C}$ satisfying
$\|v_j\| \le \alpha$ ($\alpha > 0$) and $\sum_j \|v_j\| \le r \alpha$ is a finite convex combination
of $r$-sparse complex vectors $y_i$ supported in $\mathrm{supp}(v)$ with $\|y_{i, j}\| \le \alpha$
and $\|y_i\|_2^2 \le r \alpha^2$. -/
theorem complex_polytope_decomposition {n : Type*} [Fintype n] {r : ℕ} {α : ℝ} (hα : 0 < α)
    {v : n → ℂ} (hvα : ∀ j, ‖v j‖ ≤ α) (hvsum : ∑ j, ‖v j‖ ≤ (r : ℝ) * α) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (lam : Fin k → ℝ) (y : Fin k → (n → ℂ)),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
        (∀ i, complexSparseSupport (y i) ⊆ complexSparseSupport v) ∧
        (∀ i, IsComplexSparseVec r (y i)) ∧ (∀ i j, ‖y i j‖ ≤ α) ∧
        (∀ i, ‖WithLp.toLp 2 (y i)‖ ^ 2 ≤ (r : ℝ) * α ^ 2) ∧ (v = ∑ i, (lam i : ℂ) • y i) := by
  classical
  obtain ⟨k, hk, lam, yr, hlam_nn, hlam_sum, hyr_sp, hyr_bnd, hyr_sq, hyr_eq⟩ :=
    real_polytope_decomposition hα (fun j ↦ norm_nonneg (v j)) hvα hvsum
  let phase : n → ℂ := fun j ↦ if v j = 0 then 0 else v j / (‖v j‖ : ℂ)
  let y : Fin k → n → ℂ := fun i j ↦ (yr i j : ℂ) * phase j
  have hnorm_phase : ∀ j, v j ≠ 0 → ‖phase j‖ = 1 := fun j hvj ↦ by
    have hn : 0 < ‖v j‖ := norm_pos_iff.mpr hvj
    simp [phase, hvj, Complex.norm_real]
  have hnorm_y : ∀ i j, ‖y i j‖ ≤ yr i j := fun i j ↦ by
    by_cases hvj : v j = 0
    · simp [y, phase, hvj, (hyr_bnd i j).1]
    · simp only [y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hyr_bnd i j).1,
        hnorm_phase j hvj, mul_one, le_refl]
  refine ⟨k, hk, lam, y, hlam_nn, hlam_sum, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact complexSparseSupport_subset_iff.mpr fun j hj ↦ by
      have hv0 : v j = 0 := not_not.mp fun hne ↦ hj (mem_complexSparseSupport_iff.mpr hne)
      simp [y, phase, hv0]
  · intro i; obtain ⟨S, hS, hyr0⟩ := hyr_sp i
    exact isComplexSparseVec_of_support_subset
      (complexSparseSupport_subset_iff.mpr fun j hj ↦ by simp [y, hyr0 j hj]) hS
  · exact fun i j ↦ (hnorm_y i j).trans (hyr_bnd i j).2
  · intro i; rw [norm_toLp_two_sq]
    exact (Finset.sum_le_sum fun j _ ↦
      (sq_le_sq₀ (norm_nonneg _) (hyr_bnd i j).1).mpr (hnorm_y i j)).trans (hyr_sq i)
  · ext j; rw [Finset.sum_apply]
    by_cases hvj : v j = 0
    · simp [y, phase, hvj]
    · have hreal : (∑ i : Fin k, (lam i : ℂ) * (yr i j : ℂ)) = (‖v j‖ : ℂ) := by
        exact_mod_cast (hyr_eq j).symm
      have hn : (‖v j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hvj).ne'
      calc v j = (‖v j‖ : ℂ) * phase j := by simp [phase, hvj, mul_div_cancel₀ _ hn]
        _ = (∑ i : Fin k, (lam i : ℂ) * (yr i j : ℂ)) * phase j := by rw [hreal]
        _ = ∑ i : Fin k, ((lam i : ℂ) • y i) j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [y, mul_assoc]

end PolytopeDecomposition

/-! ### 3. Cai–Zhang Constants and Complex Sparse Recovery under $\delta_{2s} < 1 / \sqrt{2}$ -/

section CaiZhangRecovery

/-- Tail constant $C_2(\delta)$ in the Cai–Zhang $\ell_2$ sparse recovery bound under
$\delta_{2s} < 1 / \sqrt{2}$. -/
noncomputable def caiZhangC2 (δ : ℝ) : ℝ :=
  2 * (Real.sqrt 2 * (4 * (Real.sqrt 2 / 8) * δ / (1 - Real.sqrt 2 * δ) +
    Real.sqrt (2 * (Real.sqrt 2 / 8) * δ / (1 - Real.sqrt 2 * δ))) + 1)

/-- Definitional unfolding of `Matrix.caiZhangC2`. -/
lemma caiZhangC2_def (δ : ℝ) :
    caiZhangC2 δ = 2 * (Real.sqrt 2 * (4 * (Real.sqrt 2 / 8) * δ / (1 - Real.sqrt 2 * δ) +
      Real.sqrt (2 * (Real.sqrt 2 / 8) * δ / (1 - Real.sqrt 2 * δ))) + 1) := rfl

/-- Noise constant $C_3(\delta)$ in the Cai–Zhang $\ell_2$ sparse recovery bound under
$\delta_{2s} < 1 / \sqrt{2}$. -/
noncomputable def caiZhangC3 (δ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (1 + δ) / (1 - Real.sqrt 2 * δ)

/-- Definitional unfolding of `Matrix.caiZhangC3`. -/
lemma caiZhangC3_def (δ : ℝ) :
    caiZhangC3 δ = Real.sqrt 2 * Real.sqrt (1 + δ) / (1 - Real.sqrt 2 * δ) := rfl

private lemma one_sub_sqrt_two_mul_pos {δ : ℝ} (hδ : δ < 1 / Real.sqrt 2) :
    0 < 1 - Real.sqrt 2 * δ := by
  have h1 : Real.sqrt 2 * δ < 1 := by
    simpa [mul_comm] using (lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mp hδ
  linarith

/-- Strict positivity of `Matrix.caiZhangC2` on $[0, 1/\sqrt{2})$. -/
theorem caiZhangC2_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / Real.sqrt 2) :
    0 < caiZhangC2 δ := by
  have hD : 0 < 1 - Real.sqrt 2 * δ := one_sub_sqrt_two_mul_pos hδ
  have hq : 0 ≤ 4 * (Real.sqrt 2 / 8) * δ / (1 - Real.sqrt 2 * δ) := by positivity
  rw [caiZhangC2_def]; positivity

/-- Strict positivity of `Matrix.caiZhangC3` on $[0, 1/\sqrt{2})$. -/
theorem caiZhangC3_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / Real.sqrt 2) :
    0 < caiZhangC3 δ := by
  have hD : 0 < 1 - Real.sqrt 2 * δ := one_sub_sqrt_two_mul_pos hδ
  have h1 : 0 < 1 + δ := by linarith
  rw [caiZhangC3_def]; positivity

/-- Monotonicity of `Matrix.caiZhangC2` on $[0, 1/\sqrt{2})$. -/
theorem caiZhangC2_mono {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hδ₂ : δ₂ < 1 / Real.sqrt 2) : caiZhangC2 δ₁ ≤ caiZhangC2 δ₂ := by
  have hD₂ : 0 < 1 - Real.sqrt 2 * δ₂ := one_sub_sqrt_two_mul_pos hδ₂
  have hD₁₂ : 1 - Real.sqrt 2 * δ₂ ≤ 1 - Real.sqrt 2 * δ₁ := by
    nlinarith [Real.sqrt_nonneg 2]
  have hfrac : δ₁ / (1 - Real.sqrt 2 * δ₁) ≤ δ₂ / (1 - Real.sqrt 2 * δ₂) :=
    div_le_div₀ (hδ₁.trans hδ₁₂) hδ₁₂ hD₂ hD₁₂
  have hterm1 : 4 * (Real.sqrt 2 / 8) * δ₁ / (1 - Real.sqrt 2 * δ₁) ≤
      4 * (Real.sqrt 2 / 8) * δ₂ / (1 - Real.sqrt 2 * δ₂) := by
    have hc : 0 ≤ 4 * (Real.sqrt 2 / 8) := by positivity
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hfrac hc
  have hterm2 : Real.sqrt (2 * (Real.sqrt 2 / 8) * δ₁ / (1 - Real.sqrt 2 * δ₁)) ≤
      Real.sqrt (2 * (Real.sqrt 2 / 8) * δ₂ / (1 - Real.sqrt 2 * δ₂)) := by
    refine Real.sqrt_le_sqrt ?_
    have hc : 0 ≤ 2 * (Real.sqrt 2 / 8) := by positivity
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hfrac hc
  rw [caiZhangC2_def, caiZhangC2_def]; gcongr

/-- Monotonicity of `Matrix.caiZhangC3` on $[0, 1/\sqrt{2})$. -/
theorem caiZhangC3_mono {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hδ₂ : δ₂ < 1 / Real.sqrt 2) : caiZhangC3 δ₁ ≤ caiZhangC3 δ₂ := by
  have hD₂ : 0 < 1 - Real.sqrt 2 * δ₂ := one_sub_sqrt_two_mul_pos hδ₂
  have hD₁₂ : 1 - Real.sqrt 2 * δ₂ ≤ 1 - Real.sqrt 2 * δ₁ := by
    nlinarith [Real.sqrt_nonneg 2]
  have hnum : Real.sqrt 2 * Real.sqrt (1 + δ₁) ≤ Real.sqrt 2 * Real.sqrt (1 + δ₂) := by gcongr
  have h1 : 0 ≤ Real.sqrt 2 * Real.sqrt (1 + δ₁) := by
    have : 0 ≤ 1 + δ₁ := by linarith
    positivity
  rw [caiZhangC3_def, caiZhangC3_def]
  exact div_le_div₀ (h1.trans hnum) hnum hD₂ hD₁₂

private lemma cz_param_identities :
    let q : ℝ := Real.sqrt 2 / 8
    let p : ℝ := (3 * Real.sqrt 2 - 4) / 8
    let a₁ : ℝ := Real.sqrt (p + 1)
    let a₂ : ℝ := Real.sqrt p
    let b : ℝ := Real.sqrt q
    0 < q ∧ 0 < p ∧ a₁ ^ 2 - a₂ ^ 2 = 1 ∧ a₁ ^ 2 + a₂ ^ 2 + 2 * b ^ 2 = Real.sqrt 2 ∧
      2 * (a₁ + a₂) * b = 1 := by
  extract_lets q p a₁ a₂ b
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hq : 0 < q := by positivity
  have hp : 0 < p := by
    have h4 : (4 : ℝ) < 3 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    dsimp only [p]; linarith
  have ha₁_sq : a₁ ^ 2 = p + 1 := Real.sq_sqrt (by linarith)
  have ha₂_sq : a₂ ^ 2 = p := Real.sq_sqrt hp.le
  have hb_sq : b ^ 2 = q := Real.sq_sqrt hq.le
  have hprod : a₁ * a₂ = Real.sqrt 2 / 8 := by
    have hmul : (a₁ * a₂) ^ 2 = (Real.sqrt 2 / 8) ^ 2 := by
      rw [mul_pow, ha₁_sq, ha₂_sq]; dsimp only [p]; ring_nf; rw [hsq2]; norm_num
    exact le_antisymm (le_of_sq_le_sq_nonneg (by positivity) hmul.le)
      (le_of_sq_le_sq_nonneg (by positivity) hmul.ge)
  have hcross : 2 * (a₁ + a₂) * b = 1 := by
    have hsq : (2 * (a₁ + a₂) * b) ^ 2 = 1 ^ 2 := by
      have h1 : (a₁ + a₂) ^ 2 = a₁ ^ 2 + a₂ ^ 2 + 2 * (a₁ * a₂) := by ring
      rw [mul_pow, mul_pow, h1, ha₁_sq, ha₂_sq, hb_sq, hprod]
      dsimp only [p, q]; ring_nf; rw [hsq2]; norm_num
    exact le_antisymm (le_of_sq_le_sq_nonneg zero_le_one hsq.le)
      (le_of_sq_le_sq_nonneg (by positivity) hsq.ge)
  refine ⟨hq, hp, by linarith, ?_, hcross⟩
  rw [ha₁_sq, ha₂_sq, hb_sq]; dsimp only [p, q]; ring

private lemma cz_convex_inner_identity {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x v h : n → ℂ) (hv : x + v = h)
    {k : ℕ} (lam : Fin k → ℝ) (y : Fin k → n → ℂ)
    (hlam_sum : ∑ i, lam i = 1) (hy_sum : v = ∑ i, (lam i : ℂ) • y i) :
    let p : ℝ := (3 * Real.sqrt 2 - 4) / 8
    let a₁ : ℝ := Real.sqrt (p + 1)
    let a₂ : ℝ := Real.sqrt p
    let b : ℝ := Real.sqrt (Real.sqrt 2 / 8)
    ∑ i : Fin k, lam i *
        (‖WithLp.toLp 2 (A.mulVec ((a₁ : ℂ) • x + (b : ℂ) • y i))‖ ^ 2 -
          ‖WithLp.toLp 2 (A.mulVec ((a₂ : ℂ) • x - (b : ℂ) • y i))‖ ^ 2) =
      RCLike.re ⟪WithLp.toLp 2 (A.mulVec x), WithLp.toLp 2 (A.mulVec h)⟫_ℂ := by
  extract_lets p a₁ a₂ b
  obtain ⟨_, _, hdiff, _, hcross⟩ := cz_param_identities
  let w₁ : EuclideanSpace ℂ m := WithLp.toLp 2 (A.mulVec x)
  let wy : Fin k → EuclideanSpace ℂ m := fun i ↦ WithLp.toLp 2 (A.mulVec (y i))
  have hre_mul : ∀ (c : ℝ) (z : ℂ), RCLike.re ((c : ℂ) * z) = c * RCLike.re z := fun c z ↦ by
    change ((c : ℂ) * z).re = c * z.re; exact Complex.re_ofReal_mul c z
  have hterm : ∀ i : Fin k,
      ‖WithLp.toLp 2 (A.mulVec ((a₁ : ℂ) • x + (b : ℂ) • y i))‖ ^ 2 -
        ‖WithLp.toLp 2 (A.mulVec ((a₂ : ℂ) • x - (b : ℂ) • y i))‖ ^ 2 =
      ‖w₁‖ ^ 2 + RCLike.re ⟪w₁, wy i⟫_ℂ := fun i ↦ by
    have hw_add : WithLp.toLp 2 (A.mulVec ((a₁ : ℂ) • x + (b : ℂ) • y i)) =
        (a₁ : ℂ) • w₁ + (b : ℂ) • wy i := by ext r; simp [w₁, wy, mulVec_add, mulVec_smul]
    have hw_sub : WithLp.toLp 2 (A.mulVec ((a₂ : ℂ) • x - (b : ℂ) • y i)) =
        (a₂ : ℂ) • w₁ - (b : ℂ) • wy i := by ext r; simp [w₁, wy, mulVec_sub, mulVec_smul]
    rw [hw_add, hw_sub, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul,
      norm_smul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
      hre_mul, hre_mul, hre_mul, hre_mul]
    linear_combination ‖w₁‖ ^ 2 * hdiff + RCLike.re ⟪w₁, wy i⟫_ℂ * hcross
  have hw_v : WithLp.toLp 2 (A.mulVec v) = ∑ i : Fin k, (lam i : ℂ) • wy i := by
    have hsum : ∀ (s : Finset (Fin k)) (f : Fin k → EuclideanSpace ℂ m) (r : m),
        (∑ i ∈ s, f i).ofLp r = ∑ i ∈ s, (f i).ofLp r := by
      intro s f r; induction s using Finset.cons_induction <;> simp [*]
    rw [hy_sum, mulVec_sum]; ext r; simp [hsum, wy, mulVec_smul]
  have hsum_re : ∑ i : Fin k, lam i * RCLike.re ⟪w₁, wy i⟫_ℂ =
      RCLike.re ⟪w₁, WithLp.toLp 2 (A.mulVec v)⟫_ℂ := by
    rw [hw_v, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, hre_mul]
  have hwh : WithLp.toLp 2 (A.mulVec h) = w₁ + WithLp.toLp 2 (A.mulVec v) := by
    rw [← hv, mulVec_add]; rfl
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul, hsum_re]
  rw [hwh, inner_add_right, map_add, inner_self_eq_norm_sq (𝕜 := ℂ)]

private lemma cz_quad_bound {X B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (h : X ^ 2 ≤ B * X + C) :
    X ≤ B + Real.sqrt C := by
  have hsq : (X - B / 2) ^ 2 ≤ (B / 2 + Real.sqrt C) ^ 2 := by
    have hC_sq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
    nlinarith [mul_nonneg hB (Real.sqrt_nonneg C)]
  linarith [le_of_sq_le_sq_nonneg (by positivity) hsq]

private lemma cz_disjoint_support_norm_sq {n : Type*} [Fintype n] (x y : n → ℂ)
    (hdisj : ∀ j, x j = 0 ∨ y j = 0) (a b : ℝ) :
    ‖WithLp.toLp 2 ((a : ℂ) • x + (b : ℂ) • y)‖ ^ 2 =
      a ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 + b ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [norm_toLp_two_sq, norm_toLp_two_sq, norm_toLp_two_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hdisj j with hj | hj <;> simp [hj, Complex.norm_real, sq_abs, mul_pow]

private lemma cz_l2_combine {X E : ℝ} (hX : 0 ≤ X) (hE : 0 ≤ E) :
    X ^ 2 + (X + 2 * E) ^ 2 ≤ (Real.sqrt 2 * X + 2 * E) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hpos : 0 ≤ 4 * (Real.sqrt 2 - 1) * X * E := by
    have : 0 ≤ Real.sqrt 2 - 1 := sub_nonneg.mpr h1; positivity
  nlinarith [Real.sq_sqrt zero_le_two]

private lemma complex_cone_bound {n : Type*} [Fintype n] (T₀ : Finset n) {g gSharp : n → ℂ}
    (hl1 : ∑ j : n, ‖gSharp j‖ ≤ ∑ j : n, ‖g j‖) :
    complexVecL1NormCompl T₀ (gSharp - g) ≤
      complexVecL1NormOn T₀ (gSharp - g) + 2 * complexVecL1NormCompl T₀ g := by
  classical
  set h : n → ℂ := gSharp - g
  have h1 : complexVecL1NormOn T₀ g - complexVecL1NormOn T₀ h ≤ complexVecL1NormOn T₀ gSharp := by
    have hsub := complexVecL1NormOn_sub_le T₀ g (-h)
    have hadd : g - (-h) = gSharp := by simp [h]
    rw [complexVecL1NormOn_neg, hadd] at hsub; linarith
  have h2 : complexVecL1NormCompl T₀ h - complexVecL1NormCompl T₀ g ≤
      complexVecL1NormCompl T₀ gSharp := by
    rw [complexVecL1NormCompl_eq_complexVecL1NormOn_compl,
      complexVecL1NormCompl_eq_complexVecL1NormOn_compl,
      complexVecL1NormCompl_eq_complexVecL1NormOn_compl]
    have hsub := complexVecL1NormOn_sub_le T₀ᶜ h (-g)
    have hadd : h - (-g) = gSharp := by simp [h]
    rw [complexVecL1NormOn_neg, hadd] at hsub; exact hsub
  have hg := complexVecL1NormOn_add_complexVecL1NormCompl T₀ g
  have hgS := complexVecL1NormOn_add_complexVecL1NormCompl T₀ gSharp
  have hl1' : complexVecL1Norm gSharp ≤ complexVecL1Norm g := hl1
  linarith

private lemma cz_rip_term_lower {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {s : ℕ} {δ : ℝ} (hA : IsComplexRestrictedIsometry A (2 * s) δ)
    {T₀₁ : Finset n} {r : ℕ} (hcard : T₀₁.card + r ≤ 2 * s)
    {x y : n → ℂ} (hx_supp : complexSparseSupport x ⊆ T₀₁) (hy_sp : IsComplexSparseVec r y)
    (hdisj : ∀ j, x j = 0 ∨ y j = 0) {E : ℝ}
    (hy_le : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (‖WithLp.toLp 2 x‖ + 2 * E) ^ 2) :
    let q : ℝ := Real.sqrt 2 / 8
    let p : ℝ := (3 * Real.sqrt 2 - 4) / 8
    let a₁ : ℝ := Real.sqrt (p + 1)
    let a₂ : ℝ := Real.sqrt p
    let b : ℝ := Real.sqrt q
    (1 - Real.sqrt 2 * δ) * ‖WithLp.toLp 2 x‖ ^ 2 - 8 * q * δ * E * ‖WithLp.toLp 2 x‖ -
        8 * q * δ * E ^ 2 ≤
      ‖WithLp.toLp 2 (A.mulVec ((a₁ : ℂ) • x + (b : ℂ) • y))‖ ^ 2 -
        ‖WithLp.toLp 2 (A.mulVec ((a₂ : ℂ) • x - (b : ℂ) • y))‖ ^ 2 := by
  classical
  extract_lets q p a₁ a₂ b
  obtain ⟨hq, hp, _, hpow_eq, _⟩ := cz_param_identities
  have hsp : ∀ (c₁ c₂ : ℝ), IsComplexSparseVec (2 * s) ((c₁ : ℂ) • x + (c₂ : ℂ) • y) := by
    intro c₁ c₂
    refine isComplexSparseVec_of_support_subset (T := T₀₁ ∪ complexSparseSupport y)
      (complexSparseSupport_subset_iff.mpr fun j hj ↦ ?_)
      ((Finset.card_union_le _ _).trans (by
        have := hy_sp; rw [isComplexSparseVec_iff] at this; omega))
    have hx0 : x j = 0 := not_not.mp fun hne ↦ hj (Finset.mem_union_left _
      (hx_supp (mem_complexSparseSupport_iff.mpr hne)))
    have hy0 : y j = 0 := not_not.mp fun hne ↦ hj (Finset.mem_union_right _
      (mem_complexSparseSupport_iff.mpr hne))
    simp [hx0, hy0]
  have hrip1 := (hA.2 _ (hsp a₁ b)).1
  have hsp_sub : IsComplexSparseVec (2 * s) ((a₂ : ℂ) • x - (b : ℂ) • y) := by
    simpa [sub_eq_add_neg, neg_smul, Complex.ofReal_neg] using hsp a₂ (-b)
  have hrip2 := (hA.2 _ hsp_sub).2
  have hnorm1 := cz_disjoint_support_norm_sq x y hdisj a₁ b
  have hnorm2 : ‖WithLp.toLp 2 ((a₂ : ℂ) • x - (b : ℂ) • y)‖ ^ 2 =
      a₂ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 + b ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
    simpa [sub_eq_add_neg, norm_neg, neg_smul, ← smul_neg] using
      cz_disjoint_support_norm_sq x (-y)
        (fun j ↦ (hdisj j).imp_right fun hy0 ↦ by simp [hy0]) a₂ b
  have hp1_nn : 0 ≤ p + 1 := by dsimp only [p]; linarith [hp]
  have ha₁_sq : a₁ ^ 2 = p + 1 := Real.sq_sqrt hp1_nn
  have ha₂_sq : a₂ ^ 2 = p := Real.sq_sqrt hp.le
  have hb_sq : b ^ 2 = q := Real.sq_sqrt hq.le
  have h2dq : 0 ≤ 2 * δ * q := mul_nonneg (mul_nonneg zero_le_two hA.delta_nonneg) hq.le
  have hmul : 2 * δ * b ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 ≤
      2 * δ * b ^ 2 * (‖WithLp.toLp 2 x‖ + 2 * E) ^ 2 := by
    rw [hb_sq]; exact mul_le_mul_of_nonneg_left hy_le h2dq
  have hlin : (p + 1) + p + 2 * q = Real.sqrt 2 := by
    have := hpow_eq; rw [ha₁_sq, ha₂_sq, hb_sq] at this; exact this
  have hsub := sub_le_sub hrip1 hrip2
  rw [hnorm1, hnorm2] at hsub
  have hid : (1 - δ) * (a₁ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 + b ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2) -
      (1 + δ) * (a₂ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 + b ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2) =
      ((1 - δ) * a₁ ^ 2 - (1 + δ) * a₂ ^ 2) * ‖WithLp.toLp 2 x‖ ^ 2 -
        2 * δ * b ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by ring
  rw [hid] at hsub
  have hre : (1 - Real.sqrt 2 * δ) * ‖WithLp.toLp 2 x‖ ^ 2 - 8 * q * δ * E * ‖WithLp.toLp 2 x‖ -
      8 * q * δ * E ^ 2 =
      ((1 - δ) * a₁ ^ 2 - (1 + δ) * a₂ ^ 2) * ‖WithLp.toLp 2 x‖ ^ 2 -
        2 * δ * b ^ 2 * (‖WithLp.toLp 2 x‖ + 2 * E) ^ 2 := by
    rw [ha₁_sq, ha₂_sq, hb_sq]; linear_combination -δ * ‖WithLp.toLp 2 x‖ ^ 2 * hlin
  linarith

private lemma cz_alpha_partition {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ} (hs : 1 ≤ s)
    (T₀ : Finset n) (hT₀ : T₀.card ≤ s) {h : n → ℂ} {α : ℝ} (hα : 0 < α)
    (hcone : complexVecL1NormCompl T₀ h ≤ (s : ℝ) * α) :
    ∃ (T₀₁ T₂ : Finset n) (r : ℕ) (x v : n → ℂ),
      T₀ ⊆ T₀₁ ∧ r ≤ s ∧ T₀₁.card + r ≤ 2 * s ∧ T₂ = T₀₁ᶜ ∧
      x = complexVecRestrict T₀₁ h ∧ v = complexVecRestrict T₂ h ∧
      x + v = h ∧ (∀ j, ‖v j‖ ≤ α) ∧ ∑ j : n, ‖v j‖ ≤ (r : ℝ) * α := by
  let T₁ : Finset n := T₀ᶜ.filter fun j ↦ α < ‖h j‖
  have hdisj01 : Disjoint T₀ T₁ := Finset.disjoint_left.mpr fun j hj0 hj1 ↦
    (Finset.mem_compl.mp (Finset.mem_filter.mp hj1).1) hj0
  have hT₁_lt : T₁.card < s := by
    by_cases hne : T₁.Nonempty
    · have hlt : (T₁.card : ℝ) * α < (s : ℝ) * α := calc
        (T₁.card : ℝ) * α = ∑ _j ∈ T₁, α := by simp
        _ < ∑ j ∈ T₁, ‖h j‖ := Finset.sum_lt_sum_of_nonempty hne fun j hj ↦
            (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j ∈ T₀ᶜ, ‖h j‖ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
        _ = complexVecL1NormCompl T₀ h :=
            (complexVecL1NormCompl_eq_complexVecL1NormOn_compl T₀ h).symm
        _ ≤ (s : ℝ) * α := hcone
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt hα.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact hs
  let r : ℕ := s - T₁.card; let T₀₁ : Finset n := T₀ ∪ T₁; let T₂ : Finset n := T₀ᶜ \ T₁
  have hT₂ : T₂ = T₀₁ᶜ := by ext j; simp [T₂, T₀₁, Finset.mem_sdiff]
  have hcard : T₀₁.card + r ≤ 2 * s := by rw [Finset.card_union_of_disjoint hdisj01]; omega
  let x : n → ℂ := complexVecRestrict T₀₁ h; let v : n → ℂ := complexVecRestrict T₂ h
  refine ⟨T₀₁, T₂, r, x, v, Finset.subset_union_left, Nat.sub_le s T₁.card, hcard, hT₂,
    rfl, rfl, ?_, ?_, ?_⟩
  · ext j; dsimp only [x, v]
    rw [Pi.add_apply, complexVecRestrict_apply, complexVecRestrict_apply, hT₂]
    by_cases hj : j ∈ T₀₁ <;> simp [hj]
  · intro j; dsimp only [v]; rw [complexVecRestrict_apply]; by_cases hj : j ∈ T₂
    · simp only [hj, ↓reduceIte]; exact not_lt.mp fun hgt ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hgt⟩)
    · simp [hj, hα.le]
  · have hv_on : ∑ j : n, ‖v j‖ = ∑ j ∈ T₂, ‖h j‖ := by
      rw [← Finset.sum_subset (Finset.subset_univ T₂) fun j _ hj ↦ by
        dsimp only [v]; simp [complexVecRestrict_apply, hj]]
      exact Finset.sum_congr rfl fun j hj ↦ by dsimp only [v]; simp [complexVecRestrict_apply, hj]
    have hsplit : ∑ j ∈ T₁, ‖h j‖ + ∑ j ∈ T₂, ‖h j‖ = complexVecL1NormCompl T₀ h := by
      rw [complexVecL1NormCompl_eq_complexVecL1NormOn_compl, complexVecL1NormOn,
        ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
          (Finset.filter_subset _ _)]
    have hT₁_ge : (T₁.card : ℝ) * α ≤ ∑ j ∈ T₁, ‖h j‖ :=
      (by simp : (T₁.card : ℝ) * α = ∑ _j ∈ T₁, α).symm ▸
        Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2.le
    rw [hv_on, Nat.cast_sub hT₁_lt.le]; linarith

/-- **Cai–Zhang $\ell_2$ sparse recovery theorem** under $\delta_{2s} < 1 / \sqrt{2}$: if $A$
satisfies `Matrix.IsComplexRestrictedIsometry A (2 * s) δ` with $1 \le s$ and
$\delta < 1 / \sqrt{2}$, $\|g^\#\|_1 \le \|g\|_1$, and $\|A(g^\# - g)\|_2 \le \eta$, then
$$\|g^\# - g\|_2 \le C_2(\delta)\,\frac{\sigma_s(g)_1}{\sqrt{s}} + C_3(\delta)\,\eta.$$ -/
theorem IsComplexRestrictedIsometry.l2_sub_le_caiZhang {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {s : ℕ} {δ η : ℝ} {g gSharp : n → ℂ}
    (hA : IsComplexRestrictedIsometry A (2 * s) δ) (hs : 1 ≤ s) (hδ : δ < 1 / Real.sqrt 2)
    (hl1 : ∑ j : n, ‖gSharp j‖ ≤ ∑ j : n, ‖g j‖)
    (hres : ‖WithLp.toLp 2 (A.mulVec (gSharp - g))‖ ≤ η) :
    ‖WithLp.toLp 2 (gSharp - g)‖ ≤
      caiZhangC2 δ * (complexBestSparseError s g / Real.sqrt s) + caiZhangC3 δ * η := by
  classical
  have hδ0 : 0 ≤ δ := hA.delta_nonneg
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hres
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  set h : n → ℂ := gSharp - g
  set T₀ : Finset n := Classical.choose (exists_isTopMagnitudeSupport s (fun k ↦ ‖g k‖))
  have hT₀_card : T₀.card ≤ s := (isTopMagnitudeSupport_iff.mp (Classical.choose_spec
    (exists_isTopMagnitudeSupport s (fun k ↦ ‖g k‖)))).1.le.trans (min_le_left s _)
  set e₀ : ℝ := complexBestSparseError s g
  have he₀_nn : 0 ≤ e₀ := complexBestSparseError_nonneg s g
  have hcone : complexVecL1NormCompl T₀ h ≤ complexVecL1NormOn T₀ h + 2 * e₀ :=
    complex_cone_bound T₀ hl1
  set α : ℝ := (complexVecL1NormOn T₀ h + 2 * e₀) / s
  have hα_nn : 0 ≤ α := div_nonneg (add_nonneg (complexVecL1NormOn_nonneg _ _) (by positivity))
    hs_pos.le
  rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
  · have hnum0 : complexVecL1NormOn T₀ h + 2 * e₀ = 0 := by
      have := congrArg (· * (s : ℝ)) hα0.symm; simpa [α, hs_pos.ne'] using this
    have hT₀0 : complexVecL1NormOn T₀ h = 0 := by linarith [complexVecL1NormOn_nonneg T₀ h, he₀_nn]
    have hcompl0 : complexVecL1NormCompl T₀ h = 0 :=
      le_antisymm (by linarith) (complexVecL1NormCompl_nonneg T₀ h)
    have hh0 : h = 0 := complexVecL1Norm_eq_zero_iff.mp
      (by rw [← complexVecL1NormOn_add_complexVecL1NormCompl T₀ h, hT₀0, hcompl0, add_zero])
    rw [hh0, WithLp.toLp_zero, norm_zero]
    exact add_nonneg (mul_nonneg (caiZhangC2_pos hδ0 hδ).le (div_nonneg he₀_nn hsqrt_s.le))
      (mul_nonneg (caiZhangC3_pos hδ0 hδ).le hη0)
  · have hcone' : complexVecL1NormCompl T₀ h ≤ (s : ℝ) * α := by
      dsimp only [α]; field_simp [hs_pos.ne']; exact hcone
    obtain ⟨T₀₁, T₂, r, x, v, hT₀_sub, hr_le, hT₀₁_add_r, hT₂_compl, hx_def, hv_def, hxv,
      hv_bnd, hv_sum⟩ := cz_alpha_partition hs T₀ hT₀_card hα_pos hcone'
    obtain ⟨k, _, lam, y, hlam_nn, hlam_sum, hy_supp, hy_sp, _, hy_sq, hy_eq⟩ :=
      complex_polytope_decomposition hα_pos hv_bnd hv_sum
    have hdisj_xy : ∀ i j, x j = 0 ∨ y i j = 0 := fun i j ↦ by
      by_cases hj : j ∈ T₀₁
      · right; exact complexSparseSupport_subset_iff.mp
          ((hy_supp i).trans (hv_def ▸ complexVecRestrict_support T₂ h)) j
          (by rwa [hT₂_compl, Finset.mem_compl, not_not])
      · left; simp [hx_def, complexVecRestrict_apply, hj]
    set q : ℝ := Real.sqrt 2 / 8; set X : ℝ := ‖WithLp.toLp 2 x‖; set E : ℝ := e₀ / Real.sqrt s
    have hX_nn : 0 ≤ X := norm_nonneg _; have hE_nn : 0 ≤ E := div_nonneg he₀_nn hsqrt_s.le
    have hα_le : α ≤ (X + 2 * E) / Real.sqrt s := by
      have hx_on : complexVecL1NormOn T₀ x = complexVecL1NormOn T₀ h :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [hx_def, complexVecRestrict_apply, hT₀_sub hj]
      have hnorm_T₀ : complexVecL1NormOn T₀ h ≤ Real.sqrt s * X := calc
        complexVecL1NormOn T₀ h = complexVecL1NormOn T₀ x := hx_on.symm
        _ ≤ Real.sqrt T₀.card * X := complexVecL1NormOn_le_sqrt_card_mul_norm_toLp T₀ x
        _ ≤ Real.sqrt s * X :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hT₀_card)) hX_nn
      calc α = (complexVecL1NormOn T₀ h + 2 * e₀) / s := rfl
        _ ≤ (Real.sqrt s * X + 2 * e₀) / s := by gcongr
        _ = (X + 2 * E) / Real.sqrt s := by
            dsimp only [E]; field_simp [hs_pos.ne', hsqrt_s.ne']; rw [Real.sq_sqrt hs_pos.le]; ring
    have hsα_sq : (s : ℝ) * α ^ 2 ≤ (X + 2 * E) ^ 2 := by
      calc (s : ℝ) * α ^ 2 ≤ (s : ℝ) * ((X + 2 * E) / Real.sqrt s) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα_nn hα_le 2) hs_pos.le
        _ = (X + 2 * E) ^ 2 := by rw [div_pow, Real.sq_sqrt hs_pos.le]; field_simp [hs_pos.ne']
    have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (X + 2 * E) ^ 2 := by
      have h1 : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (s : ℝ) * α ^ 2 := by
        rw [norm_toLp_two_sq]
        calc ∑ j : n, ‖v j‖ ^ 2 ≤ ∑ j : n, α * ‖v j‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hv_bnd j) (norm_nonneg _)
          _ = α * ∑ j : n, ‖v j‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ α * ((r : ℝ) * α) := mul_le_mul_of_nonneg_left hv_sum hα_nn
          _ ≤ (s : ℝ) * α ^ 2 := by
              nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_le) (sq_nonneg α)]
      exact h1.trans hsα_sq
    have hy_sq_le : ∀ i, ‖WithLp.toLp 2 (y i)‖ ^ 2 ≤ (X + 2 * E) ^ 2 := fun i ↦
      (hy_sq i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_le) (sq_nonneg α)) |>.trans
        hsα_sq
    have hlhs_ge : (1 - Real.sqrt 2 * δ) * X ^ 2 - 8 * q * δ * E * X - 8 * q * δ * E ^ 2 ≤
        RCLike.re ⟪WithLp.toLp 2 (A.mulVec x), WithLp.toLp 2 (A.mulVec h)⟫_ℂ := by
      rw [← cz_convex_inner_identity A x v h hxv lam y hlam_sum hy_eq]
      calc (1 - Real.sqrt 2 * δ) * X ^ 2 - 8 * q * δ * E * X - 8 * q * δ * E ^ 2
        _ = ∑ i : Fin k, lam i *
              ((1 - Real.sqrt 2 * δ) * X ^ 2 - 8 * q * δ * E * X - 8 * q * δ * E ^ 2) := by
            rw [← Finset.sum_mul, hlam_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (cz_rip_term_lower hA hT₀₁_add_r (hx_def ▸ complexVecRestrict_support T₀₁ h) (hy_sp i)
              (hdisj_xy i) (hy_sq_le i)) (hlam_nn i)
    have hrhs_le : RCLike.re ⟪WithLp.toLp 2 (A.mulVec x), WithLp.toLp 2 (A.mulVec h)⟫_ℂ ≤
        Real.sqrt (1 + δ) * η * X := by
      have hx_sp : IsComplexSparseVec (2 * s) x :=
        isComplexSparseVec_of_support_subset (hx_def ▸ complexVecRestrict_support T₀₁ h) (by omega)
      have hAx : ‖WithLp.toLp 2 (A.mulVec x)‖ ≤ Real.sqrt (1 + δ) * X :=
        le_of_sq_le_sq_nonneg (by positivity)
          (by rw [mul_pow, Real.sq_sqrt (by linarith)]; exact (hA.2 x hx_sp).2)
      calc RCLike.re ⟪WithLp.toLp 2 (A.mulVec x), WithLp.toLp 2 (A.mulVec h)⟫_ℂ
        _ ≤ ‖WithLp.toLp 2 (A.mulVec x)‖ * ‖WithLp.toLp 2 (A.mulVec h)‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (Real.sqrt (1 + δ) * X) * η := mul_le_mul hAx hres (norm_nonneg _) (by positivity)
        _ = Real.sqrt (1 + δ) * η * X := by ring
    set D : ℝ := 1 - Real.sqrt 2 * δ; have hD_pos : 0 < D := one_sub_sqrt_two_mul_pos hδ
    set B : ℝ := (8 * q * δ * E + Real.sqrt (1 + δ) * η) / D
    set C : ℝ := 8 * q * δ * E ^ 2 / D
    have hX_quad : X ^ 2 ≤ B * X + C := by
      have hdiv := div_le_div_of_nonneg_right (by linarith :
        D * X ^ 2 ≤ (8 * q * δ * E + Real.sqrt (1 + δ) * η) * X + 8 * q * δ * E ^ 2) hD_pos.le
      rw [show D * X ^ 2 / D = X ^ 2 by field_simp [hD_pos.ne'], add_div] at hdiv
      simpa [B, C, mul_div_assoc, div_mul_eq_mul_div] using hdiv
    have hX_le : X ≤ (8 * q * δ / D + 2 * Real.sqrt (2 * q * δ / D)) * E +
        Real.sqrt (1 + δ) / D * η := by
      have hqb := cz_quad_bound (by positivity) (by positivity) hX_quad
      have hsqrtC : Real.sqrt C = 2 * Real.sqrt (2 * q * δ / D) * E := by
        have hC_eq : C = (2 ^ 2 * (2 * q * δ / D)) * E ^ 2 := by dsimp only [C]; ring
        rw [hC_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two, Real.sqrt_sq hE_nn]
      rw [hsqrtC] at hqb
      linarith [show B = 8 * q * δ / D * E + Real.sqrt (1 + δ) / D * η by dsimp only [B]; ring]
    have hh_sq : ‖WithLp.toLp 2 h‖ ^ 2 = X ^ 2 + ‖WithLp.toLp 2 v‖ ^ 2 := by
      have hdisj : ∀ j, x j = 0 ∨ v j = 0 := fun j ↦ by
        by_cases hj : j ∈ T₀₁
        · right; rw [hv_def, complexVecRestrict_apply, hT₂_compl]; simp [hj]
        · left; rw [hx_def, complexVecRestrict_apply]; simp [hj]
      simpa [hxv] using cz_disjoint_support_norm_sq x v hdisj 1 1
    have hh_le : ‖WithLp.toLp 2 h‖ ≤ Real.sqrt 2 * X + 2 * E :=
      le_of_sq_le_sq_nonneg (by positivity) (by linarith [hh_sq, hv_sq, cz_l2_combine hX_nn hE_nn])
    calc ‖WithLp.toLp 2 h‖
      _ ≤ Real.sqrt 2 * X + 2 * E := hh_le
      _ ≤ Real.sqrt 2 * ((8 * q * δ / D + 2 * Real.sqrt (2 * q * δ / D)) * E +
            Real.sqrt (1 + δ) / D * η) + 2 * E := by gcongr
      _ = caiZhangC2 δ * E + caiZhangC3 δ * η := by
          rw [caiZhangC2_def, caiZhangC3_def]; dsimp only [q, D]; ring

/-- Constrained $\ell_1$-minimization form of the **Cai–Zhang $\ell_2$ recovery theorem**:
if $g^\#$ minimizes $\|g'\|_1$ subject to $\|A g' - b\|_2 \le \eta$ and $\|A g - b\|_2 \le \eta$,
then under `IsComplexRestrictedIsometry A (2 * s) δ` with $1 \le s$ and $\delta < 1 / \sqrt{2}$,
$$\|g^\# - g\|_2 \le C_2(\delta)\,\frac{\sigma_s(g)_1}{\sqrt{s}} + 2 C_3(\delta)\,\eta.$$ -/
theorem IsComplexRestrictedIsometry.l2_sub_le_caiZhang_of_argmin {m n : Type*} [Fintype m]
    [Fintype n] {A : Matrix m n ℂ} {s : ℕ} {δ η : ℝ} {b : m → ℂ} {g gSharp : n → ℂ}
    (hA : IsComplexRestrictedIsometry A (2 * s) δ) (hs : 1 ≤ s) (hδ : δ < 1 / Real.sqrt 2)
    (hg : ‖WithLp.toLp 2 (A.mulVec g - b)‖ ≤ η)
    (hgSharp_feas : ‖WithLp.toLp 2 (A.mulVec gSharp - b)‖ ≤ η)
    (hgSharp_min : ∀ g' : n → ℂ, ‖WithLp.toLp 2 (A.mulVec g' - b)‖ ≤ η →
      complexVecL1Norm gSharp ≤ complexVecL1Norm g') :
    ‖WithLp.toLp 2 (gSharp - g)‖ ≤
      caiZhangC2 δ * (complexBestSparseError s g / Real.sqrt s) + 2 * caiZhangC3 δ * η := by
  have hl1 : ∑ j : n, ‖gSharp j‖ ≤ ∑ j : n, ‖g j‖ := hgSharp_min g hg
  have hres : ‖WithLp.toLp 2 (A.mulVec (gSharp - g))‖ ≤ 2 * η := by
    have hdiff : WithLp.toLp 2 (A.mulVec (gSharp - g)) =
        WithLp.toLp 2 (A.mulVec gSharp - b) - WithLp.toLp 2 (A.mulVec g - b) := by
      ext r; simp [mulVec_sub]
    rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
  exact (hA.l2_sub_le_caiZhang hs hδ hl1 hres).trans_eq (by ring)

end CaiZhangRecovery

/-! ### 4. Concrete Witnesses (under standard Lean axioms) -/

section Witnesses

/-- Positive witness (under standard Lean axioms) on `Fin 2`: the $2 \times 2$ complex identity
matrix satisfies `IsComplexRestrictedIsometry 1 2 0` with $0 < 1 / \sqrt{2}$ and witnesses the
Cai–Zhang bound on $g = (2, i)$ and $g^\# = (2, 0)$ with $\eta = 1$. -/
theorem caiZhang_recovery_witness_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let g : Fin 2 → ℂ := ![2, Complex.I]
    let gSharp : Fin 2 → ℂ := ![2, 0]
    IsComplexRestrictedIsometry A (2 * 1) 0 ∧ (0 : ℝ) < 1 / Real.sqrt 2 ∧
      ∑ j : Fin 2, ‖gSharp j‖ ≤ ∑ j : Fin 2, ‖g j‖ ∧
      ‖WithLp.toLp 2 (A.mulVec (gSharp - g))‖ ≤ 1 ∧
      ‖WithLp.toLp 2 (gSharp - g)‖ ≤
        caiZhangC2 0 * (complexBestSparseError 1 g / Real.sqrt 1) + caiZhangC3 0 * 1 := by
  extract_lets A g gSharp
  have hA : IsComplexRestrictedIsometry A (2 * 1) 0 := isComplexRestrictedIsometry_one 2
  have hδ : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hl1 : ∑ j : Fin 2, ‖gSharp j‖ ≤ ∑ j : Fin 2, ‖g j‖ := by
    simp [g, gSharp, Fin.sum_univ_two]
  have hres : ‖WithLp.toLp 2 (A.mulVec (gSharp - g))‖ ≤ 1 := by
    refine le_of_sq_le_sq_nonneg zero_le_one ?_
    rw [norm_toLp_two_sq, Fin.sum_univ_two]; simp [A, g, gSharp, one_mulVec]
  exact ⟨hA, hδ, hl1, hres, by simpa using hA.l2_sub_le_caiZhang le_rfl hδ hl1 hres⟩

/-- Negative witness (under standard Lean axioms) on `Fin 2`: the $2 \times 2$ zero matrix fails
`IsComplexRestrictedIsometry 0 1 (1 / 2)` and fails recovery for $g = (1, 0)$, $g^\# = (0, 1)$,
where $\|g^\#\|_1 \le \|g\|_1$, $\|A(g^\# - g)\|_2 = 0$, and $\sigma_1(g)_1 = 0$, yet
$\|g^\# - g\|_2 = \sqrt{2} > 0$. -/
theorem caiZhang_recovery_zero_failure_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 0
    let g : Fin 2 → ℂ := ![1, 0]
    let gSharp : Fin 2 → ℂ := ![0, 1]
    ¬ IsComplexRestrictedIsometry A 1 (1 / 2) ∧
      ∑ j : Fin 2, ‖gSharp j‖ ≤ ∑ j : Fin 2, ‖g j‖ ∧
      ‖WithLp.toLp 2 (A.mulVec (gSharp - g))‖ = 0 ∧
      complexBestSparseError 1 g = 0 ∧
      0 < ‖WithLp.toLp 2 (gSharp - g)‖ := by
  extract_lets A g gSharp
  refine ⟨not_isComplexRestrictedIsometry_zero, by simp [g, gSharp, Fin.sum_univ_two],
    by simp [A], ?_, ?_⟩
  · refine le_antisymm ?_ (complexBestSparseError_nonneg 1 g)
    have hg_sp : IsComplexSparseVec 1 g := isComplexSparseVec_of_support_subset (T := {0})
      (complexSparseSupport_subset_iff.mpr fun j hj ↦ by fin_cases j <;> simp_all [g]) (by simp)
    simpa using complexBestSparseError_le_l1_sub_of_isComplexSparseVec 1 g hg_sp
  · rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_two_sq, Fin.sum_univ_two]; simp [g, gSharp]

private lemma etf_pair_bounds (u v : ℂ) :
    (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 - (u * star v).re ∧
      ‖u‖ ^ 2 + ‖v‖ ^ 2 - (u * star v).re ≤ (3 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ∧
      ‖-(1 / 2 : ℂ) * (u + v)‖ ^ 2 + (3 / 4 : ℝ) * ‖u - v‖ ^ 2 =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 - (u * star v).re ∧
      ‖u - (1 / 2 : ℂ) * v‖ ^ 2 + (3 / 4 : ℝ) * ‖v‖ ^ 2 =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 - (u * star v).re := by
  have hre : |(u * star v).re| ≤ ‖u‖ * ‖v‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hab : |(u * star v).re| ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  obtain ⟨h1, h2⟩ := abs_le.mp hab
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;>
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.neg_re, Complex.neg_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_re,
      Complex.div_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- Sharpness witness (under standard Lean axioms): the $\ell_1$-cone hypothesis
$\|g^\#\|_1 \le \|g\|_1$ cannot be omitted from `l2_sub_le_caiZhang`, as witnessed on
`Fin 2 × Fin 3` by the equiangular tight frame satisfying
`IsComplexRestrictedIsometry A (2 * 1) (1 / 2)` ($1 / 2 < 1 / \sqrt{2}$) with nullspace vector
$(1, 1, 1)$. -/
theorem exists_isComplexRestrictedIsometry_and_not_l2_sub_le_caiZhang_without_l1 :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℂ) (g gSharp : Fin 3 → ℂ),
      IsComplexRestrictedIsometry A (2 * 1) (1 / 2) ∧ (1 / 2 : ℝ) < 1 / Real.sqrt 2 ∧
      ‖WithLp.toLp 2 (A.mulVec (gSharp - g))‖ ≤ 0 ∧
      ¬ ‖WithLp.toLp 2 (gSharp - g)‖ ≤
        caiZhangC2 (1 / 2) * (complexBestSparseError 1 g / Real.sqrt 1) +
          caiZhangC3 (1 / 2) * 0 := by
  let s3 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let A : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else (-1 / 2 : ℂ))
    else (if j = 0 then 0 else if j = 1 then s3 else -s3)
  let g : Fin 3 → ℂ := 0; let gSharp : Fin 3 → ℂ := ![1, 1, 1]
  have hs3_norm : ‖s3‖ ^ 2 = 3 / 4 := by
    simp only [s3, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrip : IsComplexRestrictedIsometry A (2 * 1) (1 / 2) := by
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    have hex0 : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 := by
      by_contra hne; push Not at hne
      have huniv : complexSparseSupport x = Finset.univ := by ext j; fin_cases j <;> simp [hne]
      have hcard : (complexSparseSupport x).card ≤ 2 := hx
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
    have hc0 : (A.mulVec x) 0 = x 0 - (1 / 2 : ℂ) * (x 1 + x 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A]; ring
    have hc1 : (A.mulVec x) 1 = s3 * (x 1 - x 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A]; ring
    rw [norm_toLp_two_sq, norm_toLp_two_sq, Fin.sum_univ_two, Fin.sum_univ_three,
      hc0, hc1, norm_mul, mul_pow, hs3_norm]
    rcases hex0 with h0 | h0 | h0
    · obtain ⟨hL, hU, hid, _⟩ := etf_pair_bounds (x 1) (x 2)
      simp only [h0, norm_zero, zero_pow two_ne_zero, zero_sub, zero_add, ← neg_mul] at hid ⊢
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hL, hU, _, hid⟩ := etf_pair_bounds (x 0) (x 2)
      simp only [h0, norm_zero, zero_pow two_ne_zero, zero_add, add_zero,
        zero_sub, norm_neg] at hid ⊢
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hL, hU, _, hid⟩ := etf_pair_bounds (x 0) (x 1)
      simp only [h0, norm_zero, zero_pow two_ne_zero, add_zero, sub_zero] at hid ⊢
      exact ⟨by linarith, by linarith⟩
  have hlt_sqrt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have : Real.sqrt 2 < 2 :=
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq zero_le_two)
    linarith
  have hker : A.mulVec (gSharp - g) = 0 := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, g, gSharp]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, g, gSharp]
  have he0 : complexBestSparseError 1 g = 0 := le_antisymm (by
    simpa [g] using complexBestSparseError_le_l1_sub_of_isComplexSparseVec 1 0
      (isComplexSparseVec_zero 1)) (complexBestSparseError_nonneg 1 g)
  have hpos_norm : 0 < ‖WithLp.toLp 2 (gSharp - g)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_two_sq, Fin.sum_univ_three]
    simp [g, gSharp]; norm_num
  refine ⟨A, g, gSharp, hrip, hlt_sqrt, by simp [hker], ?_⟩
  rw [he0, zero_div, mul_zero, mul_zero, add_zero]; linarith

end Witnesses

end Matrix
