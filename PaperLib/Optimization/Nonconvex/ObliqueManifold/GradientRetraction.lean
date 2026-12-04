module

public import PaperLib.Optimization.FirstOrder.SubspaceProximal
public import PaperLib.Optimization.Nonconvex.ObliqueManifold.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Metric-Retraction Calculus, Simplex Corner Bounds, and Quartic Hadamard Gradients

First-order directional calculus for `PaperLib.Matrix.obliqueMetricRetraction`, simplex nonvanishing
and sharp $\ell_{1/2}^{1/2}$ corner optimality on `PaperLib.Matrix.unitSimplexColSet`, Frobenius
Fréchet gradients and Clarke subdifferentials for $\ell_1$-regularized quartic Hadamard least
squares, multiplicative-splitting feasibility, and a Hadamard-scaling non-tangency witness, inside
`namespace PaperLib.Matrix`.

## Main declarations

* First-order derivative of `PaperLib.Matrix.obliqueMetricRetraction`:
  `PaperLib.Matrix.hasDerivAt_obliqueMetricRetraction_smul_zero`,
  `PaperLib.Matrix.hasDerivAt_obliqueMetricRetraction_tangent_zero`,
  `PaperLib.Matrix.deriv_obliqueMetricRetraction_smul_zero`.
* Simplex convexity, nonvanishing columns, and $\ell_{1/2}^{1/2}$ corner optimality:
  `PaperLib.Matrix.convex_stdSimplex_range`, `PaperLib.Matrix.zero_notMem_stdSimplex_range`,
  `PaperLib.Matrix.zero_notMem_unitSimplexColSet`,
  `PaperLib.Matrix.col_ne_zero_of_mem_unitSimplexColSet`,
  `PaperLib.Matrix.lHalfQuasiNorm_pos_of_mem_unitSimplexColSet`,
  `PaperLib.Matrix.card_le_lHalfQuasiNorm_of_mem_unitSimplexColSet`,
  `PaperLib.Matrix.single_col_mem_unitSimplexColSet`,
  `PaperLib.Matrix.lHalfQuasiNorm_eq_card_iff_of_mem_unitSimplexColSet`.
* Frobenius Fréchet gradient and Clarke subdifferential of quartic Hadamard least squares:
  `PaperLib.Matrix.hasStrictFDerivAt_quartic_hadamard_ls`,
  `PaperLib.Matrix.hasGradientAt_quartic_hadamard_ls`,
  `PaperLib.Matrix.gradient_quartic_hadamard_ls`,
  `PaperLib.Matrix.mem_clarkeGradSubdiff_quartic_hadamard_ls_add_entryL1Norm_iff`.
* Multiplicative-splitting retraction feasibility and Hadamard-scaling witness:
  `PaperLib.Matrix.hadamard_sub_add_div_eq`,
  `PaperLib.Matrix.obliqueMetricRetraction_splitting_nonneg`,
  `PaperLib.Matrix.obliqueMetricRetraction_splitting_mem_unitColNormSet`,
  `PaperLib.Matrix.exists_hadamard_smul_notMem_obliqueTangentSubspace`.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. First-order derivative of `PaperLib.Matrix.obliqueMetricRetraction` -/

section RetractionDeriv

open scoped Matrix.Norms.Frobenius

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]

private lemma hasDerivAt_obliqueMetricRetraction_entry {A Z : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (i : r) (j : n) :
    HasDerivAt (fun t : ℝ ↦ obliqueMetricRetraction A (t • Z) i j)
      (obliqueTangentProj A Z i j) 0 := by
  have hcol_sq : ∑ i' : r, A i' j ^ 2 = 1 := mem_unitColNormSet_iff.mp hA j
  let s₁ : ℝ := ∑ i' : r, A i' j * Z i' j
  let s₂ : ℝ := ∑ i' : r, Z i' j ^ 2
  have hg_eq : (fun t : ℝ ↦ ((A + t • Z)ᵀ * (A + t • Z)) j j) =
      fun t : ℝ ↦ 1 + (2 * s₁) * t + s₂ * t ^ 2 := by
    ext t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    calc ∑ i' : r, (A i' j + t * Z i' j) * (A i' j + t * Z i' j)
        = ∑ i' : r, (A i' j ^ 2 + 2 * (A i' j * Z i' j) * t + Z i' j ^ 2 * t ^ 2) :=
          Finset.sum_congr rfl fun i' _ ↦ by ring
      _ = (∑ i' : r, A i' j ^ 2) + 2 * (∑ i' : r, A i' j * Z i' j) * t +
          (∑ i' : r, Z i' j ^ 2) * t ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 + (2 * s₁) * t + s₂ * t ^ 2 := by rw [hcol_sq]
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ ((A + t • Z)ᵀ * (A + t • Z)) j j) (2 * s₁) 0 := by
    rw [hg_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (2 * s₁) * t) (2 * s₁) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s₁))
    have hquad : HasDerivAt (fun t : ℝ ↦ s₂ * t ^ 2) (0 : ℝ) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul s₂)
    simpa using hlin.fun_add hquad
  have h0_val : ((A + (0 : ℝ) • Z)ᵀ * (A + (0 : ℝ) • Z)) j j = 1 := by
    simpa using (congrFun hg_eq 0).trans (by ring)
  have hsqrt_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (((A + t • Z)ᵀ * (A + t • Z)) j j)) s₁ 0 := by
    have hs := hg_deriv.sqrt (by rw [h0_val]; norm_num)
    rwa [h0_val, Real.sqrt_one, mul_one, mul_div_cancel_left₀ _ two_ne_zero] at hs
  have hinv_deriv : HasDerivAt
      (fun t : ℝ ↦ (Real.sqrt (((A + t • Z)ᵀ * (A + t • Z)) j j))⁻¹) (-s₁) 0 := by
    have hi := hsqrt_deriv.inv (by rw [h0_val, Real.sqrt_one]; norm_num)
    rwa [h0_val, Real.sqrt_one, one_pow, div_one] at hi
  have hnum_deriv : HasDerivAt (fun t : ℝ ↦ A i j + t * Z i j) (Z i j) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (A i j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (Z i j))
  have hprod := hnum_deriv.fun_mul hinv_deriv
  have hfun_eq : (fun t : ℝ ↦ obliqueMetricRetraction A (t • Z) i j) =
      fun t : ℝ ↦ (A i j + t * Z i j) *
        (Real.sqrt (((A + t • Z)ᵀ * (A + t • Z)) j j))⁻¹ := by
    ext t; rw [obliqueMetricRetraction_apply, Matrix.smul_apply, smul_eq_mul]
  have hval_eq : Z i j * (Real.sqrt (((A + (0 : ℝ) • Z)ᵀ * (A + (0 : ℝ) • Z)) j j))⁻¹ +
      (A i j + 0 * Z i j) * (-s₁) = obliqueTangentProj A Z i j := by
    rw [h0_val, Real.sqrt_one, inv_one, mul_one, zero_mul, add_zero, obliqueTangentProj_def,
      Matrix.sub_apply, mul_diagProj, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, s₁]
    ring
  rw [hfun_eq, ← hval_eq]
  exact hprod

/-- **First-order directional derivative of `Matrix.obliqueMetricRetraction` at zero**:
for any `A ∈ unitColNormSet r n` and ambient direction `Z : Matrix r n ℝ`,
`t ↦ obliqueMetricRetraction A (t • Z)` has derivative `obliqueTangentProj A Z` at `t = 0`. -/
theorem hasDerivAt_obliqueMetricRetraction_smul_zero {A : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (Z : Matrix r n ℝ) :
    HasDerivAt (fun t : ℝ ↦ obliqueMetricRetraction A (t • Z)) (obliqueTangentProj A Z) 0 := by
  classical
  let E : r → n → Matrix r n ℝ := fun i j ↦
    Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then (1 : ℝ) else 0
  have hdecomp : ∀ M : Matrix r n ℝ, M = ∑ i : r, ∑ j : n, M i j • E i j := fun M ↦ by
    ext i' j'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single j']
      · simp
      · intro j _ hj; simp [hj.symm]
      · exact fun h ↦ (h (Finset.mem_univ j')).elim
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
    · exact fun h ↦ (h (Finset.mem_univ i')).elim
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : r, ∑ j : n, obliqueMetricRetraction A (t • Z) i j • E i j)
      (∑ i : r, ∑ j : n, obliqueTangentProj A Z i j • E i j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_obliqueMetricRetraction_entry hA i j).smul_const (E i j)
  have hfun_eq : (fun t : ℝ ↦ ∑ i : r, ∑ j : n, obliqueMetricRetraction A (t • Z) i j • E i j) =
      fun t : ℝ ↦ obliqueMetricRetraction A (t • Z) := funext fun t ↦ (hdecomp _).symm
  rwa [hfun_eq, ← hdecomp (obliqueTangentProj A Z)] at hsum

/-- **Tangent-direction derivative of `Matrix.obliqueMetricRetraction` at zero**:
for `A ∈ unitColNormSet r n` and `Z ∈ obliqueTangentSubspace A`,
`t ↦ obliqueMetricRetraction A (t • Z)` has derivative `Z` at `t = 0`. -/
theorem hasDerivAt_obliqueMetricRetraction_tangent_zero {A Z : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (hZ : Z ∈ obliqueTangentSubspace A) :
    HasDerivAt (fun t : ℝ ↦ obliqueMetricRetraction A (t • Z)) Z 0 := by
  simpa only [obliqueTangentProj_eq_self_of_mem hZ] using
    hasDerivAt_obliqueMetricRetraction_smul_zero hA Z

/-- **Explicit `deriv` identity for `Matrix.obliqueMetricRetraction` along tangent directions**:
for `A ∈ unitColNormSet r n` and `Z ∈ obliqueTangentSubspace A`,
`deriv (fun t : ℝ ↦ obliqueMetricRetraction A (t • Z)) 0 = Z`. -/
theorem deriv_obliqueMetricRetraction_smul_zero {A Z : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (hZ : Z ∈ obliqueTangentSubspace A) :
    deriv (fun t : ℝ ↦ obliqueMetricRetraction A (t • Z)) 0 = Z :=
  (hasDerivAt_obliqueMetricRetraction_tangent_zero hA hZ).deriv

end RetractionDeriv

/-! ### 2. Simplex convexity, nonvanishing columns, and $\ell_{1/2}^{1/2}$ corner optimality -/

section SimplexCorner

/-- The set of real weight vectors of `Convexity.StdSimplex ℝ r` is convex. -/
theorem convex_stdSimplex_range (r : Type*) :
    Convex ℝ (Set.range (fun t : Convexity.StdSimplex ℝ r ↦ ⇑t.weights)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b ha hb hab
  refine ⟨⟨a • s.weights + b • t.weights, ?_, ?_⟩, rfl⟩
  · intro i
    simpa using add_nonneg (mul_nonneg ha (s.nonneg i)) (mul_nonneg hb (t.nonneg i))
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum, s.total, t.total,
      hab]

/-- The zero vector does not belong to the weight-vector range of `Convexity.StdSimplex ℝ r`. -/
theorem zero_notMem_stdSimplex_range (r : Type*) :
    (0 : r → ℝ) ∉ Set.range (fun t : Convexity.StdSimplex ℝ r ↦ ⇑t.weights) := by
  rintro ⟨t, ht⟩
  exact t.weights_ne_zero (DFunLike.coe_injective ht)

/-- On any nonempty column index type `n`, the zero matrix does not belong to
`Matrix.unitSimplexColSet r n`. -/
theorem zero_notMem_unitSimplexColSet (r n : Type*) [Fintype r] [Nonempty n] :
    (0 : Matrix r n ℝ) ∉ unitSimplexColSet r n := by
  intro h0
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hcol := (mem_unitSimplexColSet_iff.mp h0).2 j₀
  simp at hcol

/-- Every column of a matrix `H ∈ Matrix.unitSimplexColSet r n` is nonzero. -/
theorem col_ne_zero_of_mem_unitSimplexColSet {r n : Type*} [Fintype r] {H : Matrix r n ℝ}
    (hH : H ∈ unitSimplexColSet r n) (j : n) : H.col j ≠ 0 := by
  intro h0
  have hmem := mem_unitSimplexColSet_iff_col_mem_stdSimplex.mp hH j
  rw [h0] at hmem
  exact zero_notMem_stdSimplex_range r hmem

/-- **Global lower bound on `Matrix.lHalfQuasiNorm` over the columnwise simplex**:
every `H ∈ Matrix.unitSimplexColSet r n` satisfies `(Fintype.card n : ℝ) ≤ lHalfQuasiNorm H`. -/
theorem card_le_lHalfQuasiNorm_of_mem_unitSimplexColSet {r n : Type*} [Fintype r] [Fintype n]
    {H : Matrix r n ℝ} (hH : H ∈ unitSimplexColSet r n) :
    (Fintype.card n : ℝ) ≤ lHalfQuasiNorm H := by
  have hmem := mem_unitSimplexColSet_iff.mp hH
  rw [lHalfQuasiNorm_def, Finset.sum_comm]
  calc (Fintype.card n : ℝ)
      = ∑ _j : n, (1 : ℝ) := by simp
    _ = ∑ j : n, ∑ i : r, H i j := Finset.sum_congr rfl fun j _ ↦ (hmem.2 j).symm
    _ ≤ ∑ j : n, ∑ i : r, Real.sqrt (H i j) := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have h0 : 0 ≤ H i j := hmem.1 i j
      have h1 : H i j ≤ 1 := by
        rw [← hmem.2 j]
        exact Finset.single_le_sum (f := fun k : r ↦ H k j) (fun k _ ↦ hmem.1 k j)
          (Finset.mem_univ i)
      calc H i j = Real.sqrt (H i j) * Real.sqrt (H i j) := (Real.mul_self_sqrt h0).symm
        _ ≤ 1 * Real.sqrt (H i j) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg _)
        _ = Real.sqrt (H i j) := one_mul _

/-- For nonempty `n`, `Matrix.lHalfQuasiNorm H` is strictly positive on
`Matrix.unitSimplexColSet r n`. -/
theorem lHalfQuasiNorm_pos_of_mem_unitSimplexColSet {r n : Type*} [Fintype r] [Fintype n]
    [Nonempty n] {H : Matrix r n ℝ} (hH : H ∈ unitSimplexColSet r n) :
    0 < lHalfQuasiNorm H :=
  lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos)
    (card_le_lHalfQuasiNorm_of_mem_unitSimplexColSet hH)

/-- Any one-hot column selector `c : n → r` produces a matrix
`Matrix.of fun i j ↦ Pi.single (c j) (1 : ℝ) i` belonging to `Matrix.unitSimplexColSet r n` with
`lHalfQuasiNorm` attaining the minimum value `Fintype.card n`. -/
theorem single_col_mem_unitSimplexColSet {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r]
    (c : n → r) :
    (Matrix.of fun i j ↦ (Pi.single (c j) (1 : ℝ) : r → ℝ) i) ∈ unitSimplexColSet r n ∧
      lHalfQuasiNorm (Matrix.of fun i j ↦ (Pi.single (c j) (1 : ℝ) : r → ℝ) i) =
        Fintype.card n := by
  refine ⟨mem_unitSimplexColSet_iff.mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · rcases eq_or_ne i (c j) with rfl | hi
    · simp
    · simp [Pi.single_eq_of_ne hi]
  · simp
  · rw [lHalfQuasiNorm_def, Finset.sum_comm]
    calc ∑ j : n, ∑ i : r, Real.sqrt ((Pi.single (c j) (1 : ℝ) : r → ℝ) i)
        = ∑ _j : n, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_eq_single (c j)]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · exact fun h ↦ (h (Finset.mem_univ (c j))).elim
      _ = Fintype.card n := by simp

/-- **Simplex corner optimality characterization for `Matrix.lHalfQuasiNorm`**:
for `H ∈ Matrix.unitSimplexColSet r n`, `lHalfQuasiNorm H = Fintype.card n` if and only if every
column `H.col j` is a canonical standard-basis corner `Pi.single i₀ 1`. -/
theorem lHalfQuasiNorm_eq_card_iff_of_mem_unitSimplexColSet {r n : Type*} [Fintype r] [Fintype n]
    [DecidableEq r] {H : Matrix r n ℝ} (hH : H ∈ unitSimplexColSet r n) :
    lHalfQuasiNorm H = (Fintype.card n : ℝ) ↔ ∀ j : n, ∃ i₀ : r, H.col j = Pi.single i₀ 1 := by
  have hmem := mem_unitSimplexColSet_iff.mp hH
  constructor
  · intro heq j
    have hgap_nonneg : ∀ i' : r, ∀ j' : n, 0 ≤ Real.sqrt (H i' j') - H i' j' := fun i' j' ↦ by
      have h0 := hmem.1 i' j'
      have h1 : H i' j' ≤ 1 := by
        rw [← hmem.2 j']
        exact Finset.single_le_sum (f := fun k : r ↦ H k j') (fun k _ ↦ hmem.1 k j')
          (Finset.mem_univ i')
      have hsq : H i' j' ≤ Real.sqrt (H i' j') := by
        calc H i' j' = Real.sqrt (H i' j') * Real.sqrt (H i' j') := (Real.mul_self_sqrt h0).symm
          _ ≤ 1 * Real.sqrt (H i' j') :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg _)
          _ = Real.sqrt (H i' j') := one_mul _
      linarith
    have hsum_gap : ∑ j' : n, ∑ i' : r, (Real.sqrt (H i' j') - H i' j') = 0 := by
      simp_rw [Finset.sum_sub_distrib, hmem.2]
      rw [← Finset.sum_comm, ← lHalfQuasiNorm_def, heq]
      simp
    have hj_gap : ∑ i' : r, (Real.sqrt (H i' j) - H i' j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        Finset.sum_nonneg fun i' _ ↦ hgap_nonneg i' j').mp hsum_gap j (Finset.mem_univ j)
    have h01 : ∀ i : r, H i j = 0 ∨ H i j = 1 := fun i ↦ by
      have hi_gap : Real.sqrt (H i j) - H i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hgap_nonneg i' j).mp hj_gap i
          (Finset.mem_univ i)
      have hsqrt : Real.sqrt (H i j) = H i j := sub_eq_zero.mp hi_gap
      have hsq : H i j * H i j = H i j := by
        calc H i j * H i j = Real.sqrt (H i j) * Real.sqrt (H i j) := by rw [hsqrt]
          _ = H i j := Real.mul_self_sqrt (hmem.1 i j)
      have hfac : H i j * (H i j - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hz | ho
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp ho)
    have hex : ∃ i₀ : r, H i₀ j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := hmem.2 j
      simp [hall] at h1
    obtain ⟨i₀, hi₀_ne⟩ := hex
    have hi₀_one : H i₀ j = 1 := (h01 i₀).resolve_left hi₀_ne
    refine ⟨i₀, funext fun i ↦ ?_⟩
    rcases eq_or_ne i i₀ with rfl | hne
    · simp [Matrix.col_apply, hi₀_one]
    · simp only [Matrix.col_apply, Pi.single_eq_of_ne hne]
      by_contra hi_ne
      have hi_one : H i j = 1 := (h01 i).resolve_left hi_ne
      have hle : H i₀ j + H i j ≤ ∑ k : r, H k j := by
        rw [← Finset.add_sum_erase Finset.univ (fun k : r ↦ H k j) (Finset.mem_univ i₀)]
        exact add_le_add le_rfl
          (Finset.single_le_sum (f := fun k : r ↦ H k j) (fun k _ ↦ hmem.1 k j)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩))
      linarith [hmem.2 j]
  · intro h
    choose c hc using h
    have hmat : H = Matrix.of fun i j ↦ (Pi.single (c j) (1 : ℝ) : r → ℝ) i := by
      ext i j; exact congr_fun (hc j) i
    rw [hmat]
    exact (single_col_mem_unitSimplexColSet c).2

end SimplexCorner

/-! ### 3. Frobenius Fréchet gradient & Clarke subdifferential of quartic Hadamard least squares -/

section QuarticHadamardLS

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

private lemma frobenius_norm_hadamard_le (A B : Matrix r n ℝ) : ‖A ⊙ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, mul_pow,
    ← real_inner_self_eq_norm_sq A, frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq B, frobenius_real_inner_eq_sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hadamard_apply]
  have hB : B i j * B i j ≤ ∑ i' : r, ∑ j' : n, B i' j' * B i' j' :=
    (Finset.single_le_sum (f := fun j' : n ↦ B i j' * B i j')
      (fun j' _ ↦ mul_self_nonneg (B i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' : r ↦ ∑ j' : n, B i' j' * B i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
  calc (A i j * B i j) * (A i j * B i j)
      = (A i j * A i j) * (B i j * B i j) := by ring
    _ ≤ (A i j * A i j) * ∑ i' : r, ∑ j' : n, B i' j' * B i' j' :=
      mul_le_mul_of_nonneg_left hB (mul_self_nonneg _)

private lemma frobenius_inner_mul_left {p q s : Type*} [Fintype p] [Fintype q] [Fintype s]
    (U : Matrix p s ℝ) (W : Matrix p q ℝ) (V : Matrix q s ℝ) :
    ⟪U, W * V⟫_ℝ = ⟪Wᵀ * U, V⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ i : p, ∑ j : s, U i j * ∑ k : q, W i k * V k j
      = ∑ i : p, ∑ j : s, ∑ k : q, (W i k * U i j) * V k j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : q, ∑ j : s, (∑ i : p, W i k * U i j) * V k j := by
        rw [Finset.sum_comm]
        calc ∑ j : s, ∑ i : p, ∑ k : q, (W i k * U i j) * V k j
            = ∑ j : s, ∑ k : q, ∑ i : p, (W i k * U i j) * V k j :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          _ = ∑ k : q, ∑ j : s, ∑ i : p, (W i k * U i j) * V k j := Finset.sum_comm
          _ = ∑ k : q, ∑ j : s, (∑ i : p, W i k * U i j) * V k j :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
                (Finset.sum_mul _ _ _).symm

private lemma frobenius_inner_hadamard_left {p q : Type*} [Fintype p] [Fintype q]
    (U A V : Matrix p q ℝ) :
    ⟪U, A ⊙ V⟫_ℝ = ⟪U ⊙ A, V⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [hadamard_apply]; ring

/-- **Strict Fréchet derivative of the quartic Hadamard least-squares objective**:
`B ↦ (1 / 4) * ‖X - W * (B ⊙ B)‖ ^ 2` has strict Fréchet derivative
`innerSL ℝ (-((Wᵀ * (X - W * (A ⊙ A))) ⊙ A))` at `A`. -/
theorem hasStrictFDerivAt_quartic_hadamard_ls (X : Matrix m n ℝ) (W : Matrix m r ℝ)
    (A : Matrix r n ℝ) :
    @HasStrictFDerivAt ℝ _ (Matrix r n ℝ) _ frobeniusInnerProductSpace.toNormedSpace.toModule
      _ _ _ _ _
      (fun B : Matrix r n ℝ ↦ (1 / 4 : ℝ) * ‖X - W * (B ⊙ B)‖ ^ 2)
      (innerSL ℝ (-((Wᵀ * (X - W * (A ⊙ A))) ⊙ A))) A := by
  let g : Matrix r n ℝ := -((Wᵀ * (X - W * (A ⊙ A))) ⊙ A)
  let R : Matrix r n ℝ → Matrix m n ℝ := fun B ↦ X - W * (B ⊙ B)
  have hadamard_add : ∀ U V Z : Matrix r n ℝ, (U + V) ⊙ Z = U ⊙ Z + V ⊙ Z := fun U V Z ↦ by
    ext i j; simp [add_mul]
  have hadamard_sub_sq : ∀ B₁ B₂ : Matrix r n ℝ,
      B₁ ⊙ B₁ - B₂ ⊙ B₂ = (B₁ + B₂) ⊙ (B₁ - B₂) := fun B₁ B₂ ↦ by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, hadamard_apply]; ring
  have hrem_eq : ∀ B₁ B₂ : Matrix r n ℝ,
      ((1 / 4 : ℝ) * ‖R B₁‖ ^ 2 - (1 / 4 : ℝ) * ‖R B₂‖ ^ 2) - ⟪g, B₁ - B₂⟫_ℝ =
        -(1 / 4 : ℝ) *
          (2 * ⟪R A, W * ((B₁ - A + (B₂ - A)) ⊙ (B₁ - B₂))⟫_ℝ +
            ⟪(R B₁ - R A) + (R B₂ - R A), W * ((B₁ + B₂) ⊙ (B₁ - B₂))⟫_ℝ) := by
    intro B₁ B₂
    have hdiff_R : R B₁ - R B₂ = -(W * ((B₁ + B₂) ⊙ (B₁ - B₂))) := by
      simp only [R]
      rw [show (X - W * (B₁ ⊙ B₁)) - (X - W * (B₂ ⊙ B₂)) = -(W * (B₁ ⊙ B₁ - B₂ ⊙ B₂)) by
        rw [Matrix.mul_sub]; abel, hadamard_sub_sq]
    have hnorm_diff : ‖R B₁‖ ^ 2 - ‖R B₂‖ ^ 2 = ⟪R B₁ + R B₂, R B₁ - R B₂⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq (R B₁), ← real_inner_self_eq_norm_sq (R B₂),
        inner_add_left]
      have h1 : ⟪R B₁, R B₁ - R B₂⟫_ℝ = ⟪R B₁, R B₁⟫_ℝ - ⟪R B₁, R B₂⟫_ℝ :=
        inner_sub_right (R B₁) (R B₁) (R B₂)
      have h2 : ⟪R B₂, R B₁ - R B₂⟫_ℝ = ⟪R B₂, R B₁⟫_ℝ - ⟪R B₂, R B₂⟫_ℝ :=
        inner_sub_right (R B₂) (R B₁) (R B₂)
      rw [h1, h2, real_inner_comm (R B₂) (R B₁)]
      ring
    have hsplit : R B₁ + R B₂ = 2 • R A + ((R B₁ - R A) + (R B₂ - R A)) := by
      rw [two_smul]; abel
    have hB_split : B₁ + B₂ = 2 • A + (B₁ - A + (B₂ - A)) := by rw [two_smul]; abel
    have h2R : ⟪(2 : ℕ) • R A, W * ((B₁ - A + (B₂ - A)) ⊙ (B₁ - B₂))⟫_ℝ =
        2 * ⟪R A, W * ((B₁ - A + (B₂ - A)) ⊙ (B₁ - B₂))⟫_ℝ := by
      rw [two_smul, inner_add_left]; ring
    have hlin_g : ⟪g, B₁ - B₂⟫_ℝ = -(1 / 4 : ℝ) * ⟪2 • R A, W * ((2 • A) ⊙ (B₁ - B₂))⟫_ℝ := by
      have h2W : ⟪R A, W * ((2 • A) ⊙ (B₁ - B₂))⟫_ℝ =
          2 * ⟪R A, W * (A ⊙ (B₁ - B₂))⟫_ℝ := by
        rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mul_apply, hadamard_apply, two_smul, Matrix.add_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [two_smul ℕ (R A), inner_add_left, h2W, frobenius_inner_mul_left,
        frobenius_inner_hadamard_left]
      simp only [g, inner_neg_left]
      ring
    rw [← mul_sub, hnorm_diff, hdiff_R, inner_neg_right, hsplit, inner_add_left, hB_split,
      hadamard_add, Matrix.mul_add, inner_add_right, h2R, hlin_g]
    ring
  have hR_lip : ∀ B : Matrix r n ℝ,
      ‖R B - R A‖ ≤ ‖W‖ * (‖B - A‖ + 2 * ‖A‖) * ‖B - A‖ := fun B ↦ by
    have hsub : R B - R A = -(W * ((B + A) ⊙ (B - A))) := by
      simp only [R]
      rw [show (X - W * (B ⊙ B)) - (X - W * (A ⊙ A)) = -(W * (B ⊙ B - A ⊙ A)) by
        rw [Matrix.mul_sub]; abel, hadamard_sub_sq]
    have hBA : ‖B + A‖ ≤ ‖B - A‖ + 2 * ‖A‖ := by
      calc ‖B + A‖ = ‖(B - A) + (A + A)‖ := by congr 1; abel
        _ ≤ ‖B - A‖ + ‖A + A‖ := norm_add_le _ _
        _ ≤ ‖B - A‖ + (‖A‖ + ‖A‖) := add_le_add le_rfl (norm_add_le _ _)
        _ = ‖B - A‖ + 2 * ‖A‖ := by ring
    calc ‖R B - R A‖
        = ‖W * ((B + A) ⊙ (B - A))‖ := by rw [hsub, norm_neg]
      _ ≤ ‖W‖ * ‖(B + A) ⊙ (B - A)‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖W‖ * (‖B + A‖ * ‖B - A‖) :=
          mul_le_mul_of_nonneg_left (frobenius_norm_hadamard_le _ _) (norm_nonneg W)
      _ ≤ ‖W‖ * ((‖B - A‖ + 2 * ‖A‖) * ‖B - A‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA (norm_nonneg _)) (norm_nonneg W)
      _ = ‖W‖ * (‖B - A‖ + 2 * ‖A‖) * ‖B - A‖ := by ring
  refine @HasStrictFDerivAt.of_isLittleO ℝ _ (Matrix r n ℝ) _
    frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ (innerSL ℝ g) A ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let K₁ : ℝ := 2 * ‖R A‖ * ‖W‖ + 2 * ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖) + 1
  have hK₁ : 0 < K₁ := by positivity
  let δ : ℝ := min 1 (c / K₁)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc hK₁)
  refine Metric.nhds_basis_ball.eventually_iff.mpr ⟨δ, hδ, fun p hp ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  have hp1_le1 : ‖p.1 - A‖ ≤ 1 := (hp.1.trans_le (min_le_left _ _)).le
  have hp2_le1 : ‖p.2 - A‖ ≤ 1 := (hp.2.trans_le (min_le_left _ _)).le
  have hp_sum_le : ‖p.1 - A‖ + ‖p.2 - A‖ ≤ 2 * (c / K₁) := by
    have h1 : ‖p.1 - A‖ ≤ c / K₁ := (hp.1.trans_le (min_le_right _ _)).le
    have h2 : ‖p.2 - A‖ ≤ c / K₁ := (hp.2.trans_le (min_le_right _ _)).le
    linarith
  have hp12 : ‖p.1 + p.2‖ ≤ 2 + 2 * ‖A‖ := by
    calc ‖p.1 + p.2‖ = ‖(p.1 - A) + (p.2 - A) + 2 • A‖ := by
          rw [two_smul]; congr 1; abel
      _ ≤ ‖(p.1 - A) + (p.2 - A)‖ + ‖2 • A‖ := norm_add_le _ _
      _ ≤ (‖p.1 - A‖ + ‖p.2 - A‖) + (‖A‖ + ‖A‖) :=
          add_le_add (norm_add_le _ _) (by rw [two_smul]; exact norm_add_le _ _)
      _ ≤ 2 + 2 * ‖A‖ := by linarith
  have hR_sum : ‖(R p.1 - R A) + (R p.2 - R A)‖ ≤
      ‖W‖ * (1 + 2 * ‖A‖) * (‖p.1 - A‖ + ‖p.2 - A‖) := by
    have h1 : ‖R p.1 - R A‖ ≤ ‖W‖ * (1 + 2 * ‖A‖) * ‖p.1 - A‖ :=
      (hR_lip p.1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg W)) (norm_nonneg _))
    have h2 : ‖R p.2 - R A‖ ≤ ‖W‖ * (1 + 2 * ‖A‖) * ‖p.2 - A‖ :=
      (hR_lip p.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg W)) (norm_nonneg _))
    calc ‖(R p.1 - R A) + (R p.2 - R A)‖
        ≤ ‖R p.1 - R A‖ + ‖R p.2 - R A‖ := norm_add_le _ _
      _ ≤ ‖W‖ * (1 + 2 * ‖A‖) * ‖p.1 - A‖ + ‖W‖ * (1 + 2 * ‖A‖) * ‖p.2 - A‖ :=
          add_le_add h1 h2
      _ = ‖W‖ * (1 + 2 * ‖A‖) * (‖p.1 - A‖ + ‖p.2 - A‖) := by ring
  have ht1 : ‖⟪R A, W * ((p.1 - A + (p.2 - A)) ⊙ (p.1 - p.2))⟫_ℝ‖ ≤
      ‖R A‖ * ‖W‖ * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖ := by
    calc ‖⟪R A, W * ((p.1 - A + (p.2 - A)) ⊙ (p.1 - p.2))⟫_ℝ‖
        ≤ ‖R A‖ * ‖W * ((p.1 - A + (p.2 - A)) ⊙ (p.1 - p.2))‖ := norm_inner_le_norm _ _
      _ ≤ ‖R A‖ * (‖W‖ * ‖(p.1 - A + (p.2 - A)) ⊙ (p.1 - p.2)‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ‖R A‖ * (‖W‖ * (‖p.1 - A + (p.2 - A)‖ * ‖p.1 - p.2‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (frobenius_norm_hadamard_le _ _)
            (norm_nonneg W)) (norm_nonneg _)
      _ ≤ ‖R A‖ * (‖W‖ * ((‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)) (norm_nonneg W))
            (norm_nonneg _)
      _ = ‖R A‖ * ‖W‖ * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖ := by ring
  have ht2 : ‖⟪(R p.1 - R A) + (R p.2 - R A), W * ((p.1 + p.2) ⊙ (p.1 - p.2))⟫_ℝ‖ ≤
      ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖) * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖ := by
    calc ‖⟪(R p.1 - R A) + (R p.2 - R A), W * ((p.1 + p.2) ⊙ (p.1 - p.2))⟫_ℝ‖
        ≤ ‖(R p.1 - R A) + (R p.2 - R A)‖ * ‖W * ((p.1 + p.2) ⊙ (p.1 - p.2))‖ :=
          norm_inner_le_norm _ _
      _ ≤ (‖W‖ * (1 + 2 * ‖A‖) * (‖p.1 - A‖ + ‖p.2 - A‖)) *
            (‖W‖ * ((2 + 2 * ‖A‖) * ‖p.1 - p.2‖)) :=
          mul_le_mul hR_sum ((Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_left ((frobenius_norm_hadamard_le _ _).trans
              (mul_le_mul_of_nonneg_right hp12 (norm_nonneg _))) (norm_nonneg W)))
            (norm_nonneg _) (by positivity)
      _ = ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖) * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖ := by
          ring
  simp only [innerSL_apply_apply, Real.norm_eq_abs] at ht1 ht2 ⊢
  rw [hrem_eq p.1 p.2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc (1 / 4 : ℝ) * |2 * ⟪R A, W * ((p.1 - A + (p.2 - A)) ⊙ (p.1 - p.2))⟫_ℝ +
        ⟪(R p.1 - R A) + (R p.2 - R A), W * ((p.1 + p.2) ⊙ (p.1 - p.2))⟫_ℝ|
      ≤ (1 / 4 : ℝ) * (2 * |⟪R A, W * ((p.1 - A + (p.2 - A)) ⊙ (p.1 - p.2))⟫_ℝ| +
          |⟪(R p.1 - R A) + (R p.2 - R A), W * ((p.1 + p.2) ⊙ (p.1 - p.2))⟫_ℝ|) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (1 / 4 : ℝ) * (2 * (‖R A‖ * ‖W‖ * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖) +
          ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖) * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left ht1 (by positivity)) ht2) (by positivity)
    _ ≤ (1 / 4 : ℝ) * (K₁ * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_le : 2 * ‖R A‖ * ‖W‖ + ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖) ≤ K₁ := by
          have hnn_term : 0 ≤ ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖) := by positivity
          dsimp [K₁]; linarith
        have hfac : 2 * (‖R A‖ * ‖W‖ * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖) +
            ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖) * (‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖ =
            (2 * ‖R A‖ * ‖W‖ + ‖W‖ ^ 2 * (1 + 2 * ‖A‖) * (2 + 2 * ‖A‖)) *
              ((‖p.1 - A‖ + ‖p.2 - A‖) * ‖p.1 - p.2‖) := by ring
        rw [hfac, mul_assoc K₁]
        exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ ≤ (1 / 4 : ℝ) * (K₁ * (2 * (c / K₁)) * ‖p.1 - p.2‖) := by
        gcongr
    _ = (1 / 2 : ℝ) * c * ‖p.1 - p.2‖ := by
        have hKne : K₁ ≠ 0 := hK₁.ne'
        field_simp [hKne]; ring
    _ ≤ c * ‖p.1 - p.2‖ := by
        nlinarith [norm_nonneg (p.1 - p.2), hc]

private lemma hasGradientAt_of_hasStrictFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x : H}
    (hf : HasStrictFDerivAt f (innerSL ℝ g) x) : HasGradientAt f g x := by
  have h : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl
  rw [hasGradientAt_iff_hasFDerivAt, h]
  exact hf.hasFDerivAt

/-- **Frobenius `HasGradientAt` of the quartic Hadamard least-squares objective**:
`B ↦ (1 / 4) * ‖X - W * (B ⊙ B)‖ ^ 2` has Frobenius gradient
`-((Wᵀ * (X - W * (A ⊙ A))) ⊙ A)` at `A`. -/
theorem hasGradientAt_quartic_hadamard_ls (X : Matrix m n ℝ) (W : Matrix m r ℝ)
    (A : Matrix r n ℝ) :
    HasGradientAt (fun B : Matrix r n ℝ ↦ (1 / 4 : ℝ) * ‖X - W * (B ⊙ B)‖ ^ 2)
      (-((Wᵀ * (X - W * (A ⊙ A))) ⊙ A)) A :=
  hasGradientAt_of_hasStrictFDerivAt_innerSL (hasStrictFDerivAt_quartic_hadamard_ls X W A)

/-- **Closed-form Frobenius gradient of the quartic Hadamard least-squares objective**:
`gradient (fun B ↦ (1 / 4) * ‖X - W * (B ⊙ B)‖ ^ 2) A = -((Wᵀ * (X - W * (A ⊙ A))) ⊙ A)`. -/
theorem gradient_quartic_hadamard_ls (X : Matrix m n ℝ) (W : Matrix m r ℝ)
    (A : Matrix r n ℝ) :
    gradient (fun B : Matrix r n ℝ ↦ (1 / 4 : ℝ) * ‖X - W * (B ⊙ B)‖ ^ 2) A =
      -((Wᵀ * (X - W * (A ⊙ A))) ⊙ A) :=
  (hasGradientAt_quartic_hadamard_ls X W A).gradient

/-- **Exact Clarke generalized gradient of $\ell_1$-regularized quartic Hadamard least squares**:
for `0 ≤ lam`, `V ∈ VariationalAnalysis.clarkeGradSubdiff (fun B ↦ (1 / 4) * ‖X - W * (B ⊙ B)‖ ^ 2
+ lam * B.entryL1Norm) A` if and only if `V = -((Wᵀ * (X - W * (A ⊙ A))) ⊙ A) + S` for a matrix
`S` satisfying `|S i j| ≤ lam`, `0 < A i j → S i j = lam`, and `A i j < 0 → S i j = -lam`. -/
theorem mem_clarkeGradSubdiff_quartic_hadamard_ls_add_entryL1Norm_iff (X : Matrix m n ℝ)
    (W : Matrix m r ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (A V : Matrix r n ℝ) :
    V ∈ VariationalAnalysis.clarkeGradSubdiff
        (fun B : Matrix r n ℝ ↦ (1 / 4 : ℝ) * ‖X - W * (B ⊙ B)‖ ^ 2 + lam * B.entryL1Norm) A ↔
      ∃ S : Matrix r n ℝ,
        (∀ i j, |S i j| ≤ lam ∧ (0 < A i j → S i j = lam) ∧ (A i j < 0 → S i j = -lam)) ∧
          V = -((Wᵀ * (X - W * (A ⊙ A))) ⊙ A) + S := by
  have hfun : (fun B : Matrix r n ℝ ↦
      (1 / 4 : ℝ) * ‖X - W * (B ⊙ B)‖ ^ 2 + lam * B.entryL1Norm) =
      (fun B : Matrix r n ℝ ↦ lam * B.entryL1Norm) +
        (fun B : Matrix r n ℝ ↦ (1 / 4 : ℝ) * ‖X - W * (B ⊙ B)‖ ^ 2) := by
    ext B; exact add_comm _ _
  rw [hfun, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (hasStrictFDerivAt_quartic_hadamard_ls X W A), Set.mem_add]
  constructor
  · rintro ⟨S, hS, g, hg, rfl⟩
    rw [Set.mem_singleton_iff] at hg
    refine ⟨S, (mem_clarkeGradSubdiff_mul_entryL1Norm_iff_sign hlam A S).mp hS, ?_⟩
    rw [hg, add_comm]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S, (mem_clarkeGradSubdiff_mul_entryL1Norm_iff_sign hlam A S).mpr hS,
      -((Wᵀ * (X - W * (A ⊙ A))) ⊙ A), rfl, add_comm _ _⟩

end QuarticHadamardLS

/-! ### 4. Multiplicative-splitting feasibility and Hadamard-scaling witness -/

section SplittingFeasibility

/-- **Multiplicative-splitting algebraic cancellation identity**:
whenever `A i j ≠ 0 → gradPlus i j ≠ 0`,
`A + (A / gradPlus) ⊙ (-(gradPlus - gradMinus)) = A * gradMinus / gradPlus` entrywise. -/
theorem hadamard_sub_add_div_eq {r n : Type*} (A gradPlus gradMinus : Matrix r n ℝ)
    (hgp : ∀ i j, A i j ≠ 0 → gradPlus i j ≠ 0) :
    A + (Matrix.of fun i j ↦ A i j / gradPlus i j) ⊙ (-(gradPlus - gradMinus)) =
      Matrix.of fun i j ↦ A i j * gradMinus i j / gradPlus i j := by
  ext i j
  simp only [Matrix.add_apply, hadamard_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.sub_apply]
  by_cases hA : A i j = 0
  · simp [hA]
  · have hgp_ne : gradPlus i j ≠ 0 := hgp i j hA
    field_simp [hgp_ne]
    ring

end SplittingFeasibility

section SplittingRetraction

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]

/-- **Entrywise nonnegativity under multiplicative-splitting metric retraction**:
if `A`, `gradMinus`, and (where `A i j ≠ 0`) `gradPlus` are nonnegative, then every entry of
`obliqueMetricRetraction A ((A / gradPlus) ⊙ (-(gradPlus - gradMinus)))` is nonnegative. -/
theorem obliqueMetricRetraction_splitting_nonneg (A gradPlus gradMinus : Matrix r n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hgm : ∀ i j, 0 ≤ gradMinus i j)
    (hgp : ∀ i j, A i j ≠ 0 → 0 ≤ gradPlus i j) (i : r) (j : n) :
    0 ≤ obliqueMetricRetraction A
      ((Matrix.of fun i' j' ↦ A i' j' / gradPlus i' j') ⊙ (-(gradPlus - gradMinus))) i j := by
  refine obliqueMetricRetraction_nonneg (fun i' j' ↦ ?_) i j
  simp only [Matrix.add_apply, hadamard_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.sub_apply]
  by_cases hA0 : A i' j' = 0
  · simp [hA0]
  · by_cases hgp0 : gradPlus i' j' = 0
    · simp [hgp0, hA i' j']
    · have hcalc : A i' j' +
          (A i' j' / gradPlus i' j') * -(gradPlus i' j' - gradMinus i' j') =
          A i' j' * gradMinus i' j' / gradPlus i' j' := by
        field_simp [hgp0]
        ring
      rw [hcalc]
      exact div_nonneg (mul_nonneg (hA i' j') (hgm i' j')) (hgp i' j' hA0)

/-- **Oblique-manifold feasibility of the multiplicative-splitting retraction**:
if `A ≥ 0`, `gradMinus ≥ 0`, `gradPlus > 0` wherever `A ≠ 0`, and every column admits an index `i`
with `A i j > 0` and `gradMinus i j > 0`, then the retracted multiplicative-splitting iterate
belongs to `Matrix.unitColNormSet r n`. -/
theorem obliqueMetricRetraction_splitting_mem_unitColNormSet (A gradPlus gradMinus : Matrix r n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hgm : ∀ i j, 0 ≤ gradMinus i j)
    (hgp : ∀ i j, A i j ≠ 0 → 0 < gradPlus i j)
    (hpos : ∀ j : n, ∃ i : r, 0 < A i j ∧ 0 < gradMinus i j) :
    obliqueMetricRetraction A
        ((Matrix.of fun i j ↦ A i j / gradPlus i j) ⊙ (-(gradPlus - gradMinus))) ∈
      unitColNormSet r n := by
  let Z : Matrix r n ℝ := (Matrix.of fun i j ↦ A i j / gradPlus i j) ⊙ (-(gradPlus - gradMinus))
  refine obliqueMetricRetraction_mem_unitColNormSet fun j ↦ ?_
  have hnn : ∀ i' : r, 0 ≤ (A + Z) i' j := fun i' ↦ by
    simp only [Z, Matrix.add_apply, hadamard_apply, Matrix.of_apply, Matrix.neg_apply,
      Matrix.sub_apply]
    by_cases hA0 : A i' j = 0
    · simp [hA0]
    · have hgpi' : 0 < gradPlus i' j := hgp i' j hA0
      have hcalc : A i' j +
          (A i' j / gradPlus i' j) * -(gradPlus i' j - gradMinus i' j) =
          A i' j * gradMinus i' j / gradPlus i' j := by
        field_simp [hgpi'.ne']
        ring
      rw [hcalc]
      exact div_nonneg (mul_nonneg (hA i' j) (hgm i' j)) hgpi'.le
  obtain ⟨i, hAi, hgmi⟩ := hpos j
  have hgpi : 0 < gradPlus i j := hgp i j hAi.ne'
  have hstep : (A + Z) i j = A i j * gradMinus i j / gradPlus i j := by
    have hmat := congr_fun (congr_fun
      (hadamard_sub_add_div_eq A gradPlus gradMinus fun i' j' hA' ↦ (hgp i' j' hA').ne') i) j
    simpa only [Z, Matrix.of_apply] using hmat
  have hsum_pos : 0 < ∑ i' : r, (A + Z) i' j := by
    have hlt : 0 < (A + Z) i j := by
      rw [hstep]
      exact div_pos (mul_pos hAi hgmi) hgpi
    exact hlt.trans_le (Finset.single_le_sum (fun i' _ ↦ hnn i') (Finset.mem_univ i))
  intro hcol
  have hsum_zero : ∑ i' : r, (A + Z) i' j = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ congr_fun hcol i'
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Hadamard-scaling non-tangency witness on `Matrix (Fin 2) (Fin 1) ℝ`**:
entrywise positive Hadamard scaling `α ⊙ Z` of a tangent matrix `Z ∈ obliqueTangentSubspace A`
need not remain in `obliqueTangentSubspace A`. -/
theorem exists_hadamard_smul_notMem_obliqueTangentSubspace :
    ∃ (A Z α : Matrix (Fin 2) (Fin 1) ℝ),
      A ∈ unitColNormSet (Fin 2) (Fin 1) ∧ Z ∈ obliqueTangentSubspace A ∧
        (∀ i j, 0 < α i j) ∧ α ⊙ Z ∉ obliqueTangentSubspace A := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 4 else -3
  let α : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
  refine ⟨A, Z, α, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j; simp [A, Fin.sum_univ_two]; norm_num
  · rw [mem_obliqueTangentSubspace_iff_forall_sum]
    intro j; fin_cases j; simp [A, Z, Fin.sum_univ_two]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [α]
  · intro hmem
    have h0 := (mem_obliqueTangentSubspace_iff_forall_sum.mp hmem) 0
    simp [A, Z, α, Fin.sum_univ_two] at h0
    norm_num at h0

end SplittingRetraction

end PaperLib.Matrix


